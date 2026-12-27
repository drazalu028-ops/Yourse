# -*- coding: utf-8 -*-
"""
ANYMS EDA STUDIO PRO v1.0 (NEURO-SYMBOLIC DESKTOP EDITION)
================================================================================
Unified AI-Guided Formal Verification, Trojan Security Auditor & Sequential ATPG
"""

import os
import re
import sys
import math
import time
import json
import struct
import random
import shutil
import tempfile
import threading
import subprocess
import textwrap
from pathlib import Path
from datetime import datetime, timezone
from collections import defaultdict, deque
from dataclasses import dataclass
from typing import Dict, List, Set, Tuple, Optional

import tkinter as tk
from tkinter import ttk, filedialog, messagebox

try:
    from pysat.solvers import Solver as PySatBackend
    HAS_PYSAT = True
except ImportError:
    HAS_PYSAT = False

try:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.backends.backend_pdf import PdfPages
    HAS_REPORTING_LIBS = True
except ImportError:
    HAS_REPORTING_LIBS = False


def atomic_save_json(path: Path, data: dict):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2, ensure_ascii=False), encoding="utf-8")
    os.replace(tmp, path)


def append_jsonl_stream(path: Path, record: dict):
    with path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(record, ensure_ascii=False) + "\n")


class AnymsNeuroSymbolicBrain:
    FEATURE_NAMES = [
        "bias", "norm_depth", "norm_fanout", "norm_fanin", "is_xor_xnor",
        "is_dff", "is_shadow", "rarity_score", "huber_z_norm", "reconvergence"
    ]

    def __init__(self, bank_path: Path = Path("./anyms_knowledge_bank.json")):
        self.bank_path = bank_path
        self.weights: List[float] = [-1.2, 0.85, 0.65, 0.45, 0.55, 0.40, 2.40, 1.85, 1.25, 0.70]
        self.lr: float = 0.08
        self.trained_samples: int = 0
        self.circuits_learned: List[str] = []
        self._load()

    def _load(self):
        if self.bank_path.exists():
            try:
                data = json.loads(self.bank_path.read_text(encoding="utf-8"))
                w = data.get("weights")
                if isinstance(w, list) and len(w) == len(self.weights):
                    self.weights = [float(x) for x in w]
                    self.trained_samples = int(data.get("trained_samples", 0))
                    self.circuits_learned = list(data.get("circuits_learned", []))
            except Exception:
                pass

    def save(self):
        payload = {
            "engine": "Anyms Neuro-Symbolic Knowledge Bank v1.0",
            "updated_utc": datetime.now(timezone.utc).isoformat(),
            "trained_samples": self.trained_samples,
            "circuits_learned_count": len(self.circuits_learned),
            "circuits_learned": self.circuits_learned[-50:],
            "feature_names": self.FEATURE_NAMES,
            "weights": [round(w, 6) for w in self.weights],
        }
        atomic_save_json(self.bank_path, payload)

    @staticmethod
    def _sigmoid(z: float) -> float:
        z = max(-20.0, min(20.0, z))
        return 1.0 / (1.0 + math.exp(-z))

    def predict_threat_prob(self, features: List[float]) -> float:
        z = sum(w * x for w, x in zip(self.weights, features))
        return self._sigmoid(z)

    def update_from_verified_ground_truth(self, training_pairs: List[Tuple[List[float], float]], circuit_name: str):
        if not training_pairs:
            return
        for _ in range(5):
            for feats, label in training_pairs:
                pred = self.predict_threat_prob(feats)
                err = label - pred
                for i in range(len(self.weights)):
                    self.weights[i] += self.lr * err * feats[i]
                self.trained_samples += 1
        if circuit_name not in self.circuits_learned:
            self.circuits_learned.append(circuit_name)
        self.save()


class HybridSatSolver:
    def __init__(self, prefer_pysat: bool = True):
        self.num_vars = 0
        self.clauses: List[List[int]] = []
        self.use_pysat = prefer_pysat and HAS_PYSAT

    def new_var(self) -> int:
        self.num_vars += 1
        return self.num_vars

    def add_clause(self, lits: List[int]):
        s = set(lits)
        for lit in s:
            if -lit in s:
                return
        self.clauses.append(list(s))

    def encode_and(self, a: int, b: int, out: int):
        self.add_clause([-a, -b, out])
        self.add_clause([a, -out])
        self.add_clause([b, -out])

    def encode_or(self, a: int, b: int, out: int):
        self.add_clause([a, b, -out])
        self.add_clause([-a, out])
        self.add_clause([-b, out])

    def encode_not(self, a: int, out: int):
        self.add_clause([-a, -out])
        self.add_clause([a, out])

    def encode_xor(self, a: int, b: int, out: int):
        self.add_clause([-a, -b, -out])
        self.add_clause([a, b, -out])
        self.add_clause([a, -b, out])
        self.add_clause([-a, b, out])

    def solve(self, timeout_sec: float = 5.0) -> Tuple[str, Optional[Dict[int, bool]]]:
        for c in self.clauses:
            if len(c) == 0:
                return ("UNSAT", None)
        if self.use_pysat:
            with PySatBackend(name="cadical153", bootstrap_with=self.clauses) as s:
                if s.solve():
                    raw_model = s.get_model() or []
                    return ("SAT", {abs(lit): (lit > 0) for lit in raw_model})
                return ("UNSAT", None)
        return self._solve_pure_python(timeout_sec)

    def _solve_pure_python(self, timeout_sec: float) -> Tuple[str, Optional[Dict[int, bool]]]:
        start_time = time.perf_counter()
        n_vars = self.num_vars
        clauses = [list(c) for c in self.clauses]

        def unit_propagate(assign: Dict[int, bool]) -> Tuple[str, Optional[Dict[int, bool]]]:
            cur = dict(assign)
            changed = True
            while changed:
                if time.perf_counter() - start_time > timeout_sec:
                    return ("TIMEOUT", None)
                changed = False
                for cl in clauses:
                    unassigned = []
                    satisfied = False
                    for lit in cl:
                        v = abs(lit)
                        if v in cur:
                            val = cur[v] if lit > 0 else not cur[v]
                            if val:
                                satisfied = True
                                break
                        else:
                            unassigned.append(lit)
                    if satisfied:
                        continue
                    if len(unassigned) == 0:
                        return ("UNSAT", None)
                    if len(unassigned) == 1:
                        u_lit = unassigned[0]
                        cur[abs(u_lit)] = (u_lit > 0)
                        changed = True
            return ("OK", cur)

        def dpll(assign: Dict[int, bool]) -> Tuple[str, Optional[Dict[int, bool]]]:
            if time.perf_counter() - start_time > timeout_sec:
                return ("TIMEOUT", None)
            status, prop = unit_propagate(assign)
            if status != "OK" or prop is None:
                return (status, None)
            if len(prop) == n_vars:
                return ("SAT", prop)

            best_var = next((v for v in range(1, n_vars + 1) if v not in prop), None)
            if best_var is None:
                return ("SAT", prop)

            for val in (True, False):
                nxt = dict(prop)
                nxt[best_var] = val
                st, res = dpll(nxt)
                if st == "SAT":
                    return ("SAT", res)
                if st == "TIMEOUT":
                    return ("TIMEOUT", None)
            return ("UNSAT", None)

        return dpll({})
SUPPORTED_GATES = {"AND", "OR", "NOT", "NAND", "NOR", "XOR", "XNOR", "BUF", "DFF"}


@dataclass
class GateNode:
    name: str
    gate_type: str
    inputs: List[str]
    output: str


class UnifiedCircuit:
    def __init__(self, name: str):
        self.name = name
        self.primary_inputs: List[str] = []
        self.primary_outputs: List[str] = []
        self.gates: Dict[str, GateNode] = {}
        self.wires: Set[str] = set()
        self.dffs: List[GateNode] = []
        self.comb_order: List[GateNode] = []

    def add_pi(self, wire: str):
        if wire not in self.primary_inputs:
            self.primary_inputs.append(wire)
            self.wires.add(wire)

    def add_po(self, wire: str):
        if wire not in self.primary_outputs:
            self.primary_outputs.append(wire)
            self.wires.add(wire)

    def add_gate(self, name: str, gate_type: str, inputs: List[str], output: str):
        gtype = gate_type.upper()
        assert gtype in SUPPORTED_GATES, f"Unsupported gate: {gtype}"
        assert output not in self.gates, f"Short circuit on wire: {output}"
        node = GateNode(name=name, gate_type=gtype, inputs=list(inputs), output=output)
        self.gates[output] = node
        self.wires.add(output)
        for inp in inputs:
            self.wires.add(inp)
        if gtype == "DFF":
            self.dffs.append(node)

    def compile_and_validate(self):
        for w in self.wires:
            assert w in self.primary_inputs or w in self.gates, f"Floating wire: {w}"
        in_degree = {}
        adj = defaultdict(list)
        comb_nodes = [g for g in self.gates.values() if g.gate_type != "DFF"]
        for g in comb_nodes:
            deg = 0
            for inp in g.inputs:
                if inp in self.gates and self.gates[inp].gate_type != "DFF":
                    adj[inp].append(g.output)
                    deg += 1
            in_degree[g.output] = deg
        q = deque([out for out, deg in in_degree.items() if deg == 0])
        ordered = []
        while q:
            curr = q.popleft()
            ordered.append(self.gates[curr])
            for nxt in adj[curr]:
                in_degree[nxt] -= 1
                if in_degree[nxt] == 0:
                    q.append(nxt)
        assert len(ordered) == len(comb_nodes), "Combinational loop detected!"
        self.comb_order = ordered

    def get_cone_of_influence(self, targets: List[str]) -> Set[str]:
        visited = set(targets)
        queue = deque(targets)
        while queue:
            w = queue.popleft()
            if w in self.gates:
                for inp in self.gates[w].inputs:
                    if inp not in visited:
                        visited.add(inp)
                        queue.append(inp)
        return visited

    def extract_critical_logic_path(self) -> Tuple[int, List[str]]:
        dist: Dict[str, int] = {w: 0 for w in self.wires}
        parent: Dict[str, Optional[str]] = {w: None for w in self.wires}
        for g in self.comb_order:
            best_in, best_d = None, -1
            for inp in g.inputs:
                if dist[inp] > best_d:
                    best_d, best_in = dist[inp], inp
            dist[g.output] = best_d + 1
            parent[g.output] = best_in
        if not dist:
            return 0, []
        end_wire = max(dist.keys(), key=lambda w: dist[w])
        path = []
        curr: Optional[str] = end_wire
        while curr is not None:
            path.append(curr)
            curr = parent[curr]
        path.reverse()
        return dist[end_wire], path

    @staticmethod
    def from_bench_text(bench_code: str, name: str = "Anyms_DUT") -> "UnifiedCircuit":
        ckt = UnifiedCircuit(name)
        gate_idx = 0
        for raw_line in bench_code.splitlines():
            line = raw_line.split("#")[0].strip()
            if not line:
                continue
            upper = line.upper()
            if upper.startswith("INPUT(") and line.endswith(")"):
                ckt.add_pi(line[6:-1].strip())
            elif upper.startswith("OUTPUT(") and line.endswith(")"):
                ckt.add_po(line[7:-1].strip())
            elif "=" in line:
                lhs, rhs = line.split("=", 1)
                out_w, rhs = lhs.strip(), rhs.strip()
                p_open, p_close = rhs.find("("), rhs.rfind(")")
                assert p_open != -1 and p_close != -1, f"Syntax error: {line}"
                gtype = rhs[:p_open].strip().upper()
                inps = [x.strip() for x in rhs[p_open + 1 : p_close].split(",") if x.strip()]
                gate_idx += 1
                ckt.add_gate(f"G{gate_idx}", gtype, inps, out_w)
        assert len(ckt.gates) > 0, "Circuit has no gates!"
        ckt.compile_and_validate()
        return ckt

    @staticmethod
    def from_verilog_text(v_code: str, name: str = "Anyms_Verilog_DUT") -> "UnifiedCircuit":
        clean = re.sub(r"/\*.*?\*/", "", v_code, flags=re.S)
        clean = re.sub(r"//.*", "", clean)
        ckt = UnifiedCircuit(name)
        gate_idx, aux_idx = 0, 0
        clk_names = {"clk", "clock", "CLK", "CLOCK"}

        def expand_signal_list(decl_body: str) -> List[str]:
            decl_body = decl_body.strip()
            vec_match = re.match(r"^\[\s*(\d+)\s*:\s*(\d+)\s*\]\s*(.+)$", decl_body)
            names_part = vec_match.group(3) if vec_match else decl_body
            raw_names = [x.strip() for x in names_part.split(",") if x.strip()]
            result = []
            if vec_match:
                msb, lsb = int(vec_match.group(1)), int(vec_match.group(2))
                step = -1 if msb >= lsb else 1
                for rn in raw_names:
                    for b in range(msb, lsb + step, step):
                        result.append(f"{rn}_{b}")
            else:
                result.extend(raw_names)
            return result

        def norm_sig(tok: str) -> str:
            tok = tok.strip()
            m = re.match(r"^([A-Za-z_]\w*)\s*\[\s*(\d+)\s*\]$", tok)
            return f"{m.group(1)}_{m.group(2)}" if m else tok

        always_pattern = re.compile(
            r"always\s*@\s*\(\s*posedge\s+([A-Za-z_]\w*)\s*\)\s*(?:begin\s*(.*?)\s*end|([^;]+;))",
            flags=re.S,
        )
        for m in always_pattern.finditer(clean):
            clk_names.add(m.group(1))
            body = m.group(2) if m.group(2) is not None else m.group(3)
            for stmt in body.split(";"):
                stmt = stmt.strip()
                if not stmt:
                    continue
                assert "<=" in stmt or "=" in stmt, f"Unsupported sequential statement: {stmt}"
                op = "<=" if "<=" in stmt else "="
                lhs, rhs = stmt.split(op, 1)
                gate_idx += 1
                ckt.add_gate(f"DFF_{gate_idx}", "DFF", [norm_sig(rhs)], norm_sig(lhs))

        clean_no_always = always_pattern.sub("", clean)
        for raw_stmt in clean_no_always.split(";"):
            stmt = " ".join(raw_stmt.strip().split())
            if not stmt or stmt.startswith("module ") or stmt == "endmodule":
                continue
            if stmt.startswith("input "):
                for sig in expand_signal_list(stmt[6:]):
                    if sig not in clk_names:
                        ckt.add_pi(sig)
            elif stmt.startswith("output "):
                out_decl = re.sub(r"^output\s+(?:reg|wire)\s+", "output ", stmt)
                for sig in expand_signal_list(out_decl[7:]):
                    ckt.add_po(sig)
            elif stmt.startswith(("wire ", "reg ")):
                continue
            elif stmt.startswith("assign "):
                expr_stmt = stmt[7:].strip()
                assert "=" in expr_stmt, f"Invalid assign: {stmt}"
                lhs, rhs = expr_stmt.split("=", 1)
                out_w, rhs = norm_sig(lhs), rhs.strip()
                inv_wrap = False
                if rhs.startswith("~(") and rhs.endswith(")"):
                    inv_wrap, rhs = True, rhs[2:-1].strip()
                elif rhs.startswith("(") and rhs.endswith(")"):
                    rhs = rhs[1:-1].strip()
                op_map = {"&": "AND", "|": "OR", "^": "XOR"}
                found_op = next((op for op in op_map if op in rhs), None)
                if found_op is None:
                    gate_idx += 1
                    if rhs.startswith("~"):
                        ckt.add_gate(f"G{gate_idx}", "NOT", [norm_sig(rhs[1:])], out_w)
                    else:
                        ckt.add_gate(f"G{gate_idx}", "BUF", [norm_sig(rhs)], out_w)
                else:
                    parts = [p.strip() for p in rhs.split(found_op) if p.strip()]
                    resolved_inps = []
                    for p in parts:
                        if p.startswith("~"):
                            aux_idx += 1
                            inv_w = f"_inv_{aux_idx}"
                            gate_idx += 1
                            ckt.add_gate(f"G{gate_idx}", "NOT", [norm_sig(p[1:])], inv_w)
                            resolved_inps.append(inv_w)
                        else:
                            resolved_inps.append(norm_sig(p))
                    gtype = op_map[found_op]
                    if inv_wrap:
                        gtype = {"AND": "NAND", "OR": "NOR", "XOR": "XNOR"}[gtype]
                    gate_idx += 1
                    ckt.add_gate(f"G{gate_idx}", gtype, resolved_inps, out_w)
            else:
                g_match = re.match(
                    r"^(and|or|not|nand|nor|xor|xnor|buf)\s*(?:[A-Za-z_]\w*)?\s*\((.+)\)$",
                    stmt,
                    flags=re.I,
                )
                assert g_match is not None, f"Unsupported Verilog construct: {stmt}"
                gtype = g_match.group(1).upper()
                pins = [norm_sig(p) for p in g_match.group(2).split(",") if p.strip()]
                assert len(pins) >= 2, f"Gate requires output and >=1 input: {stmt}"
                gate_idx += 1
                ckt.add_gate(f"G{gate_idx}", gtype, pins[1:], pins[0])

        assert len(ckt.gates) > 0, "Verilog module contains no supported gates!"
        ckt.compile_and_validate()
        return ckt

    @staticmethod
    def from_verilog_with_yosys_fallback(v_code: str, name: str = "Anyms_RTL_DUT") -> "UnifiedCircuit":
        try:
            return UnifiedCircuit.from_verilog_text(v_code, name=name)
        except AssertionError as direct_err:
            yosys_bin = shutil.which("yosys")
            if not yosys_bin:
                raise AssertionError(
                    f"{direct_err}\n\n[Engineering Note]: Behavioral RTL detected. "
                    f"Install Yosys in PATH for automatic synthesis."
                )
            with tempfile.TemporaryDirectory() as tmpdir:
                tmp_p = Path(tmpdir)
                in_v, out_v = tmp_p / "design.v", tmp_p / "synth_gates.v"
                in_v.write_text(v_code, encoding="utf-8")
                yosys_script = (
                    f"read_verilog {in_v.as_posix()}; hierarchy -auto-top; proc; opt; flatten; techmap; "
                    f"abc -g AND,OR,XOR,NAND,NOR,XNOR; clean; write_verilog -noattr {out_v.as_posix()}"
                )
                proc = subprocess.run([yosys_bin, "-q", "-p", yosys_script], capture_output=True, text=True, timeout=30)
                assert proc.returncode == 0 and out_v.exists(), f"Yosys synthesis failed:\n{proc.stderr}"
                return UnifiedCircuit.from_verilog_text(out_v.read_text(encoding="utf-8", errors="ignore"), name=name)


def simulate_circuit(
    circuit: UnifiedCircuit,
    input_sequence: List[Dict[str, int]],
    fault: Optional[Tuple[str, int]] = None,
    init_dff_state: Optional[Dict[str, int]] = None,
) -> List[Dict[str, int]]:
    if init_dff_state is not None:
        dff_state = {dff.output: (init_dff_state.get(dff.output, 0) & 1) for dff in circuit.dffs}
    else:
        dff_state = {dff.output: 0 for dff in circuit.dffs}

    trace = []

    def apply_f(w: str, val: int) -> int:
        return int(fault[1]) if (fault is not None and fault[0] == w) else int(val)

    for pi_vals in input_sequence:
        w_val: Dict[str, int] = {}
        for pi in circuit.primary_inputs:
            w_val[pi] = apply_f(pi, pi_vals.get(pi, 0) & 1)
        for dff in circuit.dffs:
            w_val[dff.output] = apply_f(dff.output, dff_state[dff.output])

        for g in circuit.comb_order:
            ivs = [w_val[i] for i in g.inputs]
            gt = g.gate_type
            if gt == "BUF":
                res = ivs[0]
            elif gt == "NOT":
                res = 1 - ivs[0]
            elif gt == "AND":
                res = int(all(v == 1 for v in ivs))
            elif gt == "NAND":
                res = 1 - int(all(v == 1 for v in ivs))
            elif gt == "OR":
                res = int(any(v == 1 for v in ivs))
            elif gt == "NOR":
                res = 1 - int(any(v == 1 for v in ivs))
            elif gt == "XOR":
                res = sum(ivs) % 2
            elif gt == "XNOR":
                res = 1 - (sum(ivs) % 2)
            else:
                raise ValueError(gt)
            w_val[g.output] = apply_f(g.output, res)

        dff_state = {dff.output: w_val[dff.inputs[0]] for dff in circuit.dffs}
        trace.append(w_val)

    return trace


class SymbolicCNFUnroller:
    def __init__(self, circuit: UnifiedCircuit, active_wires: Set[str]):
        self.circuit = circuit
        self.active_wires = active_wires

    def encode_gate(self, sat: HybridSatSolver, g: GateNode, in_vars: List[int]) -> int:
        gt = g.gate_type
        if gt == "BUF":
            return in_vars[0]
        if gt == "NOT":
            out = sat.new_var()
            sat.encode_not(in_vars[0], out)
            return out

        acc = in_vars[0]
        base_op = {"AND": "AND", "NAND": "AND", "OR": "OR", "NOR": "OR", "XOR": "XOR", "XNOR": "XOR"}[gt]
        for nxt in in_vars[1:]:
            tmp = sat.new_var()
            if base_op == "AND":
                sat.encode_and(acc, nxt, tmp)
            elif base_op == "OR":
                sat.encode_or(acc, nxt, tmp)
            elif base_op == "XOR":
                sat.encode_xor(acc, nxt, tmp)
            acc = tmp

        if gt in ("NAND", "NOR", "XNOR"):
            inv = sat.new_var()
            sat.encode_not(acc, inv)
            return inv
        return acc

    def unroll(
        self,
        sat: HybridSatSolver,
        cycles: int,
        fault: Optional[Tuple[str, int]] = None,
        shared_pi_vars: Optional[List[Dict[str, int]]] = None,
        free_initial_state: bool = False,
        proven_invariants: Optional[List[List[Tuple[str, int]]]] = None,
    ) -> List[Dict[str, int]]:
        time_vars: List[Dict[str, int]] = []

        def fault_hook(wire: str, var_id: int) -> int:
            if fault is not None and fault[0] == wire:
                f_var = sat.new_var()
                sat.add_clause([f_var if fault[1] == 1 else -f_var])
                return f_var
            return var_id

        for t in range(cycles):
            w_vars: Dict[str, int] = {}
            for pi in self.circuit.primary_inputs:
                if pi not in self.active_wires:
                    continue
                base_pi = shared_pi_vars[t][pi] if shared_pi_vars is not None else sat.new_var()
                w_vars[pi] = fault_hook(pi, base_pi)

            for dff in self.circuit.dffs:
                if dff.output not in self.active_wires:
                    continue
                if t == 0:
                    q0 = sat.new_var()
                    if not free_initial_state:
                        sat.add_clause([-q0])
                    raw_q = q0
                else:
                    raw_q = time_vars[t - 1][dff.inputs[0]]
                w_vars[dff.output] = fault_hook(dff.output, raw_q)

            for g in self.circuit.comb_order:
                if g.output not in self.active_wires:
                    continue
                in_ids = [w_vars[inp] for inp in g.inputs]
                raw_out = self.encode_gate(sat, g, in_ids)
                w_vars[g.output] = fault_hook(g.output, raw_out)

            if proven_invariants and fault is None:
                for clause_spec in proven_invariants:
                    if all(w in w_vars for w, _ in clause_spec):
                        sat.add_clause([w_vars[w] if sign > 0 else -w_vars[w] for w, sign in clause_spec])

            time_vars.append(w_vars)

        return time_vars
def distill_inductive_invariants(
    ckt: UnifiedCircuit, coi_wires: Set[str], sim_trace: List[Dict[str, int]]
) -> List[List[Tuple[str, int]]]:
    dff_wires = [d.output for d in ckt.dffs if d.output in coi_wires]
    if len(dff_wires) < 2 or not sim_trace:
        return []

    candidates: List[List[Tuple[str, int]]] = []
    for i in range(len(dff_wires)):
        w1 = dff_wires[i]
        vals1 = {step[w1] for step in sim_trace}
        if vals1 == {0}:
            candidates.append([(w1, -1)])
        elif vals1 == {1}:
            candidates.append([(w1, 1)])

        for j in range(i + 1, min(len(dff_wires), i + 8)):
            w2 = dff_wires[j]
            pairs = {(step[w1], step[w2]) for step in sim_trace}
            if (1, 1) not in pairs:
                candidates.append([(w1, -1), (w2, -1)])
            if (0, 0) not in pairs:
                candidates.append([(w1, 1), (w2, 1)])

    proven: List[List[Tuple[str, int]]] = []
    unroller = SymbolicCNFUnroller(ckt, coi_wires)

    for cand in candidates[:40]:
        if not any(s < 0 for _, s in cand):
            continue
        sat = HybridSatSolver()
        tv = unroller.unroll(sat, cycles=2, free_initial_state=True)
        sat.add_clause([tv[0][w] if s > 0 else -tv[0][w] for w, s in cand])
        for w, s in cand:
            sat.add_clause([-tv[1][w] if s > 0 else tv[1][w]])

        st, _ = sat.solve(timeout_sec=0.3)
        if st == "UNSAT":
            proven.append(cand)

    return proven


def verify_property_strengthened_kinduction(
    ckt: UnifiedCircuit, target_wire: str, proven_invariants: List[List[Tuple[str, int]]], max_k: int = 25
) -> dict:
    if target_wire not in ckt.wires:
        return {"target_wire": target_wire, "status": "SKIPPED_WIRE_NOT_FOUND"}

    coi = ckt.get_cone_of_influence([target_wire])
    unroller = SymbolicCNFUnroller(ckt, coi)

    for k in range(1, max_k + 1):
        sat_base = HybridSatSolver()
        tv_base = unroller.unroll(sat_base, cycles=k, free_initial_state=False)
        for step in range(k - 1):
            sat_base.add_clause([-tv_base[step][target_wire]])
        sat_base.add_clause([tv_base[k - 1][target_wire]])

        st_base, mod_base = sat_base.solve(timeout_sec=2.0)
        if st_base == "SAT" and mod_base is not None:
            seq = [
                {pi: (1 if mod_base.get(tv_base[s].get(pi, -1), False) else 0) for pi in ckt.primary_inputs}
                for s in range(k)
            ]
            sim = simulate_circuit(ckt, seq)
            assert sim[-1][target_wire] == 1, "BMC Self-Verification Failed!"
            return {
                "target_wire": target_wire,
                "status": "BUG_DETECTED_AND_PROVEN",
                "cycles_to_bug": k,
                "coi_wires": f"{len(coi)}/{len(ckt.wires)}",
                "simulator_verified": True,
                "counterexample_trace": seq,
                "full_waveform_trace": sim,
            }

        if len(ckt.dffs) > 0:
            sat_ind = HybridSatSolver()
            tv_ind = unroller.unroll(
                sat_ind, cycles=k + 1, free_initial_state=True, proven_invariants=proven_invariants
            )
            for step in range(k):
                sat_ind.add_clause([-tv_ind[step][target_wire]])
            sat_ind.add_clause([tv_ind[k][target_wire]])

            st_ind, _ = sat_ind.solve(timeout_sec=2.0)
            if st_ind == "UNSAT":
                return {
                    "target_wire": target_wire,
                    "status": "PROVEN_SAFE_UNBOUNDED_INFINITY",
                    "induction_depth_k": k,
                    "active_invariants_used": len(proven_invariants),
                    "coi_wires": f"{len(coi)}/{len(ckt.wires)}",
                }
        elif st_base == "UNSAT":
            return {
                "target_wire": target_wire,
                "status": "PROVEN_SAFE_COMBINATIONAL",
                "coi_wires": f"{len(coi)}/{len(ckt.wires)}",
            }

    return {
        "target_wire": target_wire,
        "status": f"BOUNDED_SAFE_UP_TO_{max_k}_CYCLES_INCONCLUSIVE_BEYOND",
        "coi_wires": f"{len(coi)}/{len(ckt.wires)}",
    }


def extract_wire_structural_features(
    ckt: UnifiedCircuit,
    sim_trace: List[Dict[str, int]],
    brain: AnymsNeuroSymbolicBrain,
) -> Tuple[Dict[str, List[float]], Dict[str, float], Dict[str, dict]]:
    coi_po = ckt.get_cone_of_influence(ckt.primary_outputs)
    fanout = defaultdict(int)
    for g in ckt.gates.values():
        for inp in g.inputs:
            fanout[inp] += 1

    depth_map = {w: 0 for w in ckt.wires}
    for g in ckt.comb_order:
        depth_map[g.output] = max((depth_map[i] for i in g.inputs), default=0) + 1
    max_d = max(depth_map.values(), default=1) or 1

    total_steps = max(len(sim_trace), 1)
    internal_wires = [w for w in sorted(ckt.wires) if w not in ckt.primary_inputs]
    probs = []
    raw_stats = {}

    for w in internal_wires:
        ones = sum(step[w] for step in sim_trace)
        p1 = ones / total_steps
        act = min(p1, 1.0 - p1)
        probs.append(act)
        raw_stats[w] = {"p1": p1, "activity": act}

    if probs:
        sp = sorted(probs)
        med = sp[len(sp) // 2]
        devs = sorted([abs(x - med) for x in probs])
        mad = devs[len(devs) // 2]
        scale = 1.4826 * mad if mad > 1e-6 else 0.02
    else:
        med, scale = 0.25, 0.05

    features_map: Dict[str, List[float]] = {}
    ml_scores: Dict[str, float] = {}
    wire_metrics: Dict[str, dict] = {}

    for w in sorted(ckt.wires):
        g = ckt.gates.get(w)
        norm_depth = depth_map[w] / max_d
        norm_fo = min(fanout[w] / 5.0, 1.0)
        norm_fi = min((len(g.inputs) if g else 0) / 4.0, 1.0)
        is_xor = 1.0 if (g and g.gate_type in ("XOR", "XNOR")) else 0.0
        is_dff = 1.0 if (g and g.gate_type == "DFF") else 0.0
        is_shadow = 1.0 if (w not in coi_po) else 0.0

        if w in raw_stats:
            act = raw_stats[w]["activity"]
            p1 = raw_stats[w]["p1"]
            z_rob = abs(act - med) / scale
        else:
            act, p1, z_rob = 0.5, 0.5, 0.0

        rarity = 1.0 - min(act / 0.05, 1.0)
        z_norm = min(z_rob / 5.0, 1.0)
        reconv = 1.0 if (g and len(g.inputs) >= 2 and any(fanout[i] > 1 for i in g.inputs)) else 0.0

        feats = [1.0, norm_depth, norm_fo, norm_fi, is_xor, is_dff, is_shadow, rarity, z_norm, reconv]
        prob_ml = brain.predict_threat_prob(feats)
        features_map[w] = feats
        ml_scores[w] = round(prob_ml, 4)
        wire_metrics[w] = {
            "p1": round(p1, 5),
            "activity": round(act, 5),
            "huber_z": round(z_rob, 2),
            "ml_prob": round(prob_ml * 100.0, 1),
            "is_shadow": bool(is_shadow > 0.5),
        }

    return features_map, ml_scores, wire_metrics

