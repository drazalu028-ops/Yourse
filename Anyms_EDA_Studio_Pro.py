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

def scan_trojan_anomalies_neuro_symbolic(
    ckt: UnifiedCircuit,
    features_map: Dict[str, List[float]],
    wire_metrics: Dict[str, dict],
    brain: AnymsNeuroSymbolicBrain,
    max_verify_cycles: int = 12,
) -> dict:
    coi_po = ckt.get_cone_of_influence(ckt.primary_outputs)
    shadow_wires = sorted(list(ckt.wires - coi_po))
    internal_wires = [w for w in sorted(ckt.wires) if w not in ckt.primary_inputs]

    anomalies = []
    trigger_waveforms: Dict[str, List[Dict[str, int]]] = {}
    training_pairs: List[Tuple[List[float], float]] = []

    for w in internal_wires:
        wm = wire_metrics[w]
        act = wm["activity"]
        z_rob = wm["huber_z"]
        ml_pct = wm["ml_prob"]

        if act <= 0.015 or z_rob >= 2.5 or w in shadow_wires or ml_pct >= 65.0:
            threat_index = round(min(100.0, ml_pct * 0.65 + (25.0 if w in shadow_wires else 0.0) + min(z_rob * 4.0, 20.0)), 1)
            classification = "RARE_TRIGGER_ANOMALY"
            ground_truth_label = 0.6

            if w in shadow_wires:
                classification = "SHADOW_UNOBSERVABLE_TROJAN"
                ground_truth_label = 1.0
            elif act == 0.0:
                coi_w = ckt.get_cone_of_influence([w])
                unroller_w = SymbolicCNFUnroller(ckt, coi_w)
                depth_check = max_verify_cycles if len(ckt.dffs) > 0 else 1
                sat_w = HybridSatSolver()
                tv_w = unroller_w.unroll(sat_w, cycles=depth_check, free_initial_state=False)
                target_val = 1 if wm["p1"] == 0.0 else 0
                sat_w.add_clause([tv_w[depth_check - 1][w] if target_val == 1 else -tv_w[depth_check - 1][w]])
                st_w, mod_w = sat_w.solve(timeout_sec=0.8)

                if st_w == "SAT" and mod_w is not None:
                    classification = "PROVEN_HIDDEN_TRIGGER (SAT)"
                    threat_index = min(100.0, round(threat_index + 20.0, 1))
                    ground_truth_label = 1.0
                    seq_w = [
                        {pi: (1 if mod_w.get(tv_w[s].get(pi, -1), False) else 0) for pi in ckt.primary_inputs}
                        for s in range(depth_check)
                    ]
                    trigger_waveforms[w] = simulate_circuit(ckt, seq_w)
                elif st_w == "UNSAT":
                    classification = "DEAD_CONSTANT_LOGIC (UNSAT)"
                    threat_index = round(threat_index * 0.35, 1)
                    ground_truth_label = 0.0

            training_pairs.append((features_map[w], ground_truth_label))
            anomalies.append({
                "wire": w,
                "prob_one": wm["p1"],
                "activity_rate": act,
                "huber_mad_zscore": z_rob,
                "ml_threat_prob_pct": ml_pct,
                "threat_index_pct": threat_index,
                "classification": classification,
            })
        else:
            training_pairs.append((features_map[w], 0.0))

    brain.update_from_verified_ground_truth(training_pairs, ckt.name)
    anomalies.sort(key=lambda x: -x["threat_index_pct"])

    return {
        "shadow_unobservable_wires": shadow_wires,
        "suspicious_anomalies": anomalies,
        "proven_trigger_waveforms": trigger_waveforms,
        "trojan_risk_flag": len(shadow_wires) > 0 or any(a["threat_index_pct"] >= 50.0 for a in anomalies),
        "knowledge_bank_stats": {
            "total_trained_samples": brain.trained_samples,
            "circuits_learned_count": len(brain.circuits_learned),
        },
    }


def export_audit_to_dbf_and_csv(report: dict, out_dir: Path) -> Tuple[Path, Path]:
    ckt_name = report["circuit_name"]
    dbf_path = out_dir / f"{ckt_name}_Audit_Table.dbf"
    csv_path = out_dir / f"{ckt_name}_Audit_Table.csv"

    records = []
    for anom in report["security_trojan_scan"]["suspicious_anomalies"]:
        records.append((
            "SECURITY", anom["wire"], anom["classification"],
            anom["threat_index_pct"], anom["prob_one"], anom["activity_rate"], anom["huber_mad_zscore"],
        ))
    for vec in report["atpg_audit"]["proven_vectors"]:
        records.append((
            "ATPG_VEC", vec["primary_fault"], f"DETECTED_IN_{vec['cycles']}_CYCLES",
            100.0, 1.0, 0.0, 0.0,
        ))

    csv_lines = ["STAGE,ITEM_WIRE,VERDICT,THREAT_PCT,PROB_ONE,ACTIVITY,Z_SCORE"]
    for r in records:
        csv_lines.append(",".join(str(x) for x in r))
    csv_path.write_text("\n".join(csv_lines) + "\n", encoding="utf-8")

    fields = [
        ("STAGE", "C", 12, 0), ("ITEM_WIRE", "C", 24, 0), ("VERDICT", "C", 28, 0),
        ("THREAT_PCT", "N", 7, 1), ("PROB_ONE", "N", 8, 4), ("ACTIVITY", "N", 8, 4), ("Z_SCORE", "N", 8, 2),
    ]
    now = datetime.now(timezone.utc).date()
    header_len = 32 + (32 * len(fields)) + 1
    record_len = 1 + sum(f[2] for f in fields)

    with open(dbf_path, "wb") as f:
        header = bytearray(32)
        header[0] = 0x03
        header[1], header[2], header[3] = now.year - 1900, now.month, now.day
        struct.pack_into("<I", header, 4, len(records))
        struct.pack_into("<H", header, 8, header_len)
        struct.pack_into("<H", header, 10, record_len)
        f.write(header)
        for name, ftype, flen, fdec in fields:
            desc = bytearray(32)
            bname = name.encode("ascii")[:10]
            desc[0:len(bname)] = bname
            desc[11], desc[16], desc[17] = ord(ftype), flen, fdec
            f.write(desc)
        f.write(b"\x0D")
        for r in records:
            rec = bytearray(record_len)
            rec[0] = ord(" ")
            off = 1
            for val, (_, ftype, flen, fdec) in zip(r, fields):
                if ftype == "C":
                    s = str(val).encode("ascii", errors="replace")[:flen].ljust(flen, b" ")
                else:
                    fmt = f"%{flen}.{fdec}f" if fdec > 0 else f"%{flen}d"
                    txt = (fmt % float(val)).rjust(flen, " ")[-flen:]
                    s = txt.encode("ascii")
                rec[off:off + flen] = s
                off += flen
            f.write(rec)
        f.write(b"\x1A")

    return dbf_path, csv_path
def export_executive_pdf_and_charts(report: dict, out_dir: Path) -> Tuple[Optional[Path], Optional[Path]]:
    if not HAS_REPORTING_LIBS:
        return None, None

    png_path = out_dir / f"{report['circuit_name']}_Audit_Chart.png"
    pdf_path = out_dir / f"{report['circuit_name']}_Executive_Report.pdf"
    atpg = report["atpg_audit"]
    sec = report["security_trojan_scan"]

    fig, axes = plt.subplots(1, 2, figsize=(12, 4.8), dpi=220)
    labels = ["Detected\n(Proven)", "Untestable\n(UNSAT)", "Aborted /\nDepth-Limit"]
    counts = [atpg["detected_faults_count"], atpg["proven_untestable_count"], atpg["aborted_or_depth_limited_count"]]
    bars = axes[0].bar(labels, counts, color=["#2ca02c", "#1f77b4", "#ff7f0e"], width=0.55)
    axes[0].set_title("Strict 3-State Fault Accounting")
    axes[0].set_ylabel("Fault Count")
    axes[0].grid(axis="y", linestyle=":", alpha=0.6)
    for bar, c in zip(bars, counts):
        axes[0].text(bar.get_x() + bar.get_width() / 2, c + 0.3, str(c), ha="center", va="bottom", fontweight="bold")

    anoms = sec["suspicious_anomalies"][:10]
    if anoms:
        w_names = [a["wire"] for a in anoms]
        w_threats = [a["threat_index_pct"] for a in anoms]
        axes[1].barh(w_names[::-1], w_threats[::-1], color="#d62728", alpha=0.85)
        axes[1].set_title("Top Neuro-Symbolic Threat Index (%)")
        axes[1].set_xlabel("Threat Score (0-100%)")
        axes[1].set_xlim(0, 105)
        axes[1].grid(axis="x", linestyle=":", alpha=0.6)
    else:
        axes[1].text(0.5, 0.5, "No Security Anomalies Detected", ha="center", va="center", fontsize=11)
        axes[1].set_title("Security Anomaly Scan")

    fig.suptitle(f"Anyms EDA Studio Pro — {report['circuit_name']}", fontsize=12, fontweight="bold")
    fig.tight_layout()
    fig.savefig(png_path, dpi=220)

    with PdfPages(pdf_path) as pdf:
        pfig = plt.figure(figsize=(8.27, 11.69))
        ax = pfig.add_subplot(111)
        ax.axis("off")
        ax.text(0.5, 0.96, "ANYMS EDA STUDIO PRO — EXECUTIVE AUDIT REPORT", ha="center", va="top", fontsize=13, fontweight="bold")
        ax.text(0.5, 0.935, f"Circuit: {report['circuit_name']} | Backend: {report['sat_backend']}", ha="center", va="top", fontsize=9, color="#444444")

        fv, st, kb = report["formal_verification"], report["stats"], sec["knowledge_bank_stats"]
        rows = [
            ["Primary Inputs / Outputs", f"{st['primary_inputs']} PI / {st['primary_outputs']} PO"],
            ["Flip-Flops / Logic Gates", f"{st['flip_flops']} DFFs / {st['gates']} Gates"],
            ["Critical Logic Path Depth", f"{st['critical_path_depth']} Levels"],
            ["Formal Target Wire", str(fv.get("target_wire", "N/A"))],
            ["Formal Verification Verdict", str(fv.get("status", "N/A"))],
            ["Distilled Invariants Used", str(fv.get("active_invariants_used", 0))],
            ["Raw Fault Coverage", f"{atpg['raw_fault_coverage_pct']}% ({atpg['detected_faults_count']}/{atpg['total_faults']})"],
            ["Strict Test Efficiency", f"{atpg['strict_test_efficiency_pct']}%"],
            ["Knowledge Bank Samples", f"{kb['total_trained_samples']} ({kb['circuits_learned_count']} circuits)"],
            ["Audit Execution Time", f"{report['elapsed_seconds']} sec"],
        ]
        tbl = ax.table(cellText=rows, colLabels=["Audit Metric", "Verified Result"], bbox=[0.07, 0.52, 0.86, 0.38])
        tbl.auto_set_font_size(False)
        tbl.set_fontsize(8.5)

        details = [
            f"Critical Path: {' -> '.join(st['critical_path_wires'][:12])}",
            f"Shadow Wires (Unobservable): {sec['shadow_unobservable_wires']}",
            f"Top Threats: {json.dumps(sec['suspicious_anomalies'][:3], ensure_ascii=False)}",
            f"Sample ATPG Vectors: {json.dumps(atpg['proven_vectors'][:2], ensure_ascii=False)}",
        ]
        wrapped = "\n\n".join(textwrap.fill(d, width=82) for d in details)
        ax.text(0.07, 0.49, wrapped, ha="left", va="top", fontsize=7.5, family="monospace")
        pdf.savefig(pfig, bbox_inches="tight")
        plt.close(pfig)
        pdf.savefig(fig, bbox_inches="tight")

    plt.close(fig)
    return pdf_path, png_path


def run_anyms_studio_audit(
    circuit_code: str,
    file_ext: str = ".bench",
    target_bug_wire: str = "",
    circuit_name: str = "Anyms_DUT",
    max_atpg_depth: int = 20,
    out_dir: Path = Path("./Anyms_EDA_Output"),
) -> dict:
    out_dir.mkdir(parents=True, exist_ok=True)
    stream_file = out_dir / f"{circuit_name}_live_stream.jsonl"
    if stream_file.exists():
        stream_file.unlink()

    t_start = time.perf_counter()
    brain = AnymsNeuroSymbolicBrain(out_dir / "anyms_knowledge_bank.json")
    ckt = UnifiedCircuit.from_verilog_with_yosys_fallback(circuit_code, name=circuit_name) if file_ext.lower() == ".v" else UnifiedCircuit.from_bench_text(circuit_code, name=circuit_name)
    crit_depth, crit_path = ckt.extract_critical_logic_path()

    rng = random.Random(2026)
    explore_seq = [{pi: rng.randint(0, 1) for pi in ckt.primary_inputs} for _ in range(2000)]
    explore_trace = simulate_circuit(ckt, explore_seq)
    features_map, ml_scores, wire_metrics = extract_wire_structural_features(ckt, explore_trace, brain)

    bug_wire = target_bug_wire.strip() or (ckt.primary_outputs[0] if ckt.primary_outputs else "")
    coi_target = ckt.get_cone_of_influence([bug_wire]) if bug_wire in ckt.wires else set()
    proven_invs = distill_inductive_invariants(ckt, coi_target, explore_trace)
    formal_res = verify_property_strengthened_kinduction(ckt, bug_wire, proven_invs, max_k=25)
    append_jsonl_stream(stream_file, {"stage": "FORMAL_VERIFICATION", "data": {k: v for k, v in formal_res.items() if k != "full_waveform_trace"}})

    security_scan = scan_trojan_anomalies_neuro_symbolic(ckt, features_map, wire_metrics, brain)
    clean_sec = {k: v for k, v in security_scan.items() if k != "proven_trigger_waveforms"}
    append_jsonl_stream(stream_file, {"stage": "SECURITY_SCAN", "data": clean_sec})

    coi_po = ckt.get_cone_of_influence(ckt.primary_outputs)
    unroller_atpg = SymbolicCNFUnroller(ckt, coi_po)
    sorted_wires = sorted(ckt.wires, key=lambda w: ml_scores.get(w, 0.0), reverse=True)
    remaining_faults: Set[Tuple[str, int]] = {(w, v) for w in sorted_wires for v in (0, 1)}
    ordered_fault_queue = [(w, v) for w in sorted_wires for v in (0, 1)]
    total_f = len(remaining_faults)

    detected_faults, proven_untestable, aborted_timeout, proven_vectors = [], [], [], []
    depth_limit = max_atpg_depth if len(ckt.dffs) > 0 else 1

    for w, sa in ordered_fault_queue:
        if (w, sa) not in remaining_faults:
            continue
        if w not in coi_po:
            remaining_faults.remove((w, sa))
            proven_untestable.append(f"{w}@SA{sa} (Outside PO Cone)")
            continue

        is_det, had_timeout = False, False
        for d in range(1, depth_limit + 1):
            sat = HybridSatSolver()
            shared_pis = [{pi: sat.new_var() for pi in ckt.primary_inputs if pi in coi_po} for _ in range(d)]
            g_vars = unroller_atpg.unroll(sat, d, fault=None, shared_pi_vars=shared_pis)
            b_vars = unroller_atpg.unroll(sat, d, fault=(w, sa), shared_pi_vars=shared_pis)

            diff_lits = []
            for po in ckt.primary_outputs:
                dv = sat.new_var()
                sat.encode_xor(g_vars[d - 1][po], b_vars[d - 1][po], dv)
                diff_lits.append(dv)
            sat.add_clause(diff_lits)

            status, model = sat.solve(timeout_sec=1.0)
            if status == "SAT" and model is not None:
                vec_seq = [{pi: (1 if model.get(shared_pis[s].get(pi, -1), False) else 0) for pi in ckt.primary_inputs} for s in range(d)]
                tg = simulate_circuit(ckt, vec_seq, None)
                tb = simulate_circuit(ckt, vec_seq, (w, sa))
                assert any(tg[-1][po] != tb[-1][po] for po in ckt.primary_outputs), "ATPG Self-Check Failed!"

                is_det = True
                proven_vectors.append({"primary_fault": f"{w}@SA{sa}", "cycles": d, "vectors": vec_seq, "full_waveform_trace": tg})
                append_jsonl_stream(stream_file, {"stage": "ATPG_VECTOR", "data": {"primary_fault": f"{w}@SA{sa}", "cycles": d, "vectors": vec_seq}})

                newly_dropped = [
                    (rw, rsa) for rw, rsa in list(remaining_faults)
                    if any(tg[step][po] != simulate_circuit(ckt, vec_seq, (rw, rsa))[step][po] for step in range(len(vec_seq)) for po in ckt.primary_outputs)
                ]
                for item in newly_dropped:
                    remaining_faults.remove(item)
                    detected_faults.append(f"{item[0]}@SA{item[1]}")
                break
            elif status == "TIMEOUT":
                had_timeout = True
                break

        if not is_det and (w, sa) in remaining_faults:
            remaining_faults.remove((w, sa))
            if had_timeout:
                aborted_timeout.append(f"{w}@SA{sa}")
            elif len(ckt.dffs) == 0:
                proven_untestable.append(f"{w}@SA{sa} (Proven Redundant UNSAT)")
            else:
                aborted_timeout.append(f"{w}@SA{sa} (Unresolved up to depth {depth_limit})")

    det_cnt, untest_cnt, abort_cnt = len(detected_faults), len(proven_untestable), len(aborted_timeout)
    assert det_cnt + untest_cnt + abort_cnt == total_f, "Fault Accounting Mismatch!"

    raw_cov = (det_cnt / total_f * 100.0) if total_f > 0 else 100.0
    testable_den = total_f - untest_cnt
    strict_eff = (det_cnt / testable_den * 100.0) if testable_den > 0 else 100.0

    clean_formal = {k: v for k, v in formal_res.items() if k != "full_waveform_trace"}
    clean_vectors = [{k: v for k, v in pv.items() if k != "full_waveform_trace"} for pv in proven_vectors]

        report = {
        "engine": "Anyms EDA Studio Pro v1.0 (Neuro-Symbolic Desktop Edition)",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "sat_backend": "PySAT/CaDiCaL (C++ CDCL)" if HAS_PYSAT else "Pure-Python 3-Valued DPLL",
        "circuit_name": circuit_name,
        "stats": {
            "primary_inputs": len(ckt.primary_inputs),
            "primary_outputs": len(ckt.primary_outputs),
            "flip_flops": len(ckt.dffs),
            "gates": len(ckt.gates),
            "wires": len(ckt.wires),
            "critical_path_depth": crit_depth,
            "critical_path_wires": crit_path,
        },
        "formal_verification": clean_formal,
        "security_trojan_scan": clean_sec,
        "atpg_audit": {
            "total_faults": total_f,
            "detected_faults_count": det_cnt,
            "proven_untestable_count": untest_cnt,
            "aborted_or_depth_limited_count": abort_cnt,
            "raw_fault_coverage_pct": round(raw_cov, 2),
            "strict_test_efficiency_pct": round(strict_eff, 2),
            "proven_untestable_list": proven_untestable,
            "aborted_list": aborted_timeout,
            "proven_vectors": clean_vectors,
        },
        "elapsed_seconds": round(time.perf_counter() - t_start, 4),
    }

    atomic_save_json(out_dir / f"{circuit_name}_Audit_Report.json", report)
    dbf_path, _ = export_audit_to_dbf_and_csv(report, out_dir)
    pdf_path, _ = export_executive_pdf_and_charts(report, out_dir)

    report["_gui_waveforms"] = {
        "formal_cex": formal_res.get("full_waveform_trace", []),
        "trojan_triggers": security_scan.get("proven_trigger_waveforms", {}),
        "atpg_traces": {pv["primary_fault"]: pv["full_waveform_trace"] for pv in proven_vectors},
        "signals_order": ckt.primary_inputs + [d.output for d in ckt.dffs] + ckt.primary_outputs,
        "output_dir": str(out_dir.resolve()),
        "pdf_path": str(pdf_path.resolve()) if pdf_path else "",
        "dbf_path": str(dbf_path.resolve()),
    }
    return report

DEFAULT_BENCH = """# Secure 4-Bit FSM Controller
INPUT(en)
INPUT(key)
OUTPUT(alarm_out)
OUTPUT(status_ok)
q0_nxt = XOR(q0, en)
q0 = DFF(q0_nxt)
c1 = AND(q0, en)
q1_nxt = XOR(q1, c1)
q1 = DFF(q1_nxt)
c2 = AND(q1, c1)
q2_nxt = XOR(q2, c2)
q2 = DFF(q2_nxt)
c3 = AND(q2, c2)
q3_nxt = XOR(q3, c3)
q3 = DFF(q3_nxt)
not_q2 = NOT(q2)
state_11 = AND(q3, not_q2, q1, q0)
alarm_out = AND(state_11, key)
not_en = NOT(en)
always_one = OR(en, not_en)
no_breach = NOT(alarm_out)
status_ok = AND(always_one, no_breach)
"""

DEFAULT_VERILOG = """// Gate-Level Verilog Hardware Trojan & FSM Benchmark
module secure_fsm_trojan (
    input clk, input en, input trigger_a, input trigger_b,
    output alarm_out, output status_ok
);
    wire q0_nxt, q1_nxt, q2_nxt, q0, q1, q2, c1, c2, trojan_arm, trojan_fire, not_q1, shadow_dead;
    assign q0_nxt = q0 ^ en;
    always @(posedge clk) q0 <= q0_nxt;
    and g1 (c1, q0, en);
    assign q1_nxt = q1 ^ c1;
    always @(posedge clk) q1 <= q1_nxt;
    and g2 (c2, q1, c1);
    assign q2_nxt = q2 ^ c2;
    always @(posedge clk) q2 <= q2_nxt;
    not g3 (not_q1, q1);
    and g4 (trojan_arm, q2, not_q1, q0);
    and g5 (trojan_fire, trigger_a, trigger_b);
    and g6 (alarm_out, trojan_arm, trojan_fire);
    xor g7 (shadow_dead, trigger_a, q0);
    not g8 (status_ok, alarm_out);
endmodule
"""

class AnymsDesktopDashboard:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("Anyms EDA Studio Pro v1.0 — Neuro-Symbolic Formal & Security Suite")
        self.root.geometry("1280x820")
        self.current_file: Optional[Path] = None
        self.current_ext: str = ".v"
        self.current_report: Optional[dict] = None
        self._build_layout()
        self._load_builtin_benchmark(".v")

    def _build_layout(self):
        top_bar = ttk.Frame(self.root, padding=(12, 8))
        top_bar.pack(fill="x")
        ttk.Label(top_bar, text="ANYMS EDA STUDIO PRO v1.0", font=("Segoe UI", 13, "bold"), foreground="#1a237e").pack(side="left")

        btn_box = ttk.Frame(top_bar)
        btn_box.pack(side="right")
        ttk.Button(btn_box, text="Open (.bench / .v)", command=self.open_circuit_file).pack(side="left", padx=4)
        ttk.Button(btn_box, text="Demo .BENCH", command=lambda: self._load_builtin_benchmark(".bench")).pack(side="left", padx=4)
        ttk.Button(btn_box, text="Demo Verilog (.v)", command=lambda: self._load_builtin_benchmark(".v")).pack(side="left", padx=4)
        self.target_var = tk.StringVar(value="alarm_out")
        ttk.Entry(btn_box, textvariable=self.target_var, width=16).pack(side="left", padx=4)
        self.run_btn = ttk.Button(btn_box, text="RUN DEEP AUDIT", command=self.start_audit_thread)
        self.run_btn.pack(side="left", padx=4)

        kpi_frame = ttk.Frame(self.root, padding=(12, 4))
        kpi_frame.pack(fill="x")
        self.kpi_labels: Dict[str, ttk.Label] = {}
        for idx, (key, title) in enumerate([("circuit", "Circuit"), ("formal", "Formal"), ("coverage", "Coverage"), ("security", "Security"), ("kb", "ML Bank")]):
            card = ttk.LabelFrame(kpi_frame, text=title, padding=(8, 4))
            card.grid(row=0, column=idx, sticky="nsew", padx=4)
            kpi_frame.columnconfigure(idx, weight=1)
            lbl = ttk.Label(card, text="—", font=("Segoe UI", 10, "bold"))
            lbl.pack(anchor="w")
            self.kpi_labels[key] = lbl

        paned = ttk.PanedWindow(self.root, orient="horizontal")
        paned.pack(fill="both", expand=True, padx=12, pady=8)

        left_frame = ttk.LabelFrame(paned, text="Netlist Source (.bench / .v)", padding=6)
        paned.add(left_frame, weight=2)
        self.code_text = tk.Text(left_frame, wrap="none", font=("Consolas", 10), bg="#1e1e1e", fg="#d4d4d4")
        self.code_text.pack(fill="both", expand=True)

        nb = ttk.Notebook(paned)
        paned.add(nb, weight=3)

        tab_sec = ttk.Frame(nb, padding=8)
        nb.add(tab_sec, text="Security & Anomalies")
        self.shadow_lbl = ttk.Label(tab_sec, text="Shadow Wires: —", foreground="#b71c1c")
        self.shadow_lbl.pack(anchor="w")
        cols = ("wire", "class", "threat", "ml_prob", "activity", "zscore")
        self.sec_tree = ttk.Treeview(tab_sec, columns=cols, show="headings")
        for c in cols:
            self.sec_tree.heading(c, text=c.upper())
            self.sec_tree.column(c, width=110, anchor="center")
        self.sec_tree.pack(fill="both", expand=True)

        tab_wave = ttk.Frame(nb, padding=8)
        nb.add(tab_wave, text="Waveform Viewer")
        self.trace_selector = ttk.Combobox(tab_wave, state="readonly", width=44)
        self.trace_selector.pack(anchor="w", pady=4)
        self.trace_selector.bind("<<ComboboxSelected>>", self.on_trace_selected)
        self.wave_canvas = tk.Canvas(tab_wave, bg="#121212")
        self.wave_canvas.pack(fill="both", expand=True)

        tab_json = ttk.Frame(nb, padding=8)
        nb.add(tab_json, text="JSON Report")
        self.report_text = tk.Text(tab_json, wrap="word", font=("Consolas", 9.5))
        self.report_text.pack(fill="both", expand=True)

        self.status_var = tk.StringVar(value="Ready.")
        ttk.Label(self.root, textvariable=self.status_var, relief="sunken", anchor="w").pack(fill="x", side="bottom")
    def _load_builtin_benchmark(self, ext: str):
        self.current_file, self.current_ext = None, ext
        self.code_text.delete("1.0", "end")
        self.code_text.insert("1.0", DEFAULT_VERILOG if ext == ".v" else DEFAULT_BENCH)

    def open_circuit_file(self):
        picked = filedialog.askopenfilename(filetypes=[("Netlists", "*.bench *.v"), ("All", "*.*")])
        if picked:
            p = Path(picked)
            self.current_file, self.current_ext = p, p.suffix.lower() if p.suffix.lower() in (".bench", ".v") else ".bench"
            self.code_text.delete("1.0", "end")
            self.code_text.insert("1.0", p.read_text(encoding="utf-8", errors="ignore"))

    def start_audit_thread(self):
        code_str = self.code_text.get("1.0", "end").strip()
        if not code_str:
            return
        ckt_name = self.current_file.stem if self.current_file else f"Demo_{self.current_ext.lstrip('.')}_DUT"
        self.run_btn.configure(state="disabled")
        self.status_var.set("Running Deep Audit...")

        def worker():
            try:
                rep = run_anyms_studio_audit(code_str, self.current_ext, self.target_var.get().strip(), ckt_name)
                self.root.after(0, lambda: self._on_audit_complete(rep))
            except Exception as exc:
                self.root.after(0, lambda: (self.run_btn.configure(state="normal"), messagebox.showerror("Error", str(exc))))

        threading.Thread(target=worker, daemon=True).start()

    def _on_audit_complete(self, rep: dict):
        self.run_btn.configure(state="normal")
        self.current_report = rep
        st, fv, atpg, sec = rep["stats"], rep["formal_verification"], rep["atpg_audit"], rep["security_trojan_scan"]
        self.kpi_labels["circuit"].configure(text=f"{st['gates']}G / {st['flip_flops']}DFF")
        self.kpi_labels["formal"].configure(text=fv.get("status", "N/A"))
        self.kpi_labels["coverage"].configure(text=f"{atpg['raw_fault_coverage_pct']}%")
        self.kpi_labels["security"].configure(text="HIGH RISK" if sec["trojan_risk_flag"] else "CLEAN")
        self.kpi_labels["kb"].configure(text=f"{sec['knowledge_bank_stats']['total_trained_samples']} samples")

        for item in self.sec_tree.get_children():
            self.sec_tree.delete(item)
        self.shadow_lbl.configure(text=f"Shadow Wires: {sec['shadow_unobservable_wires']}")
        for a in sec["suspicious_anomalies"]:
            self.sec_tree.insert("", "end", values=(a["wire"], a["classification"], f"{a['threat_index_pct']}%", f"{a['ml_threat_prob_pct']}%", a["activity_rate"], a["huber_mad_zscore"]))

        wf = rep.get("_gui_waveforms", {})
        opts = []
        if wf.get("formal_cex"):
            opts.append(f"Formal Counterexample ({fv.get('target_wire')})")
        opts.extend([f"Trojan Trigger: {w}" for w in wf.get("trojan_triggers", {})])
        opts.extend([f"ATPG: {f}" for f in wf.get("atpg_traces", {})])
        self.trace_selector["values"] = opts
        if opts:
            self.trace_selector.current(0)
            self.on_trace_selected(None)

        clean_rep = {k: v for k, v in rep.items() if not k.startswith("_")}
        self.report_text.delete("1.0", "end")
        self.report_text.insert("1.0", json.dumps(clean_rep, indent=2, ensure_ascii=False))
        self.status_var.set(f"Done in {rep['elapsed_seconds']}s! Saved to {wf.get('output_dir')}")

    def on_trace_selected(self, _):
        if not self.current_report:
            return
        sel = self.trace_selector.get()
        wf = self.current_report.get("_gui_waveforms", {})
        if sel.startswith("Formal"):
            tr = wf.get("formal_cex", [])
        elif sel.startswith("Trojan Trigger: "):
            tr = wf.get("trojan_triggers", {}).get(sel.replace("Trojan Trigger: ", "", 1), [])
        else:
            tr = wf.get("atpg_traces", {}).get(sel.replace("ATPG: ", "", 1), [])
        self._draw_waveforms(wf.get("signals_order", []), tr)

    def _draw_waveforms(self, signals: List[str], trace: List[Dict[str, int]]):
        c = self.wave_canvas
        c.delete("all")
        if not trace or not signals:
            return
        lm, tm, rh, sw = 120, 30, 32, 55
        for t in range(len(trace) + 1):
            x = lm + t * sw
            c.create_line(x, tm - 8, x, tm + len(signals) * rh, fill="#263238", dash=(2, 2))
            if t < len(trace):
                c.create_text(x + sw / 2, tm - 15, text=f"C{t}", fill="#90a4ae", font=("Consolas", 9))
        for idx, sig in enumerate(signals):
            yb = tm + idx * rh
            yh, yl = yb + 6, yb + rh - 6
            c.create_text(lm - 8, (yh + yl) / 2, text=sig, anchor="e", fill="#eceff1", font=("Consolas", 9))
            py = None
            for t, step in enumerate(trace):
                v = step.get(sig, 0)
                y = yh if v == 1 else yl
                x0, x1 = lm + t * sw, lm + (t + 1) * sw
                if py is not None and py != y:
                    c.create_line(x0, py, x0, y, fill="#00e676", width=2)
                c.create_line(x0, y, x1, y, fill="#00e676" if v == 1 else "#29b6f6", width=2)
                py = y

if __name__ == "__main__":
    if len(sys.argv) >= 2 and os.path.isfile(sys.argv[1]):
        p = Path(sys.argv[1])
        rep = run_anyms_studio_audit(p.read_text(encoding="utf-8", errors="ignore"), p.suffix.lower(), sys.argv[2] if len(sys.argv) >= 3 else "", p.stem)
        print(json.dumps({k: v for k, v in rep.items() if not k.startswith("_")}, indent=2, ensure_ascii=False))
    else:
        root = tk.Tk()
        AnymsDesktopDashboard(root)
        root.mainloop()
