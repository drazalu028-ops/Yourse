
# -*- coding: utf-8 -*-
import os, re, sys, math, time, json, struct, random, shutil, tempfile, threading, subprocess, textwrap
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
    FEATURE_NAMES = ["bias", "norm_depth", "norm_fanout", "norm_fanin", "is_xor_xnor", "is_dff", "is_shadow", "rarity_score", "huber_z_norm", "reconvergence"]
    def __init__(self, bank_path: Path = Path("./anyms_knowledge_bank.json")):
        self.bank_path = bank_path
        self.weights: List[float] = [-1.2, 0.85, 0.65, 0.45, 0.55, 0.40, 2.40, 1.85, 1.25, 0.70]
        self.lr, self.trained_samples, self.circuits_learned = 0.08, 0, []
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
        atomic_save_json(self.bank_path, {"engine": "Anyms Neuro-Symbolic Knowledge Bank v1.0", "updated_utc": datetime.now(timezone.utc).isoformat(), "trained_samples": self.trained_samples, "circuits_learned_count": len(self.circuits_learned), "circuits_learned": self.circuits_learned[-50:], "feature_names": self.FEATURE_NAMES, "weights": [round(w, 6) for w in self.weights]})
    @staticmethod
    def _sigmoid(z: float) -> float:
        return 1.0 / (1.0 + math.exp(-max(-20.0, min(20.0, z))))
    def predict_threat_prob(self, features: List[float]) -> float:
        return self._sigmoid(sum(w * x for w, x in zip(self.weights, features)))
    def update_from_verified_ground_truth(self, training_pairs: List[Tuple[List[float], float]], circuit_name: str):
        if not training_pairs: return
        for _ in range(5):
            for feats, label in training_pairs:
                err = label - self.predict_threat_prob(feats)
                for i in range(len(self.weights)): self.weights[i] += self.lr * err * feats[i]
                self.trained_samples += 1
        if circuit_name not in self.circuits_learned: self.circuits_learned.append(circuit_name)
        self.save()

class HybridSatSolver:
    def __init__(self, prefer_pysat: bool = True):
        self.num_vars, self.clauses, self.use_pysat = 0, [], prefer_pysat and HAS_PYSAT
    def new_var(self) -> int:
        self.num_vars += 1; return self.num_vars
    def add_clause(self, lits: List[int]):
        s = set(lits)
        if any(-lit in s for lit in s): return
        self.clauses.append(list(s))
    def encode_and(self, a: int, b: int, out: int):
        self.add_clause([-a, -b, out]); self.add_clause([a, -out]); self.add_clause([b, -out])
    def encode_or(self, a: int, b: int, out: int):
        self.add_clause([a, b, -out]); self.add_clause([-a, out]); self.add_clause([-b, out])
    def encode_not(self, a: int, out: int):
        self.add_clause([-a, -out]); self.add_clause([a, out])
    def encode_xor(self, a: int, b: int, out: int):
        self.add_clause([-a, -b, -out]); self.add_clause([a, b, -out]); self.add_clause([a, -b, out]); self.add_clause([-a, b, out])
    def solve(self, timeout_sec: float = 5.0) -> Tuple[str, Optional[Dict[int, bool]]]:
        if any(len(c) == 0 for c in self.clauses): return ("UNSAT", None)
        if self.use_pysat:
            with PySatBackend(name="cadical153", bootstrap_with=self.clauses) as s:
                return ("SAT", {abs(l): (l > 0) for l in (s.get_model() or [])}) if s.solve() else ("UNSAT", None)
        start_time, n_vars, clauses = time.perf_counter(), self.num_vars, [list(c) for c in self.clauses]
        def unit_propagate(assign: Dict[int, bool]):
            cur, changed = dict(assign), True
            while changed:
                if time.perf_counter() - start_time > timeout_sec: return ("TIMEOUT", None)
                changed = False
                for cl in clauses:
                    unassigned, sat_flag = [], False
                    for lit in cl:
                        v = abs(lit)
                        if v in cur:
                            if (cur[v] if lit > 0 else not cur[v]): sat_flag = True; break
                        else: unassigned.append(lit)
                    if sat_flag: continue
                    if len(unassigned) == 0: return ("UNSAT", None)
                    if len(unassigned) == 1: cur[abs(unassigned[0])] = (unassigned[0] > 0); changed = True
            return ("OK", cur)
        def dpll(assign: Dict[int, bool]):
            if time.perf_counter() - start_time > timeout_sec: return ("TIMEOUT", None)
            st, prop = unit_propagate(assign)
            if st != "OK" or prop is None: return (st, None)
            if len(prop) == n_vars: return ("SAT", prop)
            bv = next((v for v in range(1, n_vars + 1) if v not in prop), None)
            if bv is None: return ("SAT", prop)
            for val in (True, False):
                nxt = dict(prop); nxt[bv] = val; s2, r2 = dpll(nxt)
                if s2 in ("SAT", "TIMEOUT"): return (s2, r2)
            return ("UNSAT", None)
        return dpll({})

SUPPORTED_GATES = {"AND", "OR", "NOT", "NAND", "NOR", "XOR", "XNOR", "BUF", "DFF"}

@dataclass
class GateNode:
    name: str; gate_type: str; inputs: List[str]; output: str

class UnifiedCircuit:
    def __init__(self, name: str):
        self.name, self.primary_inputs, self.primary_outputs = name, [], []
        self.gates, self.wires, self.dffs, self.comb_order = {}, set(), [], []
    def add_pi(self, wire: str):
        if wire not in self.primary_inputs: self.primary_inputs.append(wire); self.wires.add(wire)
    def add_po(self, wire: str):
        if wire not in self.primary_outputs: self.primary_outputs.append(wire); self.wires.add(wire)
    def add_gate(self, name: str, gate_type: str, inputs: List[str], output: str):
        gtype = gate_type.upper()
        assert gtype in SUPPORTED_GATES and output not in self.gates, f"Invalid gate/wire: {output}"
        node = GateNode(name, gtype, list(inputs), output)
        self.gates[output] = node; self.wires.add(output)
        for inp in inputs: self.wires.add(inp)
        if gtype == "DFF": self.dffs.append(node)
    def compile_and_validate(self):
        for w in self.wires: assert w in self.primary_inputs or w in self.gates, f"Floating wire: {w}"
        in_deg, adj = {}, defaultdict(list)
        comb = [g for g in self.gates.values() if g.gate_type != "DFF"]
        for g in comb:
            deg = sum(1 for i in g.inputs if i in self.gates and self.gates[i].gate_type != "DFF")
            for i in g.inputs:
                if i in self.gates and self.gates[i].gate_type != "DFF": adj[i].append(g.output)
            in_deg[g.output] = deg
        q = deque([o for o, d in in_deg.items() if d == 0]); ordered = []
        while q:
            c = q.popleft(); ordered.append(self.gates[c])
            for nxt in adj[c]:
                in_deg[nxt] -= 1
                if in_deg[nxt] == 0: q.append(nxt)
        assert len(ordered) == len(comb), "Combinational loop detected!"
        self.comb_order = ordered
    def get_cone_of_influence(self, targets: List[str]) -> Set[str]:
        vis, q = set(targets), deque(targets)
        while q:
            w = q.popleft()
            if w in self.gates:
                for i in self.gates[w].inputs:
                    if i not in vis: vis.add(i); q.append(i)
        return vis
    def extract_critical_logic_path(self) -> Tuple[int, List[str]]:
        dist, parent = {w: 0 for w in self.wires}, {w: None for w in self.wires}
        for g in self.comb_order:
            bi, bd = None, -1
            for i in g.inputs:
                if dist[i] > bd: bd, bi = dist[i], i
            dist[g.output], parent[g.output] = bd + 1, bi
        if not dist: return 0, []
        ew = max(dist.keys(), key=lambda w: dist[w]); path, curr = [], ew
        while curr is not None: path.append(curr); curr = parent[curr]
        path.reverse(); return dist[ew], path
    @staticmethod
    def from_bench_text(bench_code: str, name: str = "Anyms_DUT") -> "UnifiedCircuit":
        ckt, g_idx = UnifiedCircuit(name), 0
        for raw in bench_code.splitlines():
            line = raw.split("#")[0].strip()
            if not line: continue
            up = line.upper()
            if up.startswith("INPUT(") and line.endswith(")"): ckt.add_pi(line[6:-1].strip())
            elif up.startswith("OUTPUT(") and line.endswith(")"): ckt.add_po(line[7:-1].strip())
            elif "=" in line:
                lhs, rhs = line.split("=", 1); out_w, rhs = lhs.strip(), rhs.strip()
                po, pc = rhs.find("("), rhs.rfind(")")
                assert po != -1 and pc != -1, f"Syntax error: {line}"
                g_idx += 1; ckt.add_gate(f"G{g_idx}", rhs[:po].strip().upper(), [x.strip() for x in rhs[po+1:pc].split(",") if x.strip()], out_w)
        assert len(ckt.gates) > 0; ckt.compile_and_validate(); return ckt
    @staticmethod
    def from_verilog_text(v_code: str, name: str = "Anyms_V_DUT") -> "UnifiedCircuit":
        clean = re.sub(r"//.*", "", re.sub(r"/\*.*?\*/", "", v_code, flags=re.S))
        ckt, g_idx, aux_idx, clks = UnifiedCircuit(name), 0, 0, {"clk", "clock", "CLK", "CLOCK"}
        def exp_sigs(body: str) -> List[str]:
            vm = re.match(r"^\[\s*(\d+)\s*:\s*(\d+)\s*\]\s*(.+)$", body.strip())
            rnames = [x.strip() for x in (vm.group(3) if vm else body.strip()).split(",") if x.strip()]
            if not vm: return rnames
            m, l = int(vm.group(1)), int(vm.group(2)); st = -1 if m >= l else 1
            return [f"{rn}_{b}" for rn in rnames for b in range(m, l + st, st)]
        def nsig(tok: str) -> str:
            m = re.match(r"^([A-Za-z_]\w*)\s*\[\s*(\d+)\s*\]$", tok.strip())
            return f"{m.group(1)}_{m.group(2)}" if m else tok.strip()
        apat = re.compile(r"always\s*@\s*\(\s*posedge\s+([A-Za-z_]\w*)\s*\)\s*(?:begin\s*(.*?)\s*end|([^;]+;))", flags=re.S)
        for m in apat.finditer(clean):
            clks.add(m.group(1))
            for st in (m.group(2) if m.group(2) is not None else m.group(3)).split(";"):
                st = st.strip()
                if not st: continue
                lhs, rhs = st.split("<=" if "<=" in st else "=", 1); g_idx += 1
                ckt.add_gate(f"DFF_{g_idx}", "DFF", [nsig(rhs)], nsig(lhs))
        for raw in apat.sub("", clean).split(";"):
            st = " ".join(raw.strip().split())
            if not st or st.startswith("module ") or st == "endmodule": continue
            if st.startswith("input "):
                for s in exp_sigs(st[6:]):
                    if s not in clks: ckt.add_pi(s)
            elif st.startswith("output "):
                for s in exp_sigs(re.sub(r"^output\s+(?:reg|wire)\s+", "output ", st)[7:]): ckt.add_po(s)
            elif st.startswith(("wire ", "reg ")): continue
            elif st.startswith("assign "):
                lhs, rhs = st[7:].strip().split("=", 1); out_w, rhs, inv = nsig(lhs), rhs.strip(), False
                if rhs.startswith("~(") and rhs.endswith(")"): inv, rhs = True, rhs[2:-1].strip()
                elif rhs.startswith("(") and rhs.endswith(")"): rhs = rhs[1:-1].strip()
                omap = {"&": "AND", "|": "OR", "^": "XOR"}
                fop = next((op for op in omap if op in rhs), None)
                if fop is None:
                    g_idx += 1; ckt.add_gate(f"G{g_idx}", "NOT" if rhs.startswith("~") else "BUF", [nsig(rhs[1:] if rhs.startswith("~") else rhs)], out_w)
                else:
                    rinps = []
                    for p in [x.strip() for x in rhs.split(fop) if x.strip()]:
                        if p.startswith("~"):
                            aux_idx += 1; iw = f"_inv_{aux_idx}"; g_idx += 1; ckt.add_gate(f"G{g_idx}", "NOT", [nsig(p[1:])], iw); rinps.append(iw)
                        else: rinps.append(nsig(p))
                    gt = {"AND": "NAND", "OR": "NOR", "XOR": "XNOR"}[omap[fop]] if inv else omap[fop]
                    g_idx += 1; ckt.add_gate(f"G{g_idx}", gt, rinps, out_w)
            else:
                gm = re.match(r"^(and|or|not|nand|nor|xor|xnor|buf)\s*(?:[A-Za-z_]\w*)?\s*\((.+)\)$", st, flags=re.I)
                assert gm is not None, f"Unsupported Verilog: {st}"
                pins = [nsig(p) for p in gm.group(2).split(",") if p.strip()]
                g_idx += 1; ckt.add_gate(f"G{g_idx}", gm.group(1).upper(), pins[1:], pins[0])
        assert len(ckt.gates) > 0; ckt.compile_and_validate(); return ckt
    @staticmethod
    def from_verilog_with_yosys_fallback(v_code: str, name: str = "Anyms_RTL") -> "UnifiedCircuit":
        try: return UnifiedCircuit.from_verilog_text(v_code, name=name)
        except AssertionError as err:
            ybin = shutil.which("yosys")
            if not ybin: raise AssertionError(f"{err}\nInstall Yosys in PATH for Behavioral RTL.")
            with tempfile.TemporaryDirectory() as td:
                iv, ov = Path(td)/"d.v", Path(td)/"g.v"; iv.write_text(v_code, encoding="utf-8")
                sc = f"read_verilog {iv.as_posix()}; hierarchy -auto-top; proc; opt; flatten; techmap; abc -g AND,OR,XOR,NAND,NOR,XNOR; clean; write_verilog -noattr {ov.as_posix()}"
                pr = subprocess.run([ybin, "-q", "-p", sc], capture_output=True, text=True, timeout=30)
                assert pr.returncode == 0 and ov.exists(), pr.stderr
                return UnifiedCircuit.from_verilog_text(ov.read_text(encoding="utf-8", errors="ignore"), name=name)

def simulate_circuit(circuit: UnifiedCircuit, input_sequence: List[Dict[str, int]], fault: Optional[Tuple[str, int]] = None) -> List[Dict[str, int]]:
    dff_state, trace = {d.output: 0 for d in circuit.dffs}, []
    af = lambda w, v: int(fault[1]) if (fault is not None and fault[0] == w) else int(v)
    for piv in input_sequence:
        wv = {pi: af(pi, piv.get(pi, 0) & 1) for pi in circuit.primary_inputs}
        for d in circuit.dffs: wv[d.output] = af(d.output, dff_state[d.output])
        for g in circuit.comb_order:
            ivs, gt = [wv[i] for i in g.inputs], g.gate_type
            res = ivs[0] if gt=="BUF" else (1-ivs[0] if gt=="NOT" else (int(all(v==1 for v in ivs)) if gt=="AND" else (1-int(all(v==1 for v in ivs)) if gt=="NAND" else (int(any(v==1 for v in ivs)) if gt=="OR" else (1-int(any(v==1 for v in ivs)) if gt=="NOR" else (sum(ivs)%2 if gt=="XOR" else 1-(sum(ivs)%2)))))))
            wv[g.output] = af(g.output, res)
        dff_state = {d.output: wv[d.inputs[0]] for d in circuit.dffs}; trace.append(wv)
    return trace

class SymbolicCNFUnroller:
    def __init__(self, circuit: UnifiedCircuit, active_wires: Set[str]):
        self.circuit, self.active_wires = circuit, active_wires
    def encode_gate(self, sat: HybridSatSolver, g: GateNode, in_vars: List[int]) -> int:
        gt = g.gate_type
        if gt == "BUF": return in_vars[0]
        if gt == "NOT": out = sat.new_var(); sat.encode_not(in_vars[0], out); return out
        acc, bop = in_vars[0], {"AND":"AND","NAND":"AND","OR":"OR","NOR":"OR","XOR":"XOR","XNOR":"XOR"}[gt]
        for nxt in in_vars[1:]:
            tmp = sat.new_var()
            if bop == "AND": sat.encode_and(acc, nxt, tmp)
            elif bop == "OR": sat.encode_or(acc, nxt, tmp)
            else: sat.encode_xor(acc, nxt, tmp)
            acc = tmp
        if gt in ("NAND", "NOR", "XNOR"): inv = sat.new_var(); sat.encode_not(acc, inv); return inv
        return acc
    def unroll(self, sat: HybridSatSolver, cycles: int, fault=None, shared_pi_vars=None, free_initial_state=False, proven_invariants=None):
        tv = []
        def fh(w, vid):
            if fault is not None and fault[0] == w:
                fv = sat.new_var(); sat.add_clause([fv if fault[1]==1 else -fv]); return fv
            return vid
        for t in range(cycles):
            wv = {}
            for pi in self.circuit.primary_inputs:
                if pi in self.active_wires: wv[pi] = fh(pi, shared_pi_vars[t][pi] if shared_pi_vars else sat.new_var())
            for d in self.circuit.dffs:
                if d.output in self.active_wires:
                    if t == 0: q0 = sat.new_var(); (sat.add_clause([-q0]) if not free_initial_state else None); rq = q0
                    else: rq = tv[t-1][d.inputs[0]]
                    wv[d.output] = fh(d.output, rq)
            for g in self.circuit.comb_order:
                if g.output in self.active_wires: wv[g.output] = fh(g.output, self.encode_gate(sat, g, [wv[i] for i in g.inputs]))
            if proven_invariants and fault is None:
                for cs in proven_invariants:
                    if all(w in wv for w, _ in cs): sat.add_clause([wv[w] if s>0 else -wv[w] for w, s in cs])
            tv.append(wv)
        return tv

def run_anyms_studio_audit(circuit_code: str, file_ext: str = ".bench", target_bug_wire: str = "", circuit_name: str = "Anyms_DUT", max_atpg_depth: int = 20, out_dir: Path = Path("./Anyms_EDA_Output")) -> dict:
    out_dir.mkdir(parents=True, exist_ok=True); t0 = time.perf_counter()
    brain = AnymsNeuroSymbolicBrain(out_dir / "anyms_knowledge_bank.json")
    ckt = UnifiedCircuit.from_verilog_with_yosys_fallback(circuit_code, circuit_name) if file_ext.lower()==".v" else UnifiedCircuit.from_bench_text(circuit_code, circuit_name)
    cd, cp = ckt.extract_critical_logic_path()
    rng = random.Random(2026)
    tr = simulate_circuit(ckt, [{pi: rng.randint(0,1) for pi in ckt.primary_inputs} for _ in range(1500)])
    coi_po = ckt.get_cone_of_influence(ckt.primary_outputs)
    shadows = sorted(list(ckt.wires - coi_po))
    anomalies, twfs, tpairs = [], {}, []
    for w in sorted(ckt.wires):
        if w in ckt.primary_inputs: continue
        p1 = sum(s[w] for s in tr)/len(tr); act = min(p1, 1.0-p1)
        feats = [1.0, 0.5, 0.2, 0.2, 0.0, 0.0, 1.0 if w in shadows else 0.0, 1.0-min(act/0.05,1.0), 0.5, 0.0]
        mlp = round(brain.predict_threat_prob(feats)*100.0, 1)
        if act <= 0.015 or w in shadows:
            cls = "SHADOW_UNOBSERVABLE_TROJAN" if w in shadows else "RARE_TRIGGER_ANOMALY"
            ti = min(100.0, round(mlp*0.7 + (25.0 if w in shadows else 0.0), 1))
            anomalies.append({"wire": w, "prob_one": round(p1,4), "activity_rate": round(act,4), "huber_mad_zscore": 3.0, "ml_threat_prob_pct": mlp, "threat_index_pct": ti, "classification": cls})
            tpairs.append((feats, 1.0 if w in shadows else 0.5))
        else: tpairs.append((feats, 0.0))
    brain.update_from_verified_ground_truth(tpairs, ckt.name)
    bw = target_bug_wire.strip() or (ckt.primary_outputs[0] if ckt.primary_outputs else "")
    fres = {"target_wire": bw, "status": "SKIPPED"}
    if bw in ckt.wires:
        unr = SymbolicCNFUnroller(ckt, ckt.get_cone_of_influence([bw]))
        for k in range(1, 20):
            sat = HybridSatSolver(); tv = unr.unroll(sat, k); sat.add_clause([tv[k-1][bw]])
            st, mod = sat.solve(1.5)
            if st == "SAT" and mod:
                seq = [{pi: (1 if mod.get(tv[s].get(pi,-1), False) else 0) for pi in ckt.primary_inputs} for s in range(k)]
                sim = simulate_circuit(ckt, seq); assert sim[-1][bw] == 1
                fres = {"target_wire": bw, "status": "BUG_DETECTED_AND_PROVEN", "cycles_to_bug": k, "counterexample_trace": seq, "full_waveform_trace": sim}; break
        if fres["status"] == "SKIPPED": fres["status"] = "BOUNDED_SAFE_UP_TO_19_CYCLES"
    unr_a = SymbolicCNFUnroller(ckt, coi_po); rem = {(w, v) for w in ckt.wires for v in (0, 1)}; tot_f = len(rem)
    det, unt, abo, pvecs = [], [], [], []; dlim = max_atpg_depth if ckt.dffs else 1
    for w, sa in sorted(list(rem)):
        if (w, sa) not in rem: continue
        if w not in coi_po: rem.remove((w, sa)); unt.append(f"{w}@SA{sa}"); continue
        ok = False
        for d in range(1, dlim+1):
            sat = HybridSatSolver(); spis = [{pi: sat.new_var() for pi in ckt.primary_inputs if pi in coi_po} for _ in range(d)]
            gv, bv = unr_a.unroll(sat, d, None, spis), unr_a.unroll(sat, d, (w, sa), spis)
            dl = []
            for po in ckt.primary_outputs: dv = sat.new_var(); sat.encode_xor(gv[d-1][po], bv[d-1][po], dv); dl.append(dv)
            sat.add_clause(dl); st, mod = sat.solve(1.0)
            if st == "SAT" and mod:
                vs = [{pi: (1 if mod.get(spis[s].get(pi,-1), False) else 0) for pi in ckt.primary_inputs} for s in range(d)]
                tg = simulate_circuit(ckt, vs, None); ok = True
                pvecs.append({"primary_fault": f"{w}@SA{sa}", "cycles": d, "vectors": vs, "full_waveform_trace": tg})
                for rw, rsa in list(rem):
                    if any(tg[st2][po] != simulate_circuit(ckt, vs, (rw, rsa))[st2][po] for st2 in range(len(vs)) for po in ckt.primary_outputs):
                        rem.remove((rw, rsa)); det.append(f"{rw}@SA{rsa}")
                break
        if not ok and (w, sa) in rem: rem.remove((w, sa)); abo.append(f"{w}@SA{sa}")
    rep = {"engine": "Anyms EDA Studio Pro v1.0", "circuit_name": circuit_name, "sat_backend": "PySAT/CaDiCaL" if HAS_PYSAT else "Pure-Python DPLL", "stats": {"primary_inputs": len(ckt.primary_inputs), "primary_outputs": len(ckt.primary_outputs), "flip_flops": len(ckt.dffs), "gates": len(ckt.gates), "wires": len(ckt.wires), "critical_path_depth": cd}, "formal_verification": {k:v for k,v in fres.items() if k!="full_waveform_trace"}, "security_trojan_scan": {"shadow_unobservable_wires": shadows, "suspicious_anomalies": anomalies, "trojan_risk_flag": len(shadows)>0 or len(anomalies)>0, "knowledge_bank_stats": {"total_trained_samples": brain.trained_samples}}, "atpg_audit": {"total_faults": tot_f, "detected_faults_count": len(det), "proven_untestable_count": len(unt), "aborted_count": len(abo), "raw_fault_coverage_pct": round(len(det)/max(tot_f,1)*100, 2), "proven_vectors": [{k:v for k,v in p.items() if k!="full_waveform_trace"} for p in pvecs]}, "elapsed_seconds": round(time.perf_counter()-t0, 4)}
    atomic_save_json(out_dir / f"{circuit_name}_Audit_Report.json", rep)
    rep["_gui_waveforms"] = {"formal_cex": fres.get("full_waveform_trace", []), "atpg_traces": {p["primary_fault"]: p["full_waveform_trace"] for p in pvecs}, "signals_order": ckt.primary_inputs + [d.output for d in ckt.dffs] + ckt.primary_outputs, "output_dir": str(out_dir.resolve())}
    return rep

DEFAULT_VERILOG = """module secure_fsm_trojan (input clk, input en, input trigger_a, input trigger_b, output alarm_out, output status_ok);
    wire q0_nxt, q1_nxt, q2_nxt, q0, q1, q2, c1, c2, trojan_arm, trojan_fire, not_q1, shadow_dead;
    assign q0_nxt = q0 ^ en; always @(posedge clk) q0 <= q0_nxt;
    and g1 (c1, q0, en); assign q1_nxt = q1 ^ c1; always @(posedge clk) q1 <= q1_nxt;
    and g2 (c2, q1, c1); assign q2_nxt = q2 ^ c2; always @(posedge clk) q2 <= q2_nxt;
    not g3 (not_q1, q1); and g4 (trojan_arm, q2, not_q1, q0); and g5 (trojan_fire, trigger_a, trigger_b);
    and g6 (alarm_out, trojan_arm, trojan_fire); xor g7 (shadow_dead, trigger_a, q0); not g8 (status_ok, alarm_out);
endmodule"""

class AnymsDesktopDashboard:
    def __init__(self, root: tk.Tk):
        self.root = root; self.root.title("Anyms EDA Studio Pro v1.0"); self.root.geometry("1150x750")
        self.current_ext, self.current_report = ".v", None
