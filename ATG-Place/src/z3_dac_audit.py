"""
Symbolic Z3 SMT Cross-Audit of DAC/ICCAD ATG-Place Theorems over Exact Real Arithmetic.

Independently cross-checks the core algebraic inequalities proved in Lean 4.37.1
(ATGPlace/*.lean) using Z3's nonlinear real arithmetic (NRA / CAD) decision procedure:
  1. Theorem 1 (2D ATG-HPWL 2-pin envelope): (1/sqrt(2)) (|dx|+|dy|) <= sqrt(dx^2+dy^2) <= |dx|+|dy|
  2. Theorem 2a (3D 2-pin TSV envelope):     (1/sqrt(3)) (|dx|+|dy|+|dz|) <= sqrt(dx^2+dy^2+dz^2) <= |dx|+|dy|+|dz|
  3. Theorem 3a (K=4 Crofton-ATG == Physical Octilinear RDL identity):
       (sqrt(2)-1)*(|dx|+|dy| + (|dx+dy|+|dx-dy|)/sqrt(2)) == max(|dx|,|dy|) + (sqrt(2)-1)*min(|dx|,|dy|)
  4. Theorem 3b (Octilinear-Euclidean tight sec(pi/8) envelope):
       sqrt(dx^2+dy^2) <= Delta_oct <= sqrt(4 - 2*sqrt(2)) * sqrt(dx^2+dy^2)
  5. Theorem 3c (Tightness witness at 22.5 deg: dx=1, dy=sqrt(2)-1 achieves exact sec(pi/8))
  6. Theorem 4a (Octilinear sensitivity constant): 4*(sqrt(2)-1) <= 2
  7. Theorem 4b (5.03x Anisotropy Reduction): (sqrt(2)-1) / (sqrt(4-2*sqrt(2))-1) > 5.0
"""

import json
import os
import time
from z3 import And, If, Real, Solver, unsat


def zabs(x):
    return If(x >= 0, x, -x)


def zmax(a, b):
    return If(a >= b, a, b)


def zmin(a, b):
    return If(a <= b, a, b)


def check_unsat(name: str, solver: Solver) -> dict:
    t0 = time.perf_counter()
    res = solver.check()
    dt = round(time.perf_counter() - t0, 4)
    passed = res == unsat
    print(f"  [{'PASS' if passed else 'FAIL'}] {name:58s} | Z3={str(res):5s} ({dt:.4f}s)")
    return {"name": name, "z3_result": str(res), "passed": passed, "time_sec": dt}


def main():
    print("=== Z3 Symbolic Real-Arithmetic Cross-Audit for ATG-Place Theorems ===")
    checks = []

    # 1. Theorem 1: 2D L1/L2 exact envelope
    s = Solver()
    dx, dy = Real("dx"), Real("dy")
    l1 = zabs(dx) + zabs(dy)
    l2sq = dx * dx + dy * dy
    s.add(Not_clause := ~(And(l1 * l1 <= 2 * l2sq, l2sq <= l1 * l1)))
    checks.append(check_unsat("Thm 1: 2D (1/sqrt(2)) HPWL <= ||.||_2 <= HPWL", s))

    # 2. Theorem 2a: 3D 2-pin TSV envelope
    s = Solver()
    dx, dy, dz = Real("dx"), Real("dy"), Real("dz")
    l1_3 = zabs(dx) + zabs(dy) + zabs(dz)
    l2sq_3 = dx * dx + dy * dy + dz * dz
    s.add(~(And(l1_3 * l1_3 <= 3 * l2sq_3, l2sq_3 <= l1_3 * l1_3)))
    checks.append(check_unsat("Thm 2a: 3D (1/sqrt(3)) HPWL_3D <= ||.||_2 <= HPWL_3D", s))

    # 3. Theorem 3a: Exact algebraic identity K=4 Crofton-ATG == Physical Octilinear RDL
    s = Solver()
    dx, dy, r2 = Real("dx"), Real("dy"), Real("r2")
    s.add(r2 > 0, r2 * r2 == 2)
    c4 = r2 - 1
    crofton4 = c4 * (zabs(dx) + zabs(dy) + (zabs(dx + dy) + zabs(dx - dy)) / r2)
    phys_oct = zmax(zabs(dx), zabs(dy)) + c4 * zmin(zabs(dx), zabs(dy))
    s.add(crofton4 != phys_oct)
    checks.append(check_unsat("Thm 3a: K=4 Crofton-ATG == Physical Octilinear RDL (exact)", s))

    # 4. Theorem 3b: Octilinear vs Euclidean exact tight envelope [1, sqrt(4 - 2*sqrt(2))]
    s = Solver()
    dx, dy, r2 = Real("dx"), Real("dy"), Real("r2")
    s.add(r2 > 0, r2 * r2 == 2)
    c4 = r2 - 1
    oct_v = zmax(zabs(dx), zabs(dy)) + c4 * zmin(zabs(dx), zabs(dy))
    l2sq = dx * dx + dy * dy
    s.add(~(And(l2sq <= oct_v * oct_v, oct_v * oct_v <= (4 - 2 * r2) * l2sq)))
    checks.append(check_unsat("Thm 3b: ||.||_2 <= Delta_oct^(4) <= sec(pi/8) ||.||_2", s))

    # 5. Theorem 3c: Exact tightness witness at 22.5 deg (dx=1, dy=sqrt(2)-1)
    s = Solver()
    r2 = Real("r2")
    s.add(r2 > 0, r2 * r2 == 2)
    c4 = r2 - 1
    dx_w, dy_w = 1, c4
    oct_w = dx_w + c4 * dy_w
    l2sq_w = dx_w * dx_w + dy_w * dy_w
    s.add(oct_w * oct_w != (4 - 2 * r2) * l2sq_w)
    checks.append(check_unsat("Thm 3c: Tightness witness at 22.5 deg attains exact sec(pi/8)", s))

    # 6. Theorem 4a: Octilinear quantized sensitivity constant 4*(sqrt(2)-1) <= 2
    s = Solver()
    r2 = Real("r2")
    s.add(r2 > 0, r2 * r2 == 2)
    s.add(4 * (r2 - 1) > 2)
    checks.append(check_unsat("Thm 4a: Octilinear sensitivity bound 4*(sqrt(2)-1) <= 2", s))

    # 7. Theorem 4b: Anisotropy reduction ratio > 5.0x (41.42% / 8.24% = 5.027x)
    s = Solver()
    r2, sec8 = Real("r2"), Real("sec8")
    s.add(r2 > 0, r2 * r2 == 2, sec8 > 0, sec8 * sec8 == 4 - 2 * r2)
    # Verify (r2 - 1) > 5 * (sec8 - 1)
    s.add((r2 - 1) <= 5 * (sec8 - 1))
    checks.append(check_unsat("Thm 4b: Anisotropy reduction (sqrt(2)-1)/(sec(pi/8)-1) > 5.0x", s))

    all_passed = all(c["passed"] for c in checks)
    print(f"\nSummary: {sum(c['passed'] for c in checks)}/{len(checks)} Z3 symbolic proofs PASSED.")

    out_dir = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "results", "verification"))
    os.makedirs(out_dir, exist_ok=True)
    out_path = os.path.join(out_dir, "z3_results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump({"all_passed": all_passed, "total": len(checks), "checks": checks}, f, indent=2)
    print(f"Saved Z3 audit to {out_path}")


if __name__ == "__main__":
    main()
