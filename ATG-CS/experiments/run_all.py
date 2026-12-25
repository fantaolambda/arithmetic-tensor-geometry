"""
Master Reproducibility Runner for ATG-CS Paper:
Executes Z3 SMT audit and Experiments 1-4 in sequence and summarizes all outputs.
"""

import subprocess
import sys
import time

SCRIPTS = [
    "experiments/z3_smt_audit.py",
    "experiments/exp1_spectral_modular_rank.py",
    "experiments/exp2_multipartite_cw_vs_ghz.py",
    "experiments/exp3_vlsi_hpwl_equivalence.py",
    "experiments/exp4_abelian_codes_and_rns.py",
]


def main():
    t_total = time.perf_counter()
    for script in SCRIPTS:
        print(f"\n================ Running {script} ================")
        t0 = time.perf_counter()
        res = subprocess.run([sys.executable, script], check=True)
        print(f"Finished {script} in {time.perf_counter() - t0:.2f}s (exit={res.returncode})")
    print(f"\nALL EXPERIMENTS & Z3 SMT AUDITS PASSED in {time.perf_counter() - t_total:.2f}s!")


if __name__ == "__main__":
    main()
