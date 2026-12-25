# ATG-CS：量化与模张量计算中的算术张量几何（第四版复现包）

## 交付内容

- **英文正式稿**：`paper/main.pdf`（源码 `paper/main.tex`，12 页，LaTeX 零错误、零 Overfull、零 Underfull）
- **中文完整对齐稿**：`paper/PAPER_ZH.pdf`（源码 `paper/PAPER_ZH.md`，与英文稿逐节定理、证明、表格、数值与 6 条文献完全一致）
- **Lean 4.37.1 形式化验证库**：`lean/ATGCS/`（7 个模块，仅依赖内置 `Init`，零 `sorry`、零自定义公理，29 条根声明审计通过；日志见 `results/lean.log`）
- **Z3 SMT 辅助验证**：`experiments/z3_smt_audit.py`（14/14 通过；结果见 `results/z3_smt_audit.json`）
- **四组可复现实验与高清图**：
  - `experiments/exp1_spectral_modular_rank.py` → `results/exp1_results.json`, `figures/fig1_rank_collapse_and_pareto.{pdf,png}`（63/63 整数回绕构造，含 `(6,4,256)` 预算与实际秩反例）
  - `experiments/exp2_multipartite_cw_vs_ghz.py` → `results/exp2_results.json`, `figures/fig2_multipartite_separation.{pdf,png}`（Proposition 1 三切片全局最优界与固定 $m$ / $m=3^n$ 区分）
  - `experiments/exp3_vlsi_hpwl_equivalence.py` → `results/exp3_results.json`, `results/coordinates.json`, `figures/fig3_vlsi_hpwl_and_placement.{pdf,png}`（`maxiter=2000`，171/171 阶段满足相对下降退出判据，57/57 零违例且修复位移 `0.000`）
  - `experiments/exp4_abelian_codes_and_rns.py` → `results/exp4_results.json`, `figures/fig4_abelian_codes_and_rns.{pdf,png}`（406/406 有向非平凡切割零失配与指示矩阵模秩界）
- **产物清单与校验哈希**：`results/manifest.json`

## 一键复现命令

```bash
# 1. 重跑 Z3 审计与全部四组实验（约 60 秒）
python experiments/run_all.py

# 2. 重编译并审计 Lean 4 证明（29 条根声明，子 shell 不改变当前目录）
(cd lean && lake build ATGCS)

# 3. 重编英文 PDF（需 pdflatex）
(cd paper && pdflatex main.tex && pdflatex main.tex)
```
