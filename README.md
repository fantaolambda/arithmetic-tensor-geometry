# 算术张量几何（ATG）：计算机理论与芯片物理设计研究 | Arithmetic Tensor Geometry (ATG) for Computer Science & VLSI Physical Design

<p align="center">
  <a href="#中文说明"><b>中文说明</b></a> &nbsp;|&nbsp; <a href="#english"><b>English</b></a> &nbsp;|&nbsp; <a href="ATG-Place/README_ZH.md">ATG-Place 中文文档</a> &nbsp;|&nbsp; <a href="ATG-CS/README_ZH.md">ATG-CS 中文文档</a>
</p>

**作者 / Author:** 王涛 / Tao Wang（独立研究者，中国杭州 / Independent Researcher, Hangzhou, China — `fanf0892@gmail.com` · ORCID: [`0009-0004-9644-5393`](https://orcid.org/0009-0004-9644-5393)）

---

<a id="中文说明"></a>
## 中文说明

本仓库收录受 OpenAI *Arithmetic Tensor Geometry*（2026 年 12 月）启发完成的两篇独立研究论文（第四版终审封版）的完整可复现产物，包括 **Lean 4.37.1** 机器校验形式化证明（**43 条根声明公理审计通过，0 `sorry`，0 自定义公理**）、**Z3** SMT 交叉审计（**21/21 全部通过**）、确定性 CUDA GPU 混合尺寸布局与全网布线评估引擎，以及全部中英文编译论文 PDF。

### 包含论文与核心成果

#### 1. `ATG-Place` — 面向混合尺寸布局的布线对齐方向跨度目标、形式化几何保证与全网 GPU 布线评估
- **论文 PDF：** [`papers/ATG-Place_ZH.pdf`](papers/ATG-Place_ZH.pdf)（中文完整版） · [`papers/ATG-Place_IEEE_TCAD.pdf`](papers/ATG-Place_IEEE_TCAD.pdf)（英文版，已于 2026 年 12 月 25 日投稿 **IEEE TCAD**） · [`papers/ATG-Place_DAC_6plus1.pdf`](papers/ATG-Place_DAC_6plus1.pdf)（DAC 6+1 会议版）
- **代码、形式化证明与详细文档：** [`ATG-Place/`](ATG-Place/) · [`ATG-Place/README_ZH.md`](ATG-Place/README_ZH.md)
- **核心亮点：**
  - **理论与形式化验证：** 建立统一的偶数 $K$ Crofton 方向跨度目标族，证明 $K=4$ 下的两引脚八向精确等价性、$\sec(\pi/8)=1.0824$ 多引脚凸包上界、三维投影均值分离区间 $[\sqrt{2}/3, 2/3]$ 以及双边平滑误差界——全部由 **14 条 Lean 4.37.1 声明**（仅依赖内置 `Init`）与 **7/7 Z3 审计**机器验证。
  - **确定性混合尺寸 GPU 布局：** 覆盖全部 10 个官方 ICCAD04 IBM 混合尺寸基准电路（560,380 个可移动单元、3,594 个宏块、580,878 条线网、2,274,932 个引脚）$\times$ 3 个配对种子 `{42, 137, 2026}` $\times$ 4 种目标 = **120 份严格合法布局**，全部通过内部五不变式检查与独立水平扫描线零重叠核验（容差 `1e-5`）。
  - **零抽样全网逐边 CUDA 布线（1,560 次运行）：** 在四套容量协议与全部三个种子上，与布线方向对齐的 **$K=4$（ATG-4）** 全面优于传统 WA-HPWL 与更细粒度的 $K=8$（ATG-8）：相对 WA-HPWL 实现 **$-2.84\%$ 欧氏 MST（EMST）**、**$-2.75\%$ 八向 MST（OctMST）**、**$-12.84\%$ 协议 A 八向总溢出（TOF）**、**$-31.21\%$ 等预算协议 B 八向 TOF（10/10 电路全胜）** 与 **$-37.33\%$ 跨架构协议 C 八向 TOF（10/10 电路全胜）**，确定性 GPU 全局布局时间开销仅为 **$+2.75\%$**。
  - *大文件说明：* 为符合 GitHub 单文件体积限制，公开标准的 ICCAD04 Bookshelf 原始基准电路（`ibm01`–`ibm18`）与约 170 MB 的 `.npz` 布局坐标快照未纳入 Git 追踪；所有汇总数据表（`full.csv`、`gpu_edges.csv`、`bootstrap.json`、`legality.json`、`manifest.json`）及完整复现脚本均已包含在仓库中。

#### 2. `ATG-CS` — 量化与模张量计算中的算术张量几何：紧下界、多体阻碍与 Lean 4 核心形式化验证
- **论文 PDF：** [`papers/ATG-CS_ZH.pdf`](papers/ATG-CS_ZH.pdf)（中文完整版） · [`papers/ATG-CS_IEEE_TIT.pdf`](papers/ATG-CS_IEEE_TIT.pdf)（英文单栏版，已于 2026 年 12 月 25 日投稿 **IEEE TIT**）
- **代码、形式化证明与详细文档：** [`ATG-CS/`](ATG-CS/) · [`ATG-CS/README_ZH.md`](ATG-CS/README_ZH.md)
- **核心亮点：**
  - **一般模数秩下界与精确回绕构造：** 将子式整除秩下界推广至任意实矩阵、整数分母 $D$ 以及一般合数/二进制模数 $M \ge 2$（无需互素条件）；给出显式整数回绕构造，精确达到整数下界 $\lceil r / \lceil r/R \rceil \rceil$（覆盖 **63/63** 精确整数实例，包含 `(6,4,256)` 预算秩与实际秩分离见证）。
  - **多体阻碍与三切片精确下界：** 通过可交换正交投影证明未校正三切片分解的精确 Frobenius 误差下界 $\sqrt{\max(d-3,0)/d}$，并严格分离固定 $m$ 与指数级 $m=3^n$ 两个区间。
  - **形式化验证与全量计算审计：** **29 条 Lean 4.37.1 声明**（仅依赖内置 `Init`，0 `sorry`，0 自定义公理）、**14/14 Z3 审计**、**171/171** 收敛布局优化阶段（57/57 零违例、修复位移 `0.000`），以及有限阿贝尔子群指示码上 **406/406** 有向非平凡切割穷举零失配。

### 快速复现与验证

```bash
# 1. 验证全部 43 条 Lean 4.37.1 形式化证明（0 sorry，0 自定义公理）
(cd ATG-CS/lean && lake build ATGCS)
(cd ATG-Place/lean && lake build ATGPlace)

# 2. 运行全部 21 项 Z3 SMT 审计与 ATG-CS 计算实验（约 60 秒）
(cd ATG-CS && python experiments/run_all.py)
(cd ATG-Place && python src/z3_dac_audit.py)

# 3. 基于仓库内置 full.csv / gpu_edges.csv 重算 ATG-Place 配对电路自助法统计并重绘全部 5 张论文矢量图
(cd ATG-Place && python src/stats.py && python src/make_dac_figures.py)
```

### AI 辅助工具声明
本研究在证明起草、代码工程实现与稿件润色过程中使用了 AI 辅助编程与写作工具。文中所有宣称经机器验证的形式化定理均由 Lean 4.37.1 内核与 Z3 独立核验通过，所有计算实验均可由随附脚本完全复现，作者对两篇论文的科学有效性与学术完整性负全部责任。

---

<a id="english"></a>
## English

This repository contains the complete, reproducible research artifacts, **Lean 4.37.1** machine-checked proofs (**43 audited declarations, 0 `sorry`, 0 custom axioms**), **Z3** SMT cross-audits (**21/21 passed**), deterministic CUDA GPU mixed-size placement & full-net routing engine, and compiled manuscripts for two companion papers inspired by OpenAI's *Arithmetic Tensor Geometry* (Dec. 2026):

### Papers Included

#### 1. `ATG-Place` — Routing-Aligned Directional Span Objectives, Formal Geometric Guarantees, and Full-Net GPU Routing Evaluation for Mixed-Size Placement
- **Manuscripts:** [`papers/ATG-Place_IEEE_TCAD.pdf`](papers/ATG-Place_IEEE_TCAD.pdf) (submitted to IEEE TCAD, Dec. 25, 2026) · [`papers/ATG-Place_DAC_6plus1.pdf`](papers/ATG-Place_DAC_6plus1.pdf) (6+1 conference edition) · [`papers/ATG-Place_ZH.pdf`](papers/ATG-Place_ZH.pdf) (Chinese edition)
- **Code & Formal Proofs:** [`ATG-Place/`](ATG-Place/) · [`ATG-Place/README_ZH.md`](ATG-Place/README_ZH.md)
- **Key Highlights:**
  - **Theory & Formal Verification:** Unified even-$K$ Crofton directional span family with exact two-pin octilinear equivalence ($K=4$), $\sec(\pi/8) = 1.0824$ multi-pin hull envelope, 3D projection-average separation $[\sqrt{2}/3, 2/3]$, and two-sided smoothing bounds — backed by **14 Lean 4.37.1 declarations** (`Init` only) and **7/7 Z3 checks**.
  - **Deterministic Mixed-Size GPU Placement:** All 10 official ICCAD04 IBM circuits (560,380 movable objects, 3,594 macros, 580,878 nets, 2,274,932 pins) $\times$ 3 paired seeds `{42, 137, 2026}` $\times$ 4 objectives = **120 strictly legal layouts** verified by both internal 5-invariant checking and an independent horizontal strip-sweep verifier (`tol = 1e-5`).
  - **Zero-Sampling Full-Net CUDA Routing (1,560 runs):** Across four capacity protocols and all three seeds, routing-aligned **$K=4$ (ATG-4)** outperforms both WA-HPWL and finer $K=8$ (ATG-8): **$-2.84\%$ EMST**, **$-2.75\%$ OctMST**, **$-12.84\%$ Protocol A Octilinear TOF**, **$-31.21\%$ budget-matched Protocol B TOF (10/10 unanimous circuit wins)**, and **$-37.33\%$ Protocol C TOF (10/10 unanimous wins)**, at only **$+2.75\%$** GPU global placement overhead.
  - *Note on large binary files:* Raw ICCAD04 Bookshelf benchmarks (`ibm01`–`ibm18`, standard public ICCAD04 suite) and 170 MB `.npz` placement coordinate snapshots are excluded from Git tracking to stay within GitHub size limits; all summary CSVs (`full.csv`, `gpu_edges.csv`, `bootstrap.json`, `legality.json`, `manifest.json`) and complete reproduction scripts are included.

#### 2. `ATG-CS` — Arithmetic Tensor Geometry for Quantized & Modular Tensor Computation: Sharp Lower Bounds, Multipartite Obstructions, and Lean 4 Core Verification
- **Manuscripts:** [`papers/ATG-CS_IEEE_TIT.pdf`](papers/ATG-CS_IEEE_TIT.pdf) (submitted to IEEE TIT, Dec. 25, 2026) · [`papers/ATG-CS_ZH.pdf`](papers/ATG-CS_ZH.pdf) (Chinese edition)
- **Code & Formal Proofs:** [`ATG-CS/`](ATG-CS/) · [`ATG-CS/README_ZH.md`](ATG-CS/README_ZH.md)
- **Key Highlights:**
  - **General-Modulus Rank Bounds & Exact Wrap-Around Construction:** Extends minor-divisibility rank bounds to arbitrary real matrices, integer denominators $D$, and composite/binary moduli $M \ge 2$ without coprimality; explicit wrap-around construction attains the exact integer lower bound $\lceil r / \lceil r/R \rceil \rceil$ (verified across **63/63 exact integer gadgets**, including the $(6,4,256)$ budget-vs-realized-rank witness).
  - **Multipartite Obstructions & Exact 3-Slice Floor:** Proves the exact un-corrected 3-slice Frobenius error $\sqrt{\max(d-3,0)/d}$ via commuting orthogonal projections and separates fixed-$m$ vs. exponential $m=3^n$ regimes.
  - **Formal Verification & Audits:** **29 Lean 4.37.1 declarations** (`Init` only, 0 `sorry`, 0 custom axioms), **14/14 Z3 checks**, **171/171** converged placement stages (`57/57` feasible, `0.0` repair displacement), and **406/406** exhaustively verified labelled cuts on finite abelian subgroup indicator codes.

### Quick Verification & Reproduction

```bash
# 1. Verify all 43 Lean 4.37.1 proofs (0 sorry, 0 custom axioms)
(cd ATG-CS/lean && lake build ATGCS)
(cd ATG-Place/lean && lake build ATGPlace)

# 2. Run all 21 Z3 SMT audits + ATG-CS computational experiments (~60s)
(cd ATG-CS && python experiments/run_all.py)
(cd ATG-Place && python src/z3_dac_audit.py)

# 3. Recompute ATG-Place paired-circuit bootstrap statistics & figures from included full.csv / gpu_edges.csv
(cd ATG-Place && python src/stats.py && python src/make_dac_figures.py)
```

### AI-Assistance Disclosure
AI-assisted coding and writing tools were used during proof drafting, software engineering, and manuscript editing. Every formal theorem claimed as machine-checked is verified by the Lean 4.37.1 kernel and Z3, all computational experiments are reproducibly generated from the accompanying scripts, and the author takes full responsibility for the scientific validity and integrity of these works.
