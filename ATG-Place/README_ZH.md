# ATG-Place：面向混合尺寸布局的方向跨度目标与全网布线评估（第四版）

本目录为芯片设计顶会（DAC / ICCAD）独立研究论文 **ATG-Place** 第四版（Revision 4）完整代码、形式化证明、实验数据与中英文终审稿。本版本与 `revision3/` 完全隔离，且经由 Gemini 与 OpenAI Codex (`gpt-6.3-astra`) 联合方案设计并执行全量确定性重跑。

## 一、核心交付稿件（`paper/`）

| 文件 | 版本说明 | 页数与排版检查 |
|:---|:---|:---|
| `paper/dac_submission.pdf`（源码 `dac_submission.tex`） | **DAC 6+1 投稿版（英文）** | 6 页（5 页正文含全部 5 张图与 4 张表 + 1 页纯参考文献，严格满足 DAC 6+1 要求，0 错误 / 0 Overfull） |
| `paper/dac_main.pdf`（源码 `dac_main.tex`） | **完整研究版（英文）** | 8 页（完整定理证明、逐电路溢出表与四阶段机理诊断，0 错误 / 0 Overfull） |
| `paper/DAC_PAPER_ZH.pdf`（源码 `DAC_PAPER_ZH.md`） | **完整研究版（中文）** | 7 页（含全部核心定理、逐电路溢出表与四阶段机理诊断，0 错误 / 0 越界字符） |

## 二、目录结构

- `lean/`：Lean 4.37.1 形式化验证工程（`ATGPlace` 模块，14 条公理审计声明，仅依赖 `Init`，0 `sorry`，0 自定义公理；构建日志见 `results/verification/lean.log`）。
- `src/`：
  - `bookshelf.py`：ICCAD04 Bookshelf 解析器（验证全部固定焊盘未移动）。
  - `wirelength.py` / `electrostatic.py` / `placer.py`：逐位确定性 CUDA 混合尺寸静电解析布局器（`torch.use_deterministic_algorithms(True)` + `CUBLAS_WORKSPACE_CONFIG=:4096:8` + 统一最佳检查点恢复）。
  - `legalizer.py`：第四版无偏合法化（FP64 最多 600 步宏块协调投影 + 字典序破平局 + 仅迁移严格落入冻结宏块内的虚拟填充单元 + 障碍分段 Abacus）。
  - `verify_engine.py`：核心梯度/静电/布局引擎单元测试与 `ibm01` 冒烟检查脚本。
  - `gpu_edges.py`：120 份布局独立水平扫描线零重叠核验（容差 `1e-5`）+ 零抽样全网逐边 CUDA 协商路由引擎（覆盖全部 580,878 条线网、2,274,932 个引脚，含 174,723 条 $\deg \ge 4$ 精确 Prim MST，四套容量协议共 1,560 次布线）。
  - `stats.py`：两级配对电路统计与 10,000 次电路级自助法 95% 置信区间（含相对 WA-HPWL 与 ATG-4 对 ATG-8 直接配对比较，输出 `results/tables/full.csv`、`bootstrap.json`、`full_stats.json`）。
  - `run_ibm_benchmarks.py`：10 电路 × 3 配对种子 × 4 目标（120 份布局）与 K 消融、边界扰动主控脚本。
  - `run_3d_chiplet_bench.py`：20,000 条三维线网定理 2 审计与 27 份三维堆叠芯粒实验。
  - `z3_dac_audit.py`：7/7 Z3 SMT 交叉审计。
  - `make_dac_figures.py`：5 张论文矢量图（PDF + PNG）生成脚本。
- `benchmarks/`：10 个官方 ICCAD04 IBM 混合尺寸基准电路（`ibm01`–`ibm18`）。
- `figures/`：`fig1`–`fig5` 高清矢量 PDF 与 PNG 图表。
- `results/`：全部 120 份布局的四阶段快照（`placement/`）、全网路由明细（`routing/`）、汇总表与置信区间（`tables/`）、Lean/Z3/双重合规日志（`verification/`）、全量运行日志与 `ibm10` 诊断回放（`logs/`）、以及含 SHA-256 校验和的 `manifest.json`。

## 三、核心实证结果（10 电路 × 3 配对种子 = 120 份合法布局，1,560 次全网布线）

在全部四套容量协议、全部容量倍率（90% / 100% / 110%）与全部三个配对种子（42 / 137 / 2026）上，**四方向目标（ATG-4，$K=4$）的几何均值均优于 WA-HPWL 与八方向目标（ATG-8，$K=8$）**；相对 WA-HPWL 的主要八向布线与线长收益通过了配对电路自助法 95% 置信区间检验，ATG-4 相对 ATG-8 的直接配对比较在点估计上全面占优（其中 `OctMST`、`Oct-A`、`Oct-B07`、`Manh-A` 的 95% CI 排除零，`EMST`/`Oct-B`/`Oct-C` 跨零）：

| 指标 / 路由协议（相对 WA-HPWL） | ATG-4（$K=4$） | 95% 电路自助法 CI | 胜场 | ATG-8（$K=8$） |
|:---|---:|:---:|:---:|---:|
| 合法化 HPWL | $+0.38\%$ | $[-1.18\%, +2.06\%]$ | 6/10 | $+1.15\%$ |
| 直角 Steiner 估计 | $-0.43\%$ | $[-1.88\%, +1.13\%]$ | 6/10 | $+0.24\%$ |
| 八向 MST（$45^\circ$） | **$-2.75\%$** | $[-4.27\%, -1.08\%]$ | **9/10** | $-2.04\%$ |
| 欧氏 MST（2.5D） | **$-2.84\%$** | $[-4.35\%, -1.18\%]$ | **9/10** | $-2.34\%$ |
| 八向总经过边次 | **$-4.49\%$** | $[-6.05\%, -2.72\%]$ | **9/10** | $-3.82\%$ |
| 曼哈顿 TOF（协议 A, 100%） | $-3.17\%$ | $[-8.90\%, +3.21\%]$ | 6/10 | $+2.27\%$ |
| 八向 TOF（协议 A, 100%） | **$-12.84\%$** | $[-18.49\%, -6.46\%]$ | **8/10** | $-9.72\%$ |
| 八向 TOF（协议 B 等预算平衡, 100%） | **$-31.21\%$** | $[-35.61\%, -25.69\%]$ | **10/10** | $-29.78\%$ |
| 八向 TOF（协议 B07, 100%） | **$-31.00\%$** | $[-36.22\%, -24.57\%]$ | **10/10** | $-28.93\%$ |
| 八向 TOF（协议 C 跨架构等预算, 100%） | **$-37.33\%$** | $[-42.57\%, -30.81\%]$ | **10/10** | $-35.60\%$ |
| 确定性 GPU 全局布局时间开销 | **$+2.75\%$** | $[+0.68\%, +4.66\%]$ | — | $+2.96\%$ |

- **形式化与合规性**：Lean 4.37.1（14 条声明、0 `sorry`）、Z3（7/7 通过）、120/120 份布局通过双重合规核验（内部五不变式 + 独立扫描线 `tol=1e-5`）、`ibm10` 三次种子 42 重复漂移 `0.000`。
- **三维拓展**：20,000 条三维线网零违背定理 2（$W_3/H_3 \in [0.47141, 0.66537]$）；27 份三维堆叠芯粒布局同层重叠 `0.0000 mm`，`3D-OctRDL` 在 64 芯粒与 96 芯粒四层堆叠上使垂直 TSV 跨度降低 $9.34\%$ 与 $9.28\%$、热点代理降低 $9.02\%$ 与 $3.55\%$。

## 四、一键复现命令

```powershell
# 在解压后的项目根目录（如 ATG-Place/ 或 dac_paper/）依次执行：

# 1. Lean 4 形式化证明核验（自动恢复当前工作目录）
Push-Location lean
try {
    lake build ATGPlace
    if ($LASTEXITCODE -ne 0) { throw "Lean build failed" }
} finally {
    Pop-Location
}

# 2. Z3 SMT 审计（需 z3-solver；直接写入 results/verification/z3_results.json）
python src/z3_dac_audit.py

# 3. 引擎单元测试与 ibm01 冒烟检查（需 CUDA PyTorch）
$env:CUBLAS_WORKSPACE_CONFIG=":4096:8"
python src/verify_engine.py

# 4. 120 份确定性 GPU 混合尺寸布局 + 同种子重复性与同 GP 回放（需 CUDA PyTorch）
python src/run_ibm_benchmarks.py --seeds 42 137 2026

# 5. 120 份独立水平扫描线零重叠核验 + 全网逐边 CUDA 路由（1,560 次）+ 配对电路自助法统计
python src/gpu_edges.py
python src/stats.py

# 6. 三维投影审计与三维堆叠芯粒实验 + 生成全部 5 张矢量图
python src/run_3d_chiplet_bench.py
python src/make_dac_figures.py
```
