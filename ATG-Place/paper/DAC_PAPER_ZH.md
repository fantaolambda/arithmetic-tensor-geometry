---
title: "ATG-Place：面向混合尺寸布局的方向跨度目标与全网布线评估"
subtitle: "形式化几何界、确定性 GPU 布局、多协议布线与三维堆叠封装（完整中文研究版）"
author: "匿名作者 ｜ 第四版（终审定稿）"
date: "2026年12月24日"
lang: zh-CN
---

**摘要**　布线方向对齐比单纯提高角度分辨率更为关键。受算术张量几何（ATG）启发，本文建立偶数方向 $K$ 的统一 Crofton 方向跨度线长目标族，证明四方向目标（$K=4$）对任意两引脚线网精确等于无障碍八向最短距离，同时将多引脚凸包半周长误差控制在 $\sec(\pi/8)=1.0824$ 以内，并给出三维投影平均紧界与双侧平滑误差界；14 条核心代数声明通过 Lean 4.37.1 公理审计（零 `sorry`），7 项性质通过 Z3 验证。我们在逐位确定性 GPU 静电混合尺寸布局器中，对 10 个官方 ICCAD04 IBM 电路、3 个配对种子与 4 种目标（共 **120 份** 经双重检查零重叠的合法布局，涵盖全部 **580,878 条线网、2,274,932 个引脚**）运行零抽样逐边 CUDA 模式路由（四套容量协议、**1,560 次**布线评估）。在全部四套容量协议、全部倍率与全部三个种子上，四方向目标（ATG-4）均持续优于经典 WA-HPWL 与更细粒度的八方向目标（ATG-8）：欧氏 MST 降低 **2.84%**（95% 置信区间 $[-4.35\%,-1.18\%]$，9/10 胜出），八向 MST 降低 **2.75%**（$[-4.27\%,-1.08\%]$，9/10），基线标定各向异性轨道（协议 A）下八向总溢出降低 **12.84%**（$[-18.49\%,-6.46\%]$，8/10），等总预算平衡轨道（协议 B）下八向总溢出降低 **31.21%**（$[-35.61\%,-25.69\%]$，**10/10 全胜**），同时未恶化曼哈顿溢出（$-3.17\%$，$[-8.90\%,+3.21\%]$），GPU 全局布局时间仅增加 **+2.75%**。同 GP 诊断回放（`ibm10`）与分方向溢出拆解（`ibm18`）揭示了合法化稳定性与斜向轨道配比如何决定实际拥塞；三维堆叠芯粒实验进一步区分平面方向对齐与垂直 TSV 跨度效应。

**关键词**　解析布局；凸包半周长；八向布线；布线拥塞；形式化验证；三维堆叠芯粒

# 1　引言与相关工作

传统静电解析布局器——包括 ePlace [1]、ePlace-MS [2]、RePlAce [3] 与 DREAMPlace [4]——以曼哈顿半周长线长（HPWL）为线长代理。HPWL 匹配正交走线，但将线段旋转至 $45^\circ$ 会带来 $\sqrt{2}-1\approx 41.42\%$ 的方向畸变。在支持斜向互连的 X-Architecture [10] 与 2.5D/3D 重布线层（RDL）[13] 架构中，Chen、Chuang 与 Chang [11, 12] 率先提出 X-半周长模型（XHPWL）并以 Log-Sum-Exp 平滑开展解析布局；三维解析布局 [5, 13] 强调平面线长与垂直硅通孔（TSV）跨度及热分布的权衡，而形式化方法亦已进入算术 EDA 验证流程 [14]。

本文四方向目标 $\Delta^{(4)}$ 在两引脚情形与 XHPWL [11, 12] 的八向范数等价。与既有启发式不同，本文聚焦四项独立贡献：（1）借由 OpenAI 算术张量几何 [9] 统一任意偶数 $K$ 方向跨度族，给出精确 $\sec(\pi/(2K))$ 多引脚凸包界、三维投影平均界、双侧平滑界与 14 条 Lean 4 / 7 项 Z3 机器证明核心（表 1）；（2）实现逐位确定性 GPU 混合尺寸布局、统一状态恢复与四阶段合法化诊断，120/120 份 ICCAD04 布局 [8] 通过双重零重叠验证；（3）对全部 580,878 条网、227 万引脚执行零抽样逐边 CUDA 协商路由与四套容量协议对照；（4）以三种子全量统计证实核心发现——**布线方向对齐（$K=4$）比单纯提高角度分辨率（$K=8$）更重要**。所有模式共享同一自研 GPU 布局器、Abacus 合法化器 [6] 与 RUDY 拥塞评估器 [7]，不宣称替代商业详细布线或签核工具。

# 2　几何理论与形式化覆盖边界

对非空有限平面引脚集 $I\subset\mathbb{R}^2$，令 $u_\theta=(\cos\theta,\sin\theta)$、$s_\theta(I)=\max_{p\in I}(p\cdot u_\theta)-\min_{p\in I}(p\cdot u_\theta)$、$H(I)=s_0+s_{\pi/2}$，$\Delta(I)$ 为凸包半周长（单点为零，退化线段按往返计周长故半周长等于线段长）。对偶数 $K\ge 2$ 定义
$$\Delta(I)=\frac{1}{2}\int_0^\pi s_\theta(I)\,d\theta,\qquad \Delta^{(K)}(I)=c_K\sum_{m=0}^{K-1}s_{m\pi/K}(I),\qquad c_K=\tan\frac{\pi}{2K}.$$

**定理 1（平面紧界）。** $H(I)/\sqrt{2}\le\Delta(I)\le H(I)$，分别在 $45^\circ$ 线段与轴对齐矩形取等。证明对凸包各边施加 $\|e\|_1/\sqrt{2}\le\|e\|_2\le\|e\|_1$ 并利用边界单调变差恒等式 $\sum|e_x|=2s_0,\sum|e_y|=2s_{\pi/2}$ 求和除二即得。

**定理 2（三维两点距离与三投影平均的区分）。** 记 $H_3=s_x+s_y+s_z$。两点欧氏距离属于 $[H_3/\sqrt{3},H_3]$；一般多引脚网的三坐标平面投影平均 $W_3=(\Delta_{xy}+\Delta_{yz}+\Delta_{zx})/3$ 满足
$$\frac{\sqrt{2}}{3}H_3(I)\le W_3(I)\le \frac{2}{3}H_3(I).$$
正八面体顶点 $\{\pm e_x,\pm e_y,\pm e_z\}$（$H_3=6$，三投影均为半周长 $2\sqrt{2}$ 的菱形）精确达到下界 $\sqrt{2}/3\approx 0.47140$（严格低于 $1/\sqrt{3}\approx 0.57735$），轴线段或单位立方体达到上界 $2/3$。$W_3$ 既非三维欧氏距离上界，亦不同于球面平均 $2\,\mathbb{E}_{u\sim\mathbb{S}^2}[s_u]$。

**定理 3（四方向精确八向等式与多引脚界）。** 令 $c=\sqrt{2}-1,a=\max(|x|,|y|),b=\min(|x|,|y|)$。对任意两引脚位移 $(x,y)$，$\Delta^{(4)}=a+cb$，精确等于无障碍八向最短路径；对任意多引脚平面网满足
$$\Delta(I)\le\Delta^{(4)}(I)\le\sigma\,\Delta(I),\qquad \sigma=\sqrt{4-2\sqrt{2}}=\sec(\pi/8)\approx 1.0824.$$
一般偶数 $K$ 的方向响应为 $\cos(\phi-h)/\cos h$（$h=\pi/(2K)$），最坏相对超额由 $K=2$ 的 $41.42\%$ 骤降 $5.03\times$ 至 $K=4$ 的 $8.24\%$，$K=8$ 为 $1.96\%$，$K=16$ 为 $0.48\%$（图 1）。

![Crofton-ATG 方向单位球、各向异性衰减与 20,000 条三维线网投影平均审计](../figures/fig1_crofton_theory_and_anisotropy.pdf)

**定理 4（双侧平滑误差与条件硬件下界）。** （a）若各方向近似误差满足 $|\widetilde{s}_m-s_m|\le\varepsilon$，则 $|\widetilde{\Delta}^{(K)}-\Delta^{(K)}|\le Kc_K\varepsilon$ 且 $4c_4\le 2$。（b）记 $A=\Delta^{(4)}$。若 $b\ge 0,t<1$ 且满足外部 ATG 谱假设 $(1-t)(b\Delta_Y-P)\le tdL+\delta\log_2 3$、$P\le C+\delta\log_2 m$、$C\le\Delta_Z$，则 $A_Z\ge (b/\sigma)A_Y-(tdL+\delta\log_2 3)/(1-t)-\delta\log_2 m$。对于加权平均（WA）平滑 [5]，由 $\max z\le M(z)+\gamma H(p)$ 可证理想 WA 对 $n$ 引脚跨度低估至多 $2\gamma\ln n$（实现中 $-60$ 指数截断与 FP32 舍入不纳入该精确算术证明）。表 1 列出 Lean 4.37.1（14 条根声明，仅依赖 `Init`）与 Z3（7/7）的精确验证边界。

| 定理 | Lean 4 内核验证声明（14 条） | Z3 | 纸面桥梁 / 未覆盖范围 |
|:---|:---|:---|:---|
| 定理 1 (2D) | \texttt{edge\_\allowbreak 2d\_\allowbreak l1\_\allowbreak l2}, \texttt{atg\_\allowbreak hpwl\_\allowbreak 2d\_\allowbreak equivalence} | 1/1 | 任意平面凸包边界变差提取 |
| 定理 2 (3D) | \texttt{edge\_\allowbreak 3d\_\allowbreak l1\_\allowbreak l2}, \texttt{edge\_\allowbreak 3d\_\allowbreak lower\_\allowbreak tight\_\allowbreak diag}, \texttt{atg\_\allowbreak hpwl\_\allowbreak 3d\_\allowbreak projection\_\allowbreak lower\_\allowbreak bound}, \texttt{projection\_\allowbreak average\_\allowbreak bounds} | 1/1 | 三维凸包坐标投影映射 |
| 定理 3 ($K=4$) | \texttt{abs\_\allowbreak add\_\allowbreak plus\_\allowbreak abs\_\allowbreak sub}, \texttt{octCrofton\_\allowbreak eq\_\allowbreak octPhysical}, \texttt{edge\_\allowbreak octilinear\_\allowbreak envelope}, \texttt{atg\_\allowbreak octilinear\_\allowbreak 4\_\allowbreak equivalence} | 3/3 | 一般偶数 $K$ 三角恒等式；Steiner 树 |
| 定理 4 (平滑) | \texttt{smooth\_\allowbreak crofton\_\allowbreak approximation\_\allowbreak bound}, \texttt{smooth\_\allowbreak two\_\allowbreak sided}, \texttt{four\_\allowbreak cOct\_\allowbreak le\_\allowbreak two}, \texttt{octilinear\_\allowbreak quantized\_\allowbreak hardware\_\allowbreak lower\_\allowbreak bound} | 2/2 | WA 熵界证明；CUDA FP32 实现；外部 ATG 假设 |

# 3　确定性 GPU 布局与混合尺寸合法化

同一 GPU 静电引擎内对比 **WA-HPWL**（$K=2$）、**ATG-4**（$K=4$）、**ATG-8**（$K=8$）与 **ATG-Hybrid**（随迄今最小密度溢出 $o_{\min}$ 由 $0.25$ 降至 $0.10$ 平滑过渡至 $\frac{\pi}{4}\mathrm{HPWL}$）。网格密度采用 $M\in\{128,256,512\}$ 的 2D DCT/IDST Poisson 求解器 [1]、宏块精确箱格重叠 $O_x^\top O_y$ 与虚拟填充单元；溢出低于 $35\%$ 时开启分段光滑宏块排斥能，Nesterov 加速迭代 80–700 步直至溢出 $\le 6\%$。

**第四版无偏工程升级（四模式统一代码路径）：** 针对此前 `ibm10`（786 宏块）非确定性异常的根因分析，我们实施三项不窥探任何线长或模式标签的通用修复：（1）启用 `torch.use_deterministic_algorithms(True)` 与 `CUBLAS_WORKSPACE_CONFIG=:4096:8`，在 `ibm10` 上四模式各重复 3 次种子 42 均达到 **0.000 逐位一致**；（2）GP 最佳检查点统一保存并恢复含虚拟填充单元在内的完整状态 $(u_x,u_y,\lambda,\text{overflow},\text{iter})$；（3）宏块合法化将 FP64 阶段 1A 协调投影由 250 步扩展至最多 600 步（零重叠即停），阶段 1B 严格按 `(-area, node_id)` 序与 $(L_1,L_2,y,x)$ 字典序破平局；在固定宏块 GPU 精调（至多 60 步）前，仅将中心严格落入已冻结宏块内部的虚拟填充单元确定性迁至空闲网格，消除假密度尖峰；随后以障碍分段 Abacus [6] 完成标准单元合法化。每份布局同时通过内部五项不变式检查与独立水平扫描线核验（容差 $10^{-5}$；ICCAD04 全部 $1\times 1$ 固定焊盘核实未移动）。

# 4　全网逐边路由与四套容量协议

10 个官方 ICCAD04 电路 [8] 总计 **560,380** 个可移动对象（**3,594** 宏块）、**580,878** 条网、**2,274,932** 个引脚（其中 **174,723** 条 $\deg\ge 4$）。主实验在 RTX 5080 上运行 **10 电路 × 3 配对种子 $\{42,137,2026\}$ × 4 模式 = 120 份布局**并保存四阶段快照。全部线网零抽样分解（$\deg\ge 4$ 批量精确 Prim MST，逐网断言树枝数），映射至 $64\times 64$ 网格（$N_H=N_V=4032$，$N_{D_1}=N_{D_2}=3969$），GPU 展开每条候选 L 型路径的全部单位边（总边次守恒断言）并执行 3 轮定点整数价格协商。每组 $(c,s)$ 由 WA-HPWL 标定四套协议并四模式共享：

- **协议 A（基线各向异性标定）**：每方向正需求第 85 百分位（下限 4），倍率 $\{0.9,1.0,1.1\}$；因基线少走斜线，斜向容量约为正交的 1/3（如 `ibm18` 为 $[79,78,23,26]$）；
- **协议 B（等总预算平衡八向）**：严格守恒协议 A 实际网格总边容量 $B_A=\sum_j N_j C_j^A$ 并四向均分 $C_j^B=B_A/\sum_k N_k$（如 `ibm18` 四向均为 $51.71$），倍率 $\{0.9,1.0,1.1\}$；
- **协议 B07（加权平衡敏感性）**：守恒 $B_A$，权重 $(1,1,0.7,0.7)$，倍率 $\{0.9,1.0,1.1\}$；
- **协议 C（跨架构曼哈顿预算对照）**：将曼哈顿总预算 $B_C=N_HC_H^{\text{Manh}}+N_VC_V^{\text{Manh}}$ 均分至八向四方向（倍率 $1.0$）。

另记录二次树枝长度和 $Q_{\mathrm{trunk}}=\sum\ell_j^2/(2D_{\mathrm{die}}^2)$（仅作几何代理，不称 Elmore 延迟）。共执行 **1,560 次**全网路由。统计先在电路内部对三个配对种子取对数比均值 $z_i=\frac{1}{3}\sum_s\ln(X_{i,s,m}/X_{i,s,\text{HPWL}})$，再对 10 个电路算几何均值并以电路为单位做 10,000 次自助法求 95% 置信区间。

# 5　实验结果与机理诊断

**120/120 份布局**全部通过双重零重叠验证；末次 GP 溢出 $5.774\%$–$6.000\%$，GP 耗时 $3.94$–$12.49$ 秒，合法化耗时 $0.41$–$6.33$ 秒；确定性 GP 时间相对基线仅增加 **+2.75%**（ATG-4）、+2.96%（ATG-8）、+5.53%（Hybrid）。

| 指标 / 路由协议（10 电路 × 3 种子） | ATG-4（均值 / 95% CI / 胜场） | ATG-8（均值 / 95% CI / 胜场） | Hybrid（均值 / 95% CI / 胜场） |
|:---|---:|---:|---:|
| 合法化 HPWL | +0.38% [-1.18,+2.06] (6/10) | +1.15% [-0.48,+2.83] (3/10) | +0.35% [-1.10,+1.78] (4/10) |
| 直角 Steiner 估计 | −0.43% [-1.88,+1.13] (6/10) | +0.24% [-1.32,+1.82] (5/10) | +0.28% [-1.15,+1.67] (4/10) |
| 八向 MST（$45^\circ$） | **−2.75%** [-4.27,-1.08] (**9/10**) | −2.04% [-3.60,-0.41] (8/10) | −0.11% [-1.62,+1.28] (4/10) |
| 欧氏 MST（2.5D） | **−2.84%** [-4.35,-1.18] (**9/10**) | −2.34% [-3.89,-0.71] (9/10) | −0.18% [-1.69,+1.21] (4/10) |
| RUDY 前 1% 热点 | −1.06% [-3.91,+2.02] (7/10) | +0.49% [-2.07,+3.21] (6/10) | −0.60% [-2.52,+1.38] (6/10) |
| 八向 $Q_{\mathrm{trunk}}$ / 经过边次 | **−2.77% / −4.49%** (**9/10**) | −1.90% / −3.82% (8/9) | −1.83% / −0.39% (8/4) |
| 曼哈顿 TOF（协议 A, 100%） | −3.17% [-8.90,+3.21] (6/10) | +2.27% [-3.46,+8.56] (5/10) | +1.37% [-4.21,+7.53] (5/10) |
| 八向 TOF（协议 A, 90 / 100 / 110%） | **−13.4 / −12.8 / −10.9%** (**8/10**) | −10.9 / −9.7 / −7.1% (7/10) | +1.0 / +1.7 / +2.4% (4/10) |
| 八向 TOF（协议 B, 90 / 100 / 110%） | **−27.2 / −31.2 / −35.4%** (**10/10**) | −25.9 / −29.8 / −33.7% (10/10) | −2.4 / −2.5 / −2.6% (6/10) |
| 八向 TOF（协议 B07 / C, 100%） | **−31.0% / −37.3%** (**10/10**) | −28.9% / −35.6% (10/10) | −1.9% / −2.7% (6/10) |

![ICCAD04 10 电路三种子线长变化、置信区间、角度消融与确定性 GPU 耗时](../figures/fig2_ibm_wl_and_congestion.pdf)

**跨种子一致性与方向对齐优势。** 在全部指标与协议上，ATG-4 的几何均值均优于 ATG-8；单看三个种子（42 / 137 / 2026），ATG-4 在协议 A 下八向 TOF 分别为 **−13.79%、−15.02%、−9.61%**，协议 B 下为 **−30.15%、−33.13%、−30.31%**，曼哈顿协议 A 下为 **−4.87%、−4.12%、−0.46%**，零变号。相对于 WA-HPWL，主要八向线长与拥塞改善均通过配对电路自助法 95% 置信区间检验；直接将 ATG-4 与 ATG-8 配对比较，ATG-4 在全部点估计上均占优，且在 OctMST（$-0.72\%$, $[-1.39,-0.09]$）、协议 A 八向 TOF（$-3.45\%$, $[-5.68,-1.16]$）、协议 B07（$-2.91\%$, $[-6.04,-0.07]$）与曼哈顿协议 A（$-5.32\%$, $[-8.31,-2.22]$）上 95% CI 严格排除零，而在 EMST（$-0.51\%$, $[-1.18,+0.13]$）、协议 B（$-2.04\%$, $[-4.57,+0.39]$）与协议 C（$-2.68\%$, $[-6.30,+0.68]$）上跨零。独立角度消融（$K=2,4,8,16$）显示，合法化 EMST（百万单位）在 `ibm04` 上为 `6.843, 6.634, 6.758, 6.665`，在 `ibm08` 上为 `12.099, 11.589, 11.829, 12.016`，同样由 $K=4$ 拔得头筹。`ibm01` 边界端子扰动（$0^\circ,22.5^\circ,45^\circ$ 径向投回矩形边界）下 ATG-4 的 EMST 波幅仅 1.5%。

| 电路（3 种子均值） | 曼哈顿 A 基线 | 曼哈顿 A ATG-4 | 八向 A 基线 | 八向 A ATG-4 | 八向 A ATG-8 | 八向 B 基线 | 八向 B ATG-4 | 八向 B ATG-8 |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| ibm01 | 5,806 | 5,721 | 5,024 | 4,101 | 4,131 | 7,655 | 5,463 | 5,645 |
| ibm02 | 18,996 | 20,528 | 12,700 | 12,696 | 13,173 | 17,091 | 15,441 | 15,861 |
| ibm03 | 15,570 | 17,007 | 11,783 | 11,392 | 11,195 | 18,446 | 13,963 | 13,658 |
| ibm04 | 13,879 | 12,152 | 10,748 | 9,156 | 9,533 | 17,958 | 11,153 | 11,318 |
| ibm06 | 13,470 | 12,134 | 9,960 | 8,041 | 8,427 | 18,800 | 13,202 | 13,300 |
| ibm07 | 18,491 | 15,781 | 14,625 | 11,083 | 11,797 | 25,569 | 15,102 | 15,752 |
| ibm08 | 15,555 | 13,622 | 13,416 | 10,348 | 11,441 | 28,018 | 17,179 | 19,130 |
| ibm10 | 38,632 | 35,133 | 33,411 | 27,351 | 27,990 | 51,088 | 36,010 | 36,020 |
| ibm12 | 36,892 | 38,122 | 30,818 | 28,768 | 31,031 | 55,692 | 37,235 | 39,245 |
| ibm18 | 28,167 | 31,965 | 23,872 | 25,187 | 24,560 | 66,198 | 43,221 | 41,056 |

![ibm04 拥塞热图、ibm10 同 GP 新旧合法化位移对比、四阶段轨迹与零重叠版图](../figures/fig3_rudy_heatmaps_and_convergence.pdf)

**`ibm10` 同 GP 回放与 `ibm18` 分方向拆解。** 在 `ibm10`（786 宏块）的完全相同确定性 GP 检查点（$\Delta x=\Delta y=\Delta\mathrm{HPWL}_{\mathrm{GP}}=\Delta\text{ovfl}=0.0$）上对比旧合法化与第四版，四模式的宏块平均位移全面下降：**HPWL $25.7\to 17.3$（−33%）、ATG-4 $43.3\to 25.9$（−40%）、ATG-8 $50.7\to 26.3$（−48%）、Hybrid $23.6\to 20.2$（−15%）**，标准单元总位移亦全面降低 11%–29.5%，种子 42 四模式稳定收束在 `30.08M–30.26M`（三组种子 12 份布局区间为 `29.83M–33.59M`，消除了此前种子 42 的 `38.43M` 异常，图 3）。在最大电路 `ibm18`（201,920 条网，种子 42）上，协议 A 下 ATG-4 将正交 $H+V$ 溢出猛降 **51.7%**（$17{,}332\to 8{,}370$）且减少总经过边 9,393 条，总溢出微升（$23{,}727\to 25{,}332$）完全源于协议 A 将斜向容量压低至 $(23,26)$ 导致 $D_1+D_2$ 溢出升至 $16{,}962$；一旦按总容量守恒四向均分（协议 B，$51.71\times 4$），WA-HPWL 的斜向轨道几乎闲置（溢出 59）而正交爆表（65,996），ATG-4 则将 `ibm18` 总溢出大降 **33.6%**（$66{,}055\to 43{,}843$，图 4）。

![全网 580,878 线网 CUDA 逐边路由：协议 A/B 对比与三档容量敏感性扫描](../figures/fig5_gpu_edges.pdf)

# 6　三维投影审计与堆叠芯粒封装

20,000 条非退化随机三维线网观测得 $W_3/H_3\in[0.47141,0.66537]$，零违背定理 2，八面体与轴段分别达到 `0.47140` 与 `0.66667`。在 32 芯粒 2 层、64 芯粒 4 层、96 芯粒 4 层三组合成堆叠实例（各 3 种子、27 份布局同层重叠均为 `0.0000 mm`）上，平面八向加垂直项（`3D-OctRDL`）在两组 4 层实例上使垂直 TSV 跨度均下降超过 **9.2%**（$-9.34\%,-9.28\%$）、高斯热点代理下降 **9.02%** 与 **3.55%**；而 32 方向球面近似（`3D-Sphere`）在 2 层实例降低欧氏树长 $3.27\%$ 但推高垂直跨度 $4.95\%$（图 5）。

| 三维实例 / 目标（3 种子均值） | 欧氏 3D MST | 八向 RDL+TSV | 垂直 TSV 跨度 | 热点代理 |
|:---|---:|---:|---:|---:|
| 32 芯粒 2 层 / 3D-OctRDL | −0.95% | −1.32% | +2.89% | +2.59% |
| 32 芯粒 2 层 / 3D-Sphere | −3.27% | −2.68% | +4.95% | +1.44% |
| 64 芯粒 4 层 / 3D-OctRDL | −0.05% | −0.45% | **−9.34%** | **−9.02%** |
| 64 芯粒 4 层 / 3D-Sphere | +0.20% | +1.98% | +3.20% | +4.04% |
| 96 芯粒 4 层 / 3D-OctRDL | −0.18% | −1.06% | **−9.28%** | −3.55% |
| 96 芯粒 4 层 / 3D-Sphere | −1.54% | −0.70% | +5.50% | +4.00% |

\clearpage

![64 芯粒四层堆叠布局视角与三组实例三种子均值对比](../figures/fig4_3d_chiplet_placement.pdf){width=72%}

# 7　局限性与结论

零抽样全网路由消除了跳网误差，但仍属合成模型：树分解固定、每树枝仅两条最短 L 型候选、无任意绕障寻路、未包含真实金属层/过孔/引脚接入与签核时序或 DRC，且协议 B/C 总容量承袭自基线而非晶圆厂 PDK 实测；Lean 4 与 Z3 仅验证表 1 列出的几何代数核心而非 GPU 程序。在上述明确边界内，120 份逐位确定性零重叠布局与 1,560 次全网评估一致表明：**在所评估的路由协议与配对种子上，与布线方向精确匹配的四方向目标（ATG-4）的八向总溢出与线长几何均值持续低于 WA-HPWL 与八方向目标（ATG-8）**；相对于 WA-HPWL，主要八向路由指标的改善通过了配对电路自助法置信区间检验，ATG-4 相对 ATG-8 的直接配对比较在全部点估计上占优（其中 OctMST、协议 A、协议 B07 与曼哈顿协议 A 的 95% CI 排除零，EMST、协议 B 与协议 C 跨零），且仅引入 $+2.75\%$ 的 GPU 全局布局开销。

# 参考文献

1. J. Lu et al., “ePlace: Electrostatics-based placement using fast Fourier transform and Nesterov's method,” *ACM TODAES*, vol. 20, no. 2, pp. 17:1–17:34, 2015.
2. J. Lu et al., “ePlace-MS: Electrostatics-based placement for mixed-size circuits,” *IEEE TCAD*, vol. 34, no. 5, pp. 685–698, May 2015.
3. C.-K. Cheng, A. B. Kahng, I. Kang, and L. Wang, “RePlAce: Advancing solution quality and routability validation in global placement,” *IEEE TCAD*, vol. 38, no. 9, pp. 1717–1730, Sept. 2019.
4. Y. Lin et al., “DREAMPlace: Deep learning toolkit-enabled GPU acceleration for modern VLSI placement,” in *Proc. DAC*, 2019, pp. 1–6.
5. M.-K. Hsu, V. Balabanov, and Y.-W. Chang, “TSV-aware analytical placement for 3-D IC designs based on a novel weighted-average wirelength model,” *IEEE TCAD*, vol. 32, no. 4, pp. 497–509, Apr. 2013.
6. P. Spindler, U. Schlichtmann, and F. M. Johannes, “Abacus: Fast legalization of standard cell circuits with minimal movement,” in *Proc. ISPD*, 2008, pp. 47–53.
7. P. Spindler and F. M. Johannes, “Fast and accurate routing demand estimation for efficient routability-driven placement,” in *Proc. DATE*, 2007, pp. 1226–1231.
8. S. N. Adya et al., “Unification of partitioning, placement and floorplanning,” in *Proc. ICCAD*, 2004, pp. 550–557.
9. OpenAI, “Arithmetic tensor geometry,” OpenAI Math Release Preprint, Dec. 11, 2026.
10. S. L. Teig, “The X architecture: Not your father's diagonal wiring,” in *Proc. SLIP*, 2002, pp. 33–37.
11. T.-C. Chen, Y.-L. Chuang, and Y.-W. Chang, “X-architecture placement based on effective wire models,” in *Proc. ISPD*, 2007, pp. 87–94.
12. T.-C. Chen, Y.-L. Chuang, and Y.-W. Chang, “Effective wire models for X-architecture placement,” *IEEE TCAD*, vol. 27, no. 4, pp. 654–658, Apr. 2008.
13. Q. Wang, X. Li, T. Jia, Y. Lin, R. Wang, and R. Huang, “ATPlace2.5D: Analytical thermal-aware chiplet placement framework for large-scale 2.5D-IC,” in *Proc. ICCAD*, 2024, art. 39, pp. 1–9.
14. D. Kaufmann, A. Biere, and M. Kauers, “Verifying large multipliers by combining SAT and computer algebra,” in *Proc. FMCAD*, 2019, pp. 28–36.
