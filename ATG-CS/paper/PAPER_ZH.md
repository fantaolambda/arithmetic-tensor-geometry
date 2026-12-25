---
title: "量化与模张量计算中的算术张量几何"
subtitle: "紧秩下界、多方张量障碍与 Lean 4 核心形式化验证"
author: "ATG-CS 研究产物 ｜ 第四版（终审定稿）"
date: "2026年12月24日"
lang: zh-CN
---

# 摘要

本文研究当量化线性算子的输出同时承受整数模修正与范数有界残差时，其提升算子至少必须保留多少秩。受 OpenAI《算术张量几何》（Arithmetic Tensor Geometry, ATG）启发，我们将子式整除性秩下界推广至任意实矩阵、任意正整数分母 $D\ge 1$ 与任意整数模数 $M\ge 2$，无需互素假设。显式分块回绕构造在固定纠正矩阵上精确达到整数秩下界，其实际实现秩为 $\lceil r/\lceil r/R\rceil\rceil$，即使在分块大小整除维度时也可能严格低于给定预算 $R$（例如反例 $(r,R)=(6,4)$）。对三方张量，我们展示具有相同二分切割秩 $d$ 但分解行为迥异的张量对，利用可交换正交投影证明无模修正三切片模型的精确最小相对 Frobenius 误差为 $\sqrt{\max(d-3,0)/d}$（命题 1），并在明确平面谱假设下区分固定项数 $m$ 与指数增长项数 $m=3^n$ 两种有限规模下界情形。应用层面给出平面半周长与半包围盒周长的紧比较（$\frac{1}{\sqrt{2}}\mathrm{HPWL}\le \Delta_{\mathrm{ATG}}\le \mathrm{HPWL}$）及有限阿贝尔子群指示矩阵的精确 Goursat 分块单位子式结构。核心代数定理配有 29 条经公理审计的 Lean 4.37.1 根声明（仅依赖 `Init`，零 `sorry`、零自定义公理）、14 项辅助 Z3 SMT 检查和四组可复现计算实验，并显式区分机器证明核心、纸面分析桥梁与外部假设。

# 1　引言、模型与结构映射

2026 年底，OpenAI 发布了两篇数学预印本 [1, 2]：首先在 Volker Strassen 的张量渐近谱 [3] 上建立了欧氏与 $\mathrm{CAT}(0)$ 几何，随后提出**算术张量几何（ATG）** [2]。在 ATG 中，张量因子置于平面点集 $S\subset \mathbb{R}^2$，子集 $I\subseteq S$ 共享大小为 $d$ 的指标需付出几何代价 $\Delta(I)\log_2 d$，其中 $\Delta(I)=\frac{1}{2}\mathrm{Perim}(\mathrm{conv}(I))$ 为凸包周长之半（退化线段按往返计周长，单点代价为零）。

虽然原工作主要面向经典数论，但其双误差分解 $T = Z + G + E$（其中 $Z\in D^{-1}\mathbb{Z}$、$G\in M\mathbb{Z}$、$E\in\mathbb{R}$）为量化与模张量计算提供了清晰的结构抽象。下表列出抽象字典与明确建模边界：$Z$ 表示模约简前的**提升低秩算子**，中间累加器舍入与进位调度被抽象进总残差 $E$，不逐周期模拟 RTL 硬件也不等同于加密协议噪声或安全性证明。

| ATG 原语 | 定点硬件（$Q_{q.b}$ / `INT`） | 合数模数 / 余数系统（RNS） | VLSI 与分布式张量网络 |
|:---|:---|:---|:---|
| 目标张量 $T$ | 理想实数/整数算子（矩阵乘、注意力、DCT） | 理想整数/实数线性或多重线性映射 | 多方广播 / 阿贝尔群码指示张量 $T_C$ |
| 提升近似 $Z\in D^{-1}\mathbb{Z}$ | 模约简前低秩量化权重（$b=\log_2 D$） | 缩放提升算子（分母 $D$） | $m$ 个线容量受限子张量之和 |
| 同余项 $G\in M\mathbb{Z}$ | 补码回绕 $\bmod\,2^q$ | 合数模环 $M=\prod_\ell p_\ell$ | 精确环模回绕项 |
| 范数残差 $E$ | 聚合系数量化与截断误差 | 有界缩放与模近似残差 | 近似张量网络截断残差 |
| 几何代价 $\Delta(I)$ | 旋转不变欧氏凸包半周长 | 跨节点几何通信代价 | 与经典 VLSI $\mathrm{HPWL}(I)$ 成 $\sqrt{2}$ 等价 |

本文按六条主线展开：（1）一般模数谱秩下界（定理 1）；（2）显式回绕构造与实现秩精确性（定理 2）；（3）三切片全局最优误差（命题 1）；（4）固定项数与 $m=3^n$ 情形的条件有限规模线界（定理 3）；（5）平面半周长等价与子群指示码（定理 4–5）；（6）形式化验证范围审计与四组实验。全文使用欧氏内积、谱范数 $\|\cdot\|_2$、Frobenius 范数 $\|\cdot\|_F$ 及以 2 为底的对数。

# 2　一般模数下的谱秩下界

**定理 1（一般模数子式整除与谱秩下界）。** 设 $A = Z + G + E \in \mathbb{R}^{m\times n}$，其中 $Z\in D^{-1}\mathbb{Z}^{m\times n}$ 的实秩为 $R$（$D\in\mathbb{Z}_{\ge 1}$），$G\in M\mathbb{Z}^{m\times n}$（$M\in\mathbb{Z}_{\ge 2}$，不要求与 $D$ 互素），$E\in\mathbb{R}^{m\times n}$。令 $B=Z+G=A-E$，$s=\operatorname{rank}(B)$。

1. **有效秩稳定性。** 对任意奇异值阈值 $\tau>0$，记 $r_\tau(A)=\#\{i:\sigma_i(A)\ge \tau\}$，则
   $$s \ge r_\tau(A) - \frac{\|E\|_F^2}{\tau^2},\qquad \|E\|_2 < \tau \implies s \ge r_\tau(A).$$
2. **精确子式整除。** 对任意 $s\times s$ 子矩阵 $B_{I,J}$，若 $R\le s$，则存在整数分解 $P\in\mathbb{Z}^{s\times R}, Q\in\mathbb{Z}^{R\times s}$ 使 $B_{\mathrm{scaled}} = DB_{I,J} = PQ + (DM)G_{I,J}^{\mathrm{quot}}\in\mathbb{Z}^{s\times s}$，且在 $\mathbb{Z}$ 中满足
   $$(DM)^{s-R}\ \big|\ \det(B_{\mathrm{scaled}}),\qquad\text{等价于}\qquad M^{s-R}\ \big|\ D^R\det(B_{I,J}).$$
3. **谱模秩下界。** 若 $s\ge 1$ 且非零子式满足 $|\det B_{I,J}|\le U^s$（$U>0$，例如 $U=\min\bigl(\|A\|_2+\|E\|_2,\ (\|A_{I,J}\|_F+\|E_{I,J}\|_F)/\sqrt{s}\bigr)$），则
   $$R \ge s\cdot \min\!\left(1,\ \frac{\log_2(M/U)}{\log_2(MD)}\right).$$

**证明。** 对（1）：令 $V_\tau$ 为 $A$ 不小于 $\tau$ 的右奇异子空间，$W=V_\tau\cap \ker(B)$，$h=\dim W$。在 $W$ 上 $Eu=Au$，故 $\|Eu\|_2\ge \tau\|u\|_2$；取 $W$ 的标准正交基求和得 $\|E\|_F^2\ge h\tau^2$，若 $\|E\|_2<\tau$ 则 $h=0$。对 $B|_{V_\tau}$ 应用秩零化度定理得 $s\ge r_\tau(A)-h$。

对（2）：整数矩阵 $DZ_{I,J}\in\mathbb{Z}^{s\times s}$ 的列生成自由阿贝尔群 $\mathbb{Z}^s$ 的子群，故仍自由且秩 $R'\le R$；取其 $\mathbb{Z}$-基补零列作 $P\in\mathbb{Z}^{s\times R}$，列坐标作 $Q\in\mathbb{Z}^{R\times s}$，即得 $DB_{I,J}=PQ+(DM)G_{I,J}^{\mathrm{quot}}$。按行多重线性展开行列式 $\det(PQ+(DM)G^{\mathrm{quot}})=\sum_{K\subseteq [s]}\det(\mathrm{mix}_K)$：任何从 $PQ$ 选取超过 $R$ 行的项，再展开为 $Q$ 行的线性组合必含重复行，由鸽巢原理行列式为零（Lean 定理 `det_eq_zero_of_rank_rows_gt`）；其余每项至少含 $s-R$ 个来自 $(DM)G^{\mathrm{quot}}$ 的行，故 $(DM)^{s-R}\mid\det(B_{\mathrm{scaled}})$（`general_modulus_minor_divisibility`）。

对（3）：若 $R\ge s$ 显然成立；若 $R<s$，由非零子式得 $(DM)^{s-R}\le |\det(B_{\mathrm{scaled}})|\le (DU)^s$，整理得 $M^s\le (MD)^R U^s$（整数情形见 `spectral_modular_rank_lower_bound`），取 $\log_2$ 即得。由 Hadamard 与均方根不等式即得 $U$ 的两种上界。

**注 1（$A=I_r$ 时的子矩阵范数归一化）。** 当 $A=I_r$、$D=2^b$、$M=2^q$、$\tau=1$ 且 $\|E\|_F\le \epsilon\sqrt{r}$（$\epsilon<1$）时，$s\ge (1-\epsilon^2)r$。任意 $s\times s$ 子矩阵至多含 $s$ 个 1，故 $\|I_r[I,J]\|_F\le \sqrt{s}$，除以 $\sqrt{s}$ 得 $U\le 1+\epsilon/\sqrt{1-\epsilon^2}$，从而精确恢复 OpenAI ATG 定理 2.1 [2]（不可误用整矩阵范数替代子矩阵范数）。

# 3　显式回绕秩坍缩构造与精确实现秩

**定理 2（显式回绕构造与精确整数界）。** 对任意 $r\ge 1$、秩预算 $1\le R\le r$、块长 $k=\lceil r/R\rceil$ 与模数 $M\ge 2$，令 $D=M^{k-1}$，$u=\lceil r/k\rceil$。对零起始下标 $i,j\in\{0,\dots,r-1\}$，记 $b(i)=\lfloor i/k\rfloor$、$o(i)=i\bmod k$。定义 $Z=D^{-1}PQ\in D^{-1}\mathbb{Z}^{r\times r}$（$0\le t<R$）：
$$P_{i,t}=\mathbf{1}[t=b(i)]\,M^{k-1-o(i)},\qquad Q_{t,j}=\mathbf{1}[t=b(j)]\,M^{o(j)},$$
同块且 $o(j)>o(i)$ 时令 $G_{i,j}=-M^{o(j)-o(i)}\in M\mathbb{Z}$（其余为零），令 $E=I_r-Z-G$。则：

1. $Z$ 的确切秩为 $R_{\mathrm{actual}}=u=\lceil r/k\rceil\le R$，$I_r=Z+G+E$ 恒成立（`collapse_exact_decomposition`）；
2. $E$ 为块内严格下三角矩阵，相对误差满足 $\epsilon^2=\|E\|_F^2/\|I_r\|_F^2 < 1/(M^2-1)$（`collapse_frobenius_error_bound`）；
3. **固定 $B=Z+G$ 时的精确整数紧性**：因 $B=I_r-E$ 为单位下三角矩阵，$s=r,\det(B)=1$，取 $U=1$ 代入定理 1 得 $\operatorname{rank}(Z)\ge\lceil r/k\rceil=R_{\mathrm{actual}}$，作为整数精确匹配（此紧性针对该构造出的 $B$，不声称对所有容许误差 $E$ 均最优）；
4. **预算与实现秩的区分**：若 $k\mid r$，则 $R_{\mathrm{actual}}/r=1/k$；仅当 $r=Rk$ 时才进一步保证 $R_{\mathrm{actual}}=R$ 且 $(MD)^R=M^r$，此时固定 $r=Rk$ 令 $M\to\infty$ 有 $R/L_F\to 1$。

**证明。** 由 $(u-1)k<r\le uk$ 恰有 $u\le R$ 个非空块。各块为互不相交支撑的非零外积，取各块首行首列得 $I_u$，故实秩恰为 $u$（整数分解最小内维数 $\ge u$ 见 `ExactBlocks.head_minimal`）。同块上三角项被 $G$ 精确抵消，下三角距对角线 $h$ 的残差为 $-M^{-h}$，长度 $\ell$ 的块贡献 $\sum_{h=1}^{\ell-1}(\ell-h)M^{-2h}<\ell/(M^2-1)$，求和除以 $r$ 得误差界。仅依赖误差预算的一般下界为
$$L_F=r(1-\epsilon^2)\frac{\log_2 M-\log_2(1+\epsilon/\sqrt{1-\epsilon^2})}{k\log_2 M},$$
当 $r=Rk$ 且 $M\to\infty$ 时 $\epsilon=O(M^{-1})$，故 $L_F/(r/k)=1-O(M^{-1}/\log M+M^{-2})$。

**注 2（$(6,4)$ 反例）。** 当 $(r,R)=(6,4)$ 时，$k=\lceil 6/4\rceil=2$ 整除 $6$，但 $u=3<R=4$ 且 $Rk=8\ne 6$（`ExactBlocks.budget_regression`），说明 $k\mid r$ 单独不足以推出预算耗尽；$(5,4)$ 同样给出 $k=2,u=3$，但 $u/r=3/5>1/k$。

# 4　超越全部矩阵切割的多方张量障碍

在 $V=\mathbb{R}^d$（$d\ge 2$）上比较 GHZ/复制张量与小 Coppersmith–Winograd 张量 [4]：
$$Y_d=\sum_{i=0}^{d-1}e_i^{\otimes 3},\qquad U_d=\sum_{j=1}^{d-1}\bigl(e_0\otimes e_j\otimes e_j+e_j\otimes e_0\otimes e_j+e_j\otimes e_j\otimes e_0\bigr).$$

**定理 3（切割秩盲视与条件有限规模线界）。**

1. **无条件切割秩盲视（`cut_rank_blindness_ghz_vs_cw`）。** 对任意 $d\ge 2$，$Y_d$ 与 $U_d$ 的全部三种二分展开均包含显式 $d\times d$ 单位子式（$\det=1$），故三向切割秩均为 $d$。但 $U_d$ 恒等分解为 3 条单边成对连线之和，每条键维数仅 $d-1$（单条代价 $\log_2(d-1)<\log_2 d$）。
2. **条件有限规模线界（`atg_finite_n_wire_lower_bound`）。** 设 $Y$ 为平面顶点集 $S$ 上的共享指标乘积，$D_Y$ 为单份张量条目数，$Y^{\otimes n}=Z_n+G_n+L_n$，其中 $Z_n=\sum_{j=1}^m Z_{n,j}\in 2^{-b}\mathbb{Z}$、$G_n\in 2^q\mathbb{Z}$、$Z_{n,j}$ 由总几何代价 $C_j$ 的连线乘积经局部线性限制得到。记 $\epsilon_n=\|L_n\|_F/\|Y\|_F^n$、$\alpha=\log_2(1+3\epsilon_n)$、$\beta=b/(b+q)$、$t=t_n=\alpha+\beta<1$。在 Lean 接口 `PlanarATGData` 的两条显式外部假设下：
   $$(1-t)\bigl(nw(Y)-\mathcal{P}(Z_n)\bigr)\le t\operatorname{diam}(S)n\log_2 D_Y+\Delta(S)\log_2 3,\qquad \mathcal{P}(Z_n)\le \max_j C_j+\Delta(S)\log_2 m,$$
   成立
   $$\max_{1\le j\le m} C_j \ge nw(Y)-\frac{t\operatorname{diam}(S)n\log_2 D_Y+\Delta(S)\log_2 3}{1-t}-\Delta(S)\log_2 m.$$
   在单位等边三角形（$\Delta(S)=3/2,\operatorname{diam}(S)=1$）上对 $Y_d$（$D_Y=d^3,w(Y_d)=\frac{3}{2}\log_2 d$）除以 $n\log_2 d$ 得：
   $$\frac{\max_{1\le j\le m} C_j}{n\log_2 d}\ge \frac{3}{2}-\frac{3t}{1-t}-\frac{\frac{3\log_2 3}{2(1-t)}+\frac{3\log_2 m}{2}}{n\log_2 d}.$$

**证明。** 首模展开上，$Y_d$ 取列 $(j,j)$，$U_d$ 依次取列 $(1,1)$ 及 $(0,1),\dots,(0,d-1)$，均得 $I_d$；对称性覆盖另两种展开，按 $e_0$ 位置分组即得 $U_d$ 的三条连线。条件部分将首式除以 $1-t>0$ 并代入次式即得；对指数 $2^{H/\Delta(S)}$ 具直和可加性的谱泛函，用最大值乘项数 $m$ 上界后取对数即得 $\Delta(S)\log_2 m$ 项。

**命题 1（无模修正三切片模型的精确最优误差）。** 用三个分别落于 $u_1\otimes V\otimes V$、$V\otimes u_2\otimes V$、$V\otimes V\otimes u_3$（$u_i$ 为 $\mathbb{R}^d$ 中一维直线）的张量之和逼近 $Y_d$，即使限制两模因子秩至多 $d-1$，最小相对 Frobenius 误差恰为 $\sqrt{\max(d-3,0)/d}$。

**证明。** 令 $P_i$ 为第 $i$ 模直线正交投影、其余模恒等。三个投影可交换，$Q=\prod_{i=1}^3(I-P_i)$ 消灭全部候选和。在共同特征基上逐特征值检验知 $I-Q\preceq\sum_i P_i$。因各模展开行标准正交，$\|P_i Y_d\|_F^2=1$，故误差平方至少为 $\|QY_d\|_F^2\ge d-3$（且非负）。取坐标轴直线并用秩一矩阵保留 $\min(3,d)$ 个不同对角项（其余置零）即精确达到该界。

**注 3（固定 $m$ 情形与等项数 $m=3^n$ 情形的严格区分）。** （i）若 $m$ 固定（或 $\log m=o(n)$）且 $t_n\to t<1$，每份下界收敛至 $\frac{3}{2}-\frac{3t}{1-t}$（如 $t=0.10$ 时极限为 $7/6\approx 1.167$ 而非 $3/2$；仅当 $t<1/7$ 时超过 1）。（ii）将 $U_d$ 展开至 $n$ 次张量幂得 $m=3^n$ 项，代入后每份扣除 $\frac{3\log_2 3}{2\log_2 d}$，极限为 $\frac{3}{2}-\frac{3t}{1-t}-\frac{3\log_2 3}{2\log_2 d}$。该极限超过 1 当且仅当 $0\le t<1/7$ 且 $\log_2 d>\frac{3(1-t)\log_2 3}{1-7t}$；当 $t=0$ 时化为渐近参考阈值 $d>27$（$d=16$ 时仅 $0.9056$）。超过 1 足以超越显式构造代价 $\log_2(d-1)/\log_2 d$，但下界低于 1 不构成反向证明。

![三切片精确最优界、固定项数下界与等项数渐近参考线](../figures/fig2_multipartite_separation.pdf)

# 5　ATG–VLSI 等价定理与凸硬件布局

**定理 4（ATG–VLSI 紧等价）。** 对任意非空有限平面点集 $I\subset\mathbb{R}^2$，记半包围盒周长 $\mathrm{HPWL}(I)=(\max x-\min x)+(\max y-\min y)$，则
$$\frac{1}{\sqrt{2}}\,\mathrm{HPWL}(I)\le \Delta_{\mathrm{ATG}}(I)\le \mathrm{HPWL}(I).$$
两端均精确可达：轴对齐矩形达到上界（`hpwl_upper_tight_rect`），$45^\circ$ 对角线段达到下界（`hpwl_lower_tight_diag`）。对任意非负网权 $w_\nu\ge 0$，总目标 $\sum_\nu w_\nu\Delta_{\mathrm{ATG}}(x(I_\nu))$ 凸、正一次齐次、平移不变（`width_translation_invariant`）且旋转不变。

**证明。** 对凸包边界每条边应用 $\frac{1}{\sqrt{2}}(|dx|+|dy|)\le\sqrt{dx^2+dy^2}\le |dx|+|dy|$（`edge_l1_l2_equivalence`）。凸多边形沿两坐标轴各由两条单调链组成，故总坐标变差分别为 $2W,2H$，求和除二即得（`atg_vlsi_hpwl_equivalence`）。由 Crofton 积分公式 $\Delta_{\mathrm{ATG}}(I)=\frac{1}{2}\int_0^\pi(\max_I u_\theta^\top x-\min_I u_\theta^\top x)\,d\theta$ 直接推出凸性、正齐次性与平移/旋转不变性（有限角离散近似不再具有任意角度旋转不变性）。

**推论 1（条件 VLSI 量化模线长下界，`vlsi_quantized_modular_hpwl_lower_bound`）。** 在 `PlanarATGData` 下，若 $nw(Y)=\Delta_{\mathrm{ATG}}(P_Y)n_{\mathrm{bits}}$（$n_{\mathrm{bits}}\ge 0$）且 $\max_j C_j\le\Delta_{\mathrm{ATG}}(P_Z)$，则
$$\mathrm{HPWL}(P_Z)\ge \frac{1}{\sqrt{2}}\mathrm{HPWL}(P_Y)\,n_{\mathrm{bits}}-\frac{(\alpha+\beta)\operatorname{diam}(S)n\log_2 D_Y+\Delta(S)\log_2 3}{1-\alpha-\beta}-\Delta(S)\log_2 m.$$

# 6　阿贝尔子群码的 Goursat 分块展平

**定理 5（Goursat 分块单位子式与切割秩恒等式）。** 设 $C\le G_1\times G_2$ 为有限阿贝尔子群码 [5]，指示展平矩阵 $M_C(a,b)=\mathbf{1}[(a,b)\in C]$，投影 $\pi_1(C),\pi_2(C)$，核 $K_1=\{a:(a,0)\in C\},K_2=\{b:(0,b)\in C\}$，陪集数 $r=|\pi_1(C)/K_1|$。则：

1. **行二分律（`abelian_code_goursat_identical/disjoint`）**：活跃行 $a,a'\in\pi_1(C)$ 当 $a-a'\in K_1$ 时完全相同，否则支撑互不相交；
2. **配对陪集单位子式（`abelian_code_coset_minor_identity`）**：选取 $r$ 个 $K_1$-不等价代表元及其配对列即得 $r\times r$ 单位子矩阵（$\det=1$），去除零行列重排后 $M_C\cong J_{|K_1|\times|K_2|}\otimes I_r$；
3. **精确基数公式（`codeSize_eq_proj1_mul_ker2`, `abelian_code_cut_rank_identity`）**：$|C|=|\pi_1(C)||K_2|=|\pi_2(C)||K_1|$ 且 $r|C|=|\pi_1(C)||\pi_2(C)|$。

因此 $M_C$ 的全部非零奇异值均为 $\sqrt{|K_1||K_2|}$（重数 $r$），对抽取的单位子式应用定理 1 即得量化模秩下界。

**注 4（关于酉 DFT 字符表的范围边界）。** 定理 5 仅针对 $0/1$ 子群指示张量 $T_C$（如实验 4 的四方模加群码 $\{(x,y,x,x+y)\}\le\mathbb{Z}_4^4$）。复单位根 DFT 字符表不是 $0/1$ 指示矩阵，将其经基变换接入定理 1 需另行验证量化格与模同余在变换下的保持性。

# 7　形式化验证架构与精确覆盖边界

全部 7 个 Lean 4 模块位于 `lean/ATGCS/`，仅依赖 Lean 4.37.1 内置 `Init` 通过 `lake build ATGCS` 编译（零 Mathlib、零 `sorry`、零自定义公理，29 条根声明审计通过），`experiments/z3_smt_audit.py` 另通过 14/14 项 Z3 检查。下表显式区分机器验证范围与纸面/外部范围：

| Lean 4 模块 | Lean 4 内核机器证明范围 | 纸面分析桥梁 / 外部假设范围 |
|:---|:---|:---|
| `Basic` & `DivisibilityBound`（定理 1） | 行多重线性展开、鸽巢秩零化、给定整数 $P,Q$ 的 $(DM)^{s-R}\mid\det$、整数幂界 $M^s\le(MD)^R U^s$、整数向量能量界 | 实数 SVD 与核交维数、标准正交基能量界、自由阿贝尔 $\mathbb{Z}$-基提取、实对数步 |
| `RankCollapse` & `ExactBlocks`（定理 2） | 缩放分解、误差平方上界、块数取整界、可整除与预算区分、$(6,4)$ 反例、首项单位子式与整数分解最小内维数 | 单位子式向实秩传递、下三角行列式与 $M\to\infty$ 极限 $R/L_F\to 1$ |
| `MultipartiteGap`（定理 3） | $Y_d,U_d$ 全部三向 $d\times d$ 单位子式、$U_d$ 三线恒等式、由 `PlanarATGData` 推出的条件线界 | 外部 ATG 定理 1.1（`h_two_error`）与直和单调性（`h_direct_sum`）；命题 1 正交投影证明与渐近分界 |
| `VLSIHPWL`（定理 4、推论 1） | 逐边 $\ell_1/\ell_2$ 等价、单调链变差望远镜和、给定 `h_x_var/h_y_var` 的周长双界、矩形/对角见证、平移不变性、条件推论 | 任意平面凸包提取边界单调变差；Crofton 积分、旋转不变性与非负权凸性 |
| `AbelianCodes`（定理 5） | Goursat 行二分律、配对陪集 $r\times r$ 单位子式、精确基数与切割秩恒等式、奇偶校验码实例化 | 实数域平奇异值谱 $\sqrt{|K_1||K_2|}$ 及代入定理 1 |

# 8　计算实验与完整数据

全部实验经 `python experiments/run_all.py` 确定性复现。

**实验 1（回绕秩坍缩与实算子有效秩）。** 使用任意精度整数算术测试 **56 组整除情形**（$r=64$，$R\in\{1,2,4,8,16,32,64\}$，二进制模数 $2^4,2^8,2^{12},2^{16}$ 与合数 RNS 模数 $15,210,2310,65520$）及 **7 组非整除或预算未耗尽情形** $(r,R,M)\in\{(5,4,256),(5,4,65520),(64,5,256),(64,6,2310),(64,10,65520),(65,10,256),(6,4,256)\}$。每组均执行真实大整数矩阵乘 $PQ$、交叉相乘加最大公因数无浮点行消元、独立验证 $DI_u$ 块首子式，并独立从次对角幂次计算残差。**63/63 组**全部通过秩、同余、三角性、分解与严格误差界检查：

- 二进制 $M=2^{16},r=64,R=8$：通用误差下界 $L_F=7.999990$，紧度比 $1.000001$，实测 $\epsilon=1.427\times 10^{-5}$；
- 合数 RNS $M=65520,r=64,R=8$：$L_F=7.999990$，紧度比 $1.000001$，实测 $\epsilon=1.428\times 10^{-5}$（$M=2310$ 时 $L_F=7.999580$，紧度比 $1.000052$）；
- 非整除 $(5,4,65520)$：$k=2$，实际实现秩 $R_{\mathrm{actual}}=3<R_{\mathrm{budget}}=4$，$L_F=2.50000$，固定 $B$ 精确整数界为 $3$；
- **整除块长反例 $(r,R,M)=(6,4,256)$**：$k=2\mid 6$，$D=256$，预算秩 $4$，实际实现秩 **$3$**，一般连续下界 **$2.998485$**，固定 $B$ 整数下界 **$3$**，实测相对误差 **$0.002762$** 严格低于理论上界 $(256^2-1)^{-1/2}=0.003906$。

![回绕秩坍缩、误差衰减与一般实算子有效秩下界](../figures/fig1_rank_collapse_and_pareto.pdf)

**实验 2（多方切割秩盲视、三切片最优拟合与有限规模下界）。** 在 $d=2,4,8,16,32$ 上 $Y_d$ 与 $U_d$ 全部三种展开数值秩均为 $d$。独立三切片交替截断 SVD 拟合在 $d=4,6,8,12,16$ 对 $Y_d$ 得到误差 `0.500000, 0.707107, 0.790569, 0.866025, 0.901388`，与命题 1 精确全局最优解 $\sqrt{\max(d-3,0)/d}$ 吻合至六位小数，而对 $U_d$ 均为 `0.000000`。取 $t=0.02,n=100,m=3^n$ 时，$d=32,64,128,256$ 的归一化下界依次为 `0.9584, 1.0385, 1.0957, 1.1386`（对条件不等式的数值求值，非通信硬件实测）。

**实验 3（VLSI 半周长审计、严格可行布局与旋转稳定性）。** 18,000 个非退化平面测试点集比值全部位于 $[0.70710678, 1]$，零越界。布局采用三阶段递增二次罚函数，平滑温度与罚系数依次为 $(0.35,40),(0.12,250),(0.04,1500)$，每阶段 L-BFGS-B 设为 `maxiter=2000`、`ftol=1e-11`、`gtol=1e-7`，随后接逐对推开与圆心径向裁剪修复。全部 **171/171 个内层优化阶段**（45 次主试验 + 12 次旋转重优化，最大迭代 524 步）与 **57/57 次末阶段求解均满足相对目标下降退出判据**，末阶段最大梯度无穷范数为 $1.37\times 10^{-2}$（因此不声称严格驻点或全局最优）。全部 57 组在修复前即已满足中心间距与中心半径约束（$10^{-6}$ 容差，**最大修复位移为 `0.000`**）。完整修复前后坐标与 171 阶段状态保存于 `results/coordinates.json`。约束作用于圆心而非整圆物理边界。

| 拓扑（5 初值均值，0 违例） | $\min d / \rho_{\min}$ | $\Delta_{\mathrm{ATG}}$ | EMST | OctMST | RMST | HPWL |
|:---|---:|---:|---:|---:|---:|---:|
| 12 芯粒交叉（$\rho_{\min}=1.8$） | 1.818 / 1.80 | −0.34% | +0.15% | +1.01% | +1.51% | +1.20% |
| 16 芯粒脉动（$\rho_{\min}=1.6$） | 1.617 / 1.60 | −0.12% | −1.06% | −0.22% | +2.07% | +2.89% |
| 20 芯粒层次（$\rho_{\min}=1.5$） | 1.517 / 1.50 | −1.64% | −0.46% | −0.16% | +1.07% | +0.89% |

表中为 $K=8$ 相对 $K=2$ 的变化百分比。将交叉拓扑固定端与初值同步旋转 $0^\circ,15^\circ,30^\circ,45^\circ$ 后重优化，$K=2,4,8$ 的凸包目标波幅依次为 **8.249%、7.286%、0.370%**，欧氏 MST 波幅依次为 **7.968%、9.604%、0.951%**（有限角近似不具严格旋转不变性）。

![半周长紧界审计、严格可行多拓扑布局与零重叠版图](../figures/fig3_vlsi_hpwl_and_placement.pdf)

\clearpage

**实验 4（阿贝尔子群码、高斯切割公式与指示矩阵模秩界）。** 穷举审计五类 $0/1$ 阿贝尔子群码的全部 **406 个有向非平凡切割**，Goursat 公式与 SVD 秩误差为 **0**，平奇异值谱误差 $<6.7\times 10^{-16}$。单位边长正多边形上 3600 角度求积与 10 万样本二维标准高斯蒙特卡洛估计误差不超过 `0.084%`（按角度与半径独立性及期望半径 $\sqrt{\pi/2}$，两者理论期望相同）。最后一列为将定理 1 应用于抽取的最大秩单位子式（$\epsilon=0.05,b=4,M=2^{32}$）所得下界，不代表加密协议实现或傅里叶变换。

| 子群指示码 | 切割 | 失配 | $r_{\max}$ | 角度求积 | 高斯估计 | 偏差 | $R_{\mathrm{LB}}$ ($M=2^{32}$) |
|:---|---:|---:|---:|---:|---:|---:|---:|
| $\mathrm{Rep}(3,4)$ | 6 | 0 | 4 | 3.0000 | 2.9989 | 0.038% | 3.539 |
| $\mathrm{SPC}(3,4)$ | 6 | 0 | 4 | 3.0000 | 2.9989 | 0.038% | 3.539 |
| 模加码 ($d=4$) | 14 | 0 | 16 | 5.6569 | 5.6521 | 0.083% | 14.155 |
| Hamming $[7,4,3]$ | 126 | 0 | 8 | 7.4194 | 7.4172 | 0.029% | 7.078 |
| $RM(1,3)$ $[8,4,4]$ | 254 | 0 | 16 | 10.0547 | 10.0487 | 0.060% | 14.155 |

![高斯切割公式验证、Goursat 切割秩谱与指示矩阵模秩界](../figures/fig4_abelian_codes_and_rns.pdf){width=68%}

# 9　局限性、边界声明与复现

1. **无条件结果与 ATG 条件结果的边界**：定理 1、2、3(a)、命题 1、定理 4、5 不依赖 OpenAI 2026 年 12 月预印本；主要离散代数核心已由 Lean 4.37.1 验证，命题 1 的正交投影最优性证明及相关实分析桥梁由正文纸面证明给出；定理 3(b) 与推论 1 严格以 `PlanarATGData` 外部接口为前提。
2. **有限项数预算**：指数增长项数不可省略直和损耗；本文比较的是指定显式构造而非 $U_d^{\otimes n}$ 的最优分解。
3. **合成布局范围**：实验 3 的圆心模型不含真实宏块障碍、标准单元行或详细布线，几何代理收益不可外推为实际芯片时序或布线收益。
4. **一键复现**：在项目根目录执行 `python experiments/run_all.py` 重跑 Z3 审计与全部四组实验；在 `lean/` 子目录执行 `lake build ATGCS` 重验 29 条 Lean 4 声明。

# 参考文献

1. OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, OpenAI Math Release Preprint, Nov. 24, 2026.
2. OpenAI, *Arithmetic tensor geometry*, OpenAI Math Release Preprint, Dec. 11, 2026 (Theorems 1.1, 2.1, and Section 13).
3. V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152.
4. D. Coppersmith and S. Winograd, *Matrix multiplication via arithmetic progressions*, J. Symbolic Comput. 9 (1990), 251–280.
5. G. D. Forney and M. D. Trott, *The dynamics of group codes: dual abelian group codes and systems*, IEEE Trans. Inform. Theory 50 (2004), 2935–2965.
6. A. E. Caldwell, A. B. Kahng, and I. L. Markov, *Can recursive bisection alone produce routable placements?*, Proc. DAC (2000), 477–482.
