# 非仿射 Sinkhorn 偏差的二阶项：结论与 Lean 复核

针对[原稿末尾问题 (i)](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L990)，已证明以下结论：

1. **原定理 1.2 的假设不足以保证存在常数二阶系数。** 在单位球上，即使传输是均匀椭圆的多项式梯度微分同胚，正 Lipschitz 密度仍能使归一化二阶余项的子列极限集成为非退化闭区间。原稿的 \(O(\varepsilon^2)\) 估计在这个例子中仍成立。
2. **加强正则性后有完整公式。** 源密度在闭域为 \(C^1\)，势在闭域上有 \(C^3\) 邻域延拓时，已证明下述 \(o(\varepsilon^2)\) 展开。保留凸源域，允许非凸目标域。若 \(DT\,n=n\) 在整个源边界成立，二阶边界项也相消。
3. **对原定理 1.2 的每一对数据，已给出常数二阶系数存在的充要条件。** 以下第 3 节定义一列数 \(Z_n\)。每项只用有限多个分区单元的精确概率质量、代表点之间的距离和有限次运算。常数二阶系数存在当且仅当 \((Z_n)\) 是柯西列，这时 \(B_2=\lim_n Z_n\)。判据无需输入最优映射、势函数、最优成本或任何边界积分。验证柯西条件仍涉及无限序列。
4. **即使不收敛，也能确定全部聚点。** 归一化二阶余项的聚点集一定是非空紧闭区间。另一套有限求和公式在每个尺度与该余项相差 \(O(\varepsilon)\)，沿一条固定序列取样就能保留全部聚点。

各结论均使用原项目的 `SinkhornBoundary.euclideanBias`。英文推导见 [Derivation.md](Derivation.md)，统一入口为 [Formalization/NonAffineSinkhorn.lean](../Formalization/NonAffineSinkhorn.lean)。下列新声明均在 `NonAffineSinkhorn` 命名空间。

## 1. 正定理与假设

以[原稿第 89–114 行](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L89)的全平方代价 \(|x-y|^2\)、概率乘积参考测度和半线常数 \(C,C_1\) 为准。记
\(\mu=f\,dx|_U\)、\(\nu=g\,dy|_V\)，\(D_\varepsilon=S_\varepsilon(\mu,\nu)-W_2^2(\mu,\nu)\)。对照[第 150–159 行](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L150)，`second_order_limit` 和 `nonaffine_expansion` 的假设如下。

| Lean 参数 | 数学内容 |
|---|---|
| `E` | 非平凡有限维实内积空间，Borel 结构及标准体积。包括任意 \(d\ge2\) 和 \(d=1\)。 |
| `DomainDensity U f`、`DomainDensity V g` | 两域有界开，密度在各自闭域连续、处处正，开域积分为 1。`law` 先限制体积到开域，边界外无需光滑。 |
| `RegularBoundary U`、`RegularBoundary V` | 每个边界点附近有正侧定义域的 \(C^2\) 局部定义函数，边界微分非零。 |
| `GradientMap U Φ T M c L B` | \(U\) 凸，闭域上 \(T=\nabla\Phi,\ M=DT\)，按闭域内微分理解；\(0<cI\le M\le LI\)，\(M\) 的 Lipschitz 常数至多为参数 `B`。 |
| `ho`、`hp` | \(T(U)=V\)，且 \(T_\#\mu=\nu\)。 |
| `hd` | `ContDiffOn ℝ 1 f (closure U)`，即源密度连同一阶导数连续到边界。 |
| `hΦ` | `ExtendsPotential U Φ`：存在与 \(\Phi\) 在闭域相等的函数，在闭域每点附近为 \(C^3\)。 |

`hd` 和 `hΦ` 是正结果使用的额外正则性。推前和变量替换给出 \(g(Tx)=f(x)/\det M(x)\)，包括边界。目标密度在闭域的可微性及导数连续性分别由 `Body.Gradient.target_differentiable`、`Body.Gradient.target_derivative_cont` 导出。无需对跳到零的全空间延拓求导。主定理的参数中没有边界层极限、试探核、最优缩放、标架、精确匹配的边缘修正或给定二阶渐近。

### 公式

取 \(G=M\)、\(\rho=f/\sqrt{\det M}\)、\(dV_G=\sqrt{\det M}\,dx\)。设
\[
 A_{ijk}=\partial_k M_{ij},\quad \tau=d\log\det M,\quad
 \sigma=\sqrt{n\cdot M^{-1}n},\quad N=M^{-1}n/\sigma,\quad
 dS_G=\sqrt{\det M}\,\sigma\,dS .
\]
\(n\) 为欧氏外法向；\(dS\) 为按欧氏体积归一化的 Hausdorff 面积。协向量用 \(G^{-1}\) 取范数；\(|A|_G^2\) 的三个指标各用一次 \(G^{-1}\) 收缩。\(H_G\) 是外向主曲率之和，欧氏球取正。Lean 用归一化法向场的散度加 \(d\log\sqrt{\det M}(N)\) 表示它，已证明等于切向迹。

\[
\begin{aligned}
\mathcal B_U(G,\rho)
={}&\int_U \rho\left(
  \frac{|d\log\rho|_G^2}{16}+\frac{|A|_G^2}{48}
  -\frac{|\tau|_G^2}{64}\right)dV_G\\
 &+\int_{\partial U}
  \left[-2C_1\,d\rho(N)+\left(\frac18-2C_1\right)H_G\rho\right]dS_G .
\end{aligned}
\]
对欧氏自项取 \(G=I\)，此时 \(A=\tau=0\)。最终
\[
\begin{aligned}
L_\partial&=-C\int_{\partial U}f\left(1+|M^{-1}n|-2\sigma\right)dS,\\
B_2&=\mathcal B_U(M,\rho)-\tfrac12\mathcal B_U(I,f)-\tfrac12\mathcal B_V(I,g),\\
D_\varepsilon&=L_\partial\varepsilon^{3/2}+B_2\varepsilon^2+o(\varepsilon^2).
\end{aligned}
\]

`Hessian.bulk` 和 `Hessian.wall` 已分别把体积、面积因子写入被积函数，实际对 **欧氏** \(dx,dS\) 积分。`secondCoefficient` 不含极限或成本下确界。`coefficient_integrable` 另证三组体积分和面积分共六个积分均可积。令 \(h=\sqrt\varepsilon\)，`domain_limits` 与 `source_expansion` 还分别给出[原稿中心化成本](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L172)的交叉项和两个自项至 \(h^2\) 阶的极限。

**成本定义核对。** [原项目的目标函数](../Formalization/SinkhornBoundary/Transport.lean#L31)先取平方距离的实值积分，再嵌入扩展非负实数。`open_costs` 用两边紧支撑证明每个耦合下平方距离均可积，且两个下确界均有限。`open_cost_eq_lintegral` 逐计划换成非负 Lebesgue 积分，直接得到
\[
 E_\varepsilon(\mu,\nu)=\inf_{\gamma\in\Pi(\mu,\nu)}
 \left(\int^{+}|x-y|^2\,d\gamma+\varepsilon\,\mathrm{KL}(\gamma\mid\mu\otimes\nu)\right).
\]
下确界包括奇异耦合及熵无穷的耦合；正则化参数为零时保留所有耦合并得到 \(W_2^2\)。见[两个等式的 Lean 类型](Audit.log#L5711)。两项自成本分别代入同一个概率测度即可。

## 2. 原正则性下的反例

设 \(U=V\) 为开单位球，\(t=1-|x|\)，\(\chi(t)=\sin(\log(1+|\log t|))\)。取
\[
 \Phi(x)=\tfrac3{16}|x|^2+\tfrac5{32}|x|^4,\qquad
 T(x)=(\tfrac38+\tfrac58|x|^2)x,\qquad
 f(x)=\frac{1+\tfrac12 t\chi(t)}{Z},\qquad
 g(Tx)=\frac{f(x)}{\det DT(x)}.
\]
其中 \(Z\) 为分子在球内的积分，\(t\chi(t)\) 在 \(t=0\) 处取零。原始密度位于 \([1/2,3/2]\)。两密度在各自闭球上严格正且 Lipschitz，传输固定球面，\(3I/8\le DT\le9I/4\)，边界法向特征值为 \(9/4\)。`Radial.nonaffine` 排除了整个闭球上的仿射表示；`diffeo` 和 `inverse_smooth` 给出全空间同胚及其逆的 \(C^2\) 正则性。

写 \(S_d=d|U|=|\partial U|\)。对上述指定的 `wave` 密度，
\[
 L_\partial=-\frac{C S_d}{9 Z},\qquad
 \frac{D_\varepsilon-L_\partial\varepsilon^{3/2}}{\varepsilon^2}
   = b_*-a_*\chi(\sqrt\varepsilon)+o(1),\qquad
 a_*=\frac{25 S_d C_1}{162Z}>0 .
\]
`Radial.centre` 给出 \(b_*\)。取同一传输、源密度为常数的对照组 `flat`，记其归一化常数和二阶系数为 \(Z_0,B_0\)。若 \(I_w,I_0\) 分别表示振荡组与对照组三项相减后的内部贡献，则
\[
 b_*=\frac{ZI_w-Z_0 I_0+Z_0 B_0}{Z}.
\]
两组乘回各自的归一化常数后，边界迹相同，比较行误差对两组之差的贡献为 \(o(\varepsilon^2)\)。剩下的三项剖面对数在源坐标中的相对厚度为 \(2/3,1,4/9\)，平方后加权相减得 \(-25/162\)。正定理给出 `flat` 的展开，因此可以确定 `wave` 本身没有常数二阶系数。取 \(h_n=\exp(1-\exp(2\pi n+\theta))\)，沿 \(\varepsilon_n=h_n^2\) 可得 \(b_*-a_*\sin\theta\)。`Radial.wave_cluster` 证明全部有限子列极限恰为 \([b_*-a_*,b_*+a_*]\)；`Radial.lipschitz_obstruction` 排除任意两个常数的二项小余量展开，并保留大 \(O\) 界。

## 3. 原 Lipschitz 条件下的逐对判据

以下只用原稿定理 1.2 的假设。设 \(t>0\) 表示正则化参数，\(W=W_2^2(\mu,\nu)\)，\(D_t=S_t-W\)，\(q(t)=(D_t-L_\partial t^{3/2})/t^2\)。`lipschitz_cluster_interval` 证明
\[
 \{b:\exists\,t_k\to0^+,\ q(t_k)\to b\}
 =[\liminf_{t\downarrow0}q(t),\limsup_{t\downarrow0}q(t)].
\]
有界性来自原表面定理。对三个成本逐耦合比较得到 \(E_s\le E_t\le(t/s)E_s\)（\(0<s\le t\)），从而 \(q\) 在正半轴连续。中间值定理给出整个区间。用任何其他首项系数代替 \(L_\partial\)，均不再有有限子列极限。

### 从分区质量计算 \(J(t)\)

令 \(K=\overline U\cup\overline V\)，\(d_K=\operatorname{diam}K\)，\(N=\lceil t^{-4}\rceil\)。选一个只有有限多个取值的可测映射 \(P_t\)。对每个 \(x\in K\)，要求 \(P_t(x)\in K\) 且 \(|P_t(x)-x|\le t^3/(4N+1)\)。记映射的不同取值为 \(x_i\)，则 \(P_t^{-1}\{x_i\}\) 是一个分区单元，\(x_i\) 是对应的代表点。两侧概率均集中于 \(K\)，与 \(K\) 不相交的单元权重为零。`Grid.admissible_exists` 已证这样的分区族存在。各尺度可独立选择。记 \(c_{ij}=|x_i-x_j|^2\)。

取任意两列单元概率质量 \(p,r\)。从 \(v_j=0\) 开始，先更新所有 \(u_i\)，再更新所有 \(v_j\)，共做 \(N\) 轮：
\[
 u_i=-\log\sum_j r_j e^{v_j-c_{ij}/t},\qquad
 v_j=-\log\sum_i p_i e^{u_i-c_{ij}/t}.
\]
最后再按第一式更新一次 \(u\)，令 \(F_t(p,r)=t(\sum_i p_i u_i+\sum_j r_j v_j)\)。用 \(p_i=\mu(P_t^{-1}\{x_i\})\)、\(r_i=\nu(P_t^{-1}\{x_i\})\)，取
\[
 J(t)=F_t(p,r)-\tfrac12 F_t(p,p)-\tfrac12 F_t(r,r).
\]
`Grid.error` 对所有 \(t>0\) 给出
\[
  |J(t)-S_t|\le(16d_K^4+8d_K)t^3 .
\]
其中第一项控制有限次归一化的误差，第二项控制积分替换为有限和的误差。以上公式用精确实数和精确的单元质量。对浮点误差、从样本估计概率质量及取得这些质量所需的计算量，本证明没有给出界。

### 收敛判据与系数

取 \(s_n=(n+1)^{-1/4}\)，\(n=0,1,\dots\)。令
\[
 Z_n=\frac{J(s_n)-9J(s_n/4)+8J(s_n/16)}{120(s_n/16)^2},
 \qquad A_J(t)=\frac{J(4t)-J(t)}{7t^{3/2}} .
\]
`Grid.criterion` 和 `Grid.cauchy_iff` 证明
\[
\begin{aligned}
 D_t=a t^{3/2}+b t^2+o(t^2)
 &\iff A_J(s_n)\longrightarrow a\ \text{且}\ Z_n\longrightarrow b,\\
 \exists\, a,b\ \text{满足上述展开}
 &\iff (Z_n)\ \text{是柯西列}.
\end{aligned}
\]
判据对每个满足上述距离条件的分区族都成立。计算 \(Z_n\) 时，三个尺度对应的单项成本归一化轮数依次为 \(n+1,256(n+1),65536(n+1)\)。这些轮数没有计入每轮求和的计算量。尺度越小，允许的单元半径越小。

逆向推论的关键是令 \(r_n=(J(s_n)-W-L_\partial s_n^{3/2})/s_n^2\)，则 \(r_n=q(s_n)+O(s_n)\) 有界。令 \(j(n)=256n+255\)，有 \(15Z_n=32r_n-18r_{j(n)}+r_{j(j(n))}\)。若从第 \(m\) 项起 \(|Z_n-b|\le\eta\)，则 \(R_m=\sup_{n\ge m}|r_n-b|\) 满足 \(32R_m\le15\eta+19R_m\)。所以 \(Z_n\to b\) 强制 \(q(s_n)\to b\)。`sample_error_bound` 证明对任意 \(t>0\)，取 \(k=\lfloor t^{-4}\rfloor\) 有 \(|q(t)-q(s_k)|\le C_{\rm mesh}t^2\)，这就得到连续尺度的极限。

### 恢复不收敛时的二阶余项

令
\[
 W_J(t)=\frac{8J(t)-J(4t)}7,\qquad
 B_J(t)=\frac{J(t)-W_J(t^3)-A_J(t^3)t^{3/2}}{t^2}.
\]
`Grid.modulated_expansion` 给出
\[
 D_t=L_\partial t^{3/2}+B_J(t)t^2+O(t^3).
\]
这里 \(B_J(t)\) **随尺度变化**。三次误差界来自 \(B_J(t)=q(t)+O(t)\)，不能将它理解为某个常数二阶展开已有三次余项。`Grid.cluster` 给出 \(B_J(s_n)\) 的全部子列极限与 \(q\) 的连续尺度聚点区间完全一致。关于 \(Z_n\) 证明的是收敛等价。`Grid.geometric_limit` 证明在第 1 节的加强假设下 \(Z_n\to B_2\)；`Radial.wave_finite_sums` 证明在第 2 节反例上 \(Z_n\) 不满足柯西条件，\(B_J(s_n)\) 的聚点恰为 \([b_*-a_*,b_*+a_*]\)。

## 4. 关键证明和复核入口

| 事项 | 文件及声明 |
|---|---|
| 原假设全部聚点与取样 | [Cluster.lean](../Formalization/NonAffineSinkhorn/Cluster.lean)、[Sample.lean](../Formalization/NonAffineSinkhorn/Sample.lean)：`lipschitz_cluster_with_lead`、`lipschitz_singleton_iff`、`sample_cluster_iff` |
| 核积分与误差 | [BalanceGap.lean](../Formalization/NonAffineSinkhorn/BalanceGap.lean)、[RoundCount.lean](../Formalization/NonAffineSinkhorn/RoundCount.lean)、[AmbientIteration.lean](../Formalization/NonAffineSinkhorn/AmbientIteration.lean)：`Iteration.Box.certified_error`、`Iteration.Box.rate`、`raw_error` |
| 已知势和映射时的双尺度公式 | [TwoScale.lean](../Formalization/NonAffineSinkhorn/TwoScale.lean)、[FixedRatio.lean](../Formalization/NonAffineSinkhorn/FixedRatio.lean)：`two_scale_criterion`、`fixed_ratio_criterion` |
| 只输入两侧概率分布 | [ThreeScales.lean](../Formalization/NonAffineSinkhorn/ThreeScales.lean)、[Comparable.lean](../Formalization/NonAffineSinkhorn/Comparable.lean)、[Recovery.lean](../Formalization/NonAffineSinkhorn/Recovery.lean)：`Recovery.laws_criterion`、`Recovery.laws_cluster`、`Recovery.laws_cauchy` |
| 用分区质量作有限求和 | [GridSum.lean](../Formalization/NonAffineSinkhorn/GridSum.lean)、[Grid.lean](../Formalization/NonAffineSinkhorn/Grid.lean)、[FiniteSums.lean](../Formalization/NonAffineSinkhorn/FiniteSums.lean)：`Grid.error`、`Grid.criterion`、`Grid.cauchy_iff`、`Grid.cluster`、`Grid.geometric_limit`、`Radial.wave_finite_sums` |
| 正结果的全部参数、极限与小余量 | [Expansion.lean](../Formalization/NonAffineSinkhorn/Expansion.lean#L36)：`domain_limits`、`second_order_limit`、`nonaffine_expansion`；[审计类型](Audit.log#L2333) |
| 公式与有限性 | [Formula.lean](../Formalization/NonAffineSinkhorn/Formula.lean#L15)、[Geometric.lean](../Formalization/NonAffineSinkhorn/Geometric.lean#L15)、[Integrability.lean](../Formalization/NonAffineSinkhorn/Integrability.lean#L99)、[Reciprocity.lean](../Formalization/NonAffineSinkhorn/Reciprocity.lean#L74)：`secondCoefficient`、`coefficient_integrable`、`open_costs`、`open_cost_eq_lintegral` |
| 从熵成本到公共源坐标 | [Entropy.lean](../Formalization/NonAffineSinkhorn/Entropy.lean#L100) 的 `dual_gap`；[Transport.lean](../Formalization/NonAffineSinkhorn/Transport.lean#L26) 的 `cost_split`、`transport_cert`；[Extended.lean](../Formalization/NonAffineSinkhorn/Extended.lean#L27) 的 `all_cost`、`all_transport`；[DomainLaw.lean](../Formalization/NonAffineSinkhorn/DomainLaw.lean#L17) 的 `bias_eq_euclidean` |
| 对称与反对称修正 | [Repair.lean](../Formalization/NonAffineSinkhorn/Repair.lean#L28) 的 `fixRow` 利用对称性精确修复两个边缘。[Stream.lean](../Formalization/NonAffineSinkhorn/Stream.lean#L158) 的 `zero_margins` 和 [Mismatch.lean](../Formalization/NonAffineSinkhorn/Mismatch.lean#L116) 的 `correction_margins` 保证反对称修正的每行、每列积分均为零。[Approximation.lean](../Formalization/NonAffineSinkhorn/Approximation.lean#L191) 的 `Model.approximate_skew` 和 [Infimum.lean](../Formalization/NonAffineSinkhorn/Infimum.lean#L36) 的 `Frame.infimum_limit` 完成到真实下确界的估计。 |
| 内部项 | `Chart`、`Jacobian`、`Chord` 处理中点坐标；`Gaussian`、`Wick`、`Interior`、`FullContraction` 处理六阶矩和收缩。对称质量差贡献 \(\lVert A\rVert_G^2/32-\lVert\tau\rVert_G^2/64\)，反对称部分再减 \(\lVert A\rVert_G^2/96\)，三阶张量平方项的系数因此为 \(1/48\)。 |
| 边界项 | `Height`、`Stop`、`RowVariation`、`BoundaryJet` 处理零延拓的移动跳跃；`RowMoments`、`RowTrace`、`WallIntegral` 求出 `Cone.evaluate`；`Concentration`、`Area`、`LevelDivergence`、`NormalTrace`、`InvariantWall` 和 `SurfaceFormula` 把射线公式化为曲率及归一化面积积分。 |
| 非凸目标 | `ImageCost`、`ImageLayer` 在源坐标内计算目标自项；`TargetCurvature`、`TargetSurface` 和 `Geometric` 给出 `image_curvature`、`target_integral`、`target_fisher`、`target_wall`，还原到目标域。 |
| 首项消失 | [MatchedNormals.lean](../Formalization/NonAffineSinkhorn/MatchedNormals.lean#L62) 与 [Cancellation.lean](../Formalization/NonAffineSinkhorn/Cancellation.lean#L107)：`boundary_cancellation`、`second_eq_interior`、`matched_limit`。三种度量 \(I,M,M^2\) 的法向和二阶边界密度满足逐点相消关系。 |
| 约化与对称 | [Specializations.lean](../Formalization/NonAffineSinkhorn/Specializations.lean#L69) 的 `affine_formula`、`Interval.open_agreement`；[Reciprocity.lean](../Formalization/NonAffineSinkhorn/Reciprocity.lean#L106) 的 `coefficient_reciprocity`。通过相同成本两次展开的系数唯一性核对。 |
| 反例 | [Sharpness.lean](../Formalization/NonAffineSinkhorn/Sharpness.lean#L76)：`leading_value`、`amplitude_eq`、`wave_not_C1`、`lipschitz_obstruction`；[WaveAsymptotics.lean](../Formalization/NonAffineSinkhorn/WaveAsymptotics.lean#L94)：`wave_drift`、`wave_bound`、`wave_phase`、`wave_cluster`；[反例类型](Audit.log#L6735)、[极限集类型](Audit.log#L7902) |
| 判据与两类数据的实际类型 | [聚点区间](Audit.log#L1026)、[三次误差](Audit.log#L2429)、[光滑极限](Audit.log#L2454)、[有限和聚点](Audit.log#L2487)、[给定系数](Audit.log#L2505)、[存在性](Audit.log#L2524)、[振荡反例](Audit.log#L2542) |

中间引理 `Frame.infimum_limit` 等有局部条件，例如比较核的行误差界。这些条件在后续的 `Frame.chart_decay`、`Model.Defining.expansion` 等处证明。`lift_body`、`lift_gradient` 由开域假设构造辅助对象，`Model.has_frame` 构造标架。最终定理直接取原项目的开域、原始密度和传输数据。

## 5. 验证记录

在 `C:\AI4MATH` 使用 Lean **4.36.0**、`lake-manifest.json` 中的 Mathlib **`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`** 及已有 `Formalization.SinkhornBoundary` 证明。复用原项目已形式化的半线剖面及其常数、归一化面积与管状邻域、换元等结果；仿射和一维核对另用原项目相应的恒等式及区间估计。

```powershell
lake build +Formalization.NonAffineSinkhorn
lake env lean -j2 Audit/NonAffineSinkhorn.lean
lake env lean -j2 Audit/NonAffineSinkhornDirect.lean
lake env lean -j2 -M 8192 --run NonAffineSinkhorn/Replay.lean
```

* [本题入口构建](Build.log)成功，Lake 报告 **7,307 jobs**（含依赖与缓存）。全部 **158** 个子模块由本题入口导入。较第一版新增 23 个子模块、147 个显式定理；第一版 1,537 项检查的名称全部保留。
* [隔离重建](CleanBuild.log)只复用已固定版本的外部依赖，从空的项目编译目录开始，**294 个本地模块全部重新编译**，7,310 jobs，零警告。[源码摘要清单](Sources.sha256)包含独立工程的 `Formalization.lean`。这个只负责导入的文件比下述本题入口的 293 模块多一个，不引入新声明。[全局审计](CleanAudit.log)检查了 5,817 条常量记录，其中本题 3,283 条，其余 2,534 条来自实际用到的依赖。
* [专项审计源](../Audit/NonAffineSinkhorn.lean) 有 **1,737** 对同名、相邻的 `#check` 和 `#print axioms`，覆盖 1,246 个定理、465 个定义、9 个缩写、17 个结构。统计对象为显式命名声明，不计 Lean 自动生成的投影等。[输出](Audit.log)无报错或警告；1,734 项依赖允许的三项公理，`Recovery.shift_ge` 仅用 `propext`、`Quot.sound`，`Recovery.shift` 和 `Cubes.Idx` 无公理依赖。本题源码中六处局部 `set_option` 只提高 `maxHeartbeats`。
* [公开入口的直接核对](../Audit/NonAffineSinkhornDirect.lean)另有 **8** 对检查，[输出](Direct.log)只涉及上述三项公理。`DirectCheck.bias` 用全平方范数的非负积分和全部耦合重写目标。`DirectCheck.same_cost`、`DirectCheck.same_scales` 核对原成本与第 3 节的三个尺度。`DirectCheck.smooth` 和 `DirectCheck.test` 用这个目标重述正定理与存在性判据。`DirectCheck.ball k` 在每个 \(\mathbb R^{k+2}\) 上用同一非仿射映射、同一分区族对照两对概率律：常数源密度给出几何系数，振荡源密度使柯西条件失败。
* [重放程序](Replay.lean)从信任级别 0、只载入外部依赖的环境出发，读取项目模块的私有数据，按导入顺序调用 `Lean.Kernel.Environment.replay`。[重放记录](Replay.log)覆盖 **293** 个模块（含本题入口 159 个，所需 `SinkhornBoundary` 模块 134 个），共 5,817 条常量记录，其中 4,609 条为定理记录。21 条重名的自动生成定理另以临时新名重查证明体。在重放后的环境中从类型及证明体追踪传递依赖，共访问 71,683 个常量（含外部依赖），只遇到 `propext`、`Classical.choice`、`Quot.sound`。隔离重建后重跑全局审计、两份逐项检查和内核重放，均复现原输出。没有从零重放 Lean 或 Mathlib 本身。
* 第一版的 Windows 批量 `leanchecker` 异常见[历史复核](IndependentReview.md)。本版把 `RadialError`、`Divergence` 中会导致大规模定义展开的比较改成显式的公共坐标及标架等式，保留原定理陈述。完整重放采用上列 `Replay.lean` 命令。
* [官方 `leanchecker` 逐模块检查](Leanchecker.log) **292/292 通过**。用 `lake env python -B -X utf8 NonAffineSinkhorn/check_modules.py --jobs 3 --record` 为每个含声明的本地模块启动独立进程。158 个本题子模块和 134 个依赖模块的退出码均为 0。两个只导入其他文件的入口没有待查声明。这项检查耗时较长，和下文的一次复验命令分开运行；省略 `--record` 可保留原日志。

为避免 Windows PowerShell 重定向时改变字符编码，可在构建后用以下脚本复跑两条 Lean 审计命令并保存日志；不带参数时只核对源码清单、导入覆盖、审计配对、现有日志次序及公理集合。

```powershell
python -B -X utf8 NonAffineSinkhorn/check_audit.py --run
python -B -X utf8 NonAffineSinkhorn/check_audit.py
```

源码增减后用 `--generate` 重建审计命令清单；脚本会拒绝静默丢弃原有检查。脚本只做清单与输出检查，证明由 Lean 检查。

在解压的独立工程中，安装固定版本依赖后可用 `python -B -X utf8 NonAffineSinkhorn/reproduce.py` [一次复验](reproduce.py)。该命令先检查包内 SHA-256 摘要，再执行构建、全局审计、两份逐项检查和内核重放，核对本机新输出与随包原始记录。`Audit/results.txt` 与 `Audit/replay.txt` 保存本机结果。首次下载依赖可在工程根目录执行 `lake exe cache get`。

## 6. 结论边界

* 第 3 节给出了整个原数据类上的序列判据。哪些局部正则性条件最弱、能否仅凭边界迹和有限阶导数判断，仍未确定。每一项有限求和与整个序列的收敛性判断有不同的计算要求。
* 与[原稿仿射命题](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L607)的系数核对限于双方共同假设，尤其保留凸源。这里没有用一般定理推出非凸仿射源域情形或 \(O(\varepsilon^{5/2})\) 精度。与[一维定理](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L116)核对时明确要求同一对概率测度的区间和分位数表示。交换源、目标两侧的系数一致性要求正、反向各自满足正定理的假设。
* 第一版正、反定理的[独立复核](IndependentReview.md)与[第二版新增结果的独立复核](IndependentReview-v2.md)均为工作区内的模型复查。第二版复核第 1 节所列的三处英文说明已修改：[§14](Derivation.md#L865)明确 \(J\) 近似扣除 \(W_2^2\) 前的 \(S_t\)，可用 `Iteration.raw` 或 `Grid.sums`；另补全了三个前置定理的命名空间并修正尾上确界的表述。复核后没有改动 Lean 证明。没有进行期刊同行评审或优先权认定。原稿、根配置及其他课题的证明未改动。
