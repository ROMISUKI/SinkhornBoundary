# 非仿射 Sinkhorn 偏差二阶项：第二版独立复核

**结论：在本次核查范围内通过。未发现改变数学结论、削弱原题假设覆盖或破坏证明可信性的错误。** 复核了 23 个新增模块、改写的 `RadialError` 和 `Divergence`、[公开入口](../Formalization/NonAffineSinkhorn.lean)、[英文推导 §§11–14](Derivation.md#L711)、[中文说明 §3](Progress.md#L91) 及两份独立于库的验证文件。下文区分本次实际运行的检查和随包记录。

对[原稿问题 (i)](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L990)，原表面定理的条件允许归一化二阶余项振荡。对每一对符合条件的数据，**常数二阶系数存在当且仅当 \(Z_n\) 为柯西列**，存在时等于其极限。该结论对任一合格分区族成立。要恢复不收敛时的全部聚点，用的是另一列 \(B_J(s_n)\)。每项只需有限和与精确实数运算；判定整个序列是否收敛仍涉及无限多个尺度。光滑情形另有几何积分公式。

## 1. 需改处与严重性

无阻断项或重大项。以下三处均在英文说明，前两处涉及读者如何套用或定位结果，第三处为语法。未发现需要改动 Lean 声明、两份验证程序或当前中文 §3 的问题。

1. **轻微，明确 §14 中 \(J\) 的来源。** [§14 首段](Derivation.md#L865) 的 “including either construction in §§12–13” 建议直接写 “In particular, one may take `Iteration.raw` from §12 or `Grid.sums` from §13.” [§12 末](Derivation.md#L824) 还介绍了 `kernelBias`；它逼近 \(D(t)=S_t-W\)，而 [Recovery.Accurate](../Formalization/NonAffineSinkhorn/Recovery.lean#L17) 要求逼近 \(S_t\)。当 \(W>0\) 时，直接把它代入该段的 \(r\) 会多出 \(-W/t^2\)，尾部有界性失效。常数在 \(Z_n\) 中相消，容易掩盖这一差别。现有形式化调用正确。
2. **轻微，补全三个前置定理的命名空间。** 按[文首约定](Derivation.md#L10)检索，[§11](Derivation.md#L719) 的 `surface_expansion`、[§12](Derivation.md#L815) 的 `embedding_cost` 和[同节](Derivation.md#L825)的 `GradientMap.reduction` 需要分别写作 `SinkhornBoundary.surface_expansion`、`SinkhornBoundary.embedding_cost`、`SinkhornBoundary.GradientMap.reduction`。这三个全名均已从公开入口实际 `#check`。
3. **轻微，修复尾上确界句子的衔接。** [§14 逆推段](Derivation.md#L880) 的 “gives a finite supremum … satisfies” 缺少连接词。将 \(R_m=\sup_{n\ge m}|r_n-b|\) 后的 “satisfies” 改为 “, which satisfies” 即可。下文的不等式正确。

已按当前文字复查两处易误读的范围：[§14](Derivation.md#L909) 已明确严格递增的是**子列下标**；[中文 §3](Progress.md#L135) 已将三个轮数限定于计算 \(Z_n\)，并把随尺度缩小的量写为允许的单元半径。分区之间没有嵌套或单元数单调的要求。

## 2. 从原稿到实际成本

**对象与归一化。** 按[原稿第 89–114 行](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L89)，下文 \(t=\varepsilon>0,\ h=\sqrt t,\ W=W_2^2(\mu,\nu)\)。[Coupling、objective、transportCost](../Formalization/SinkhornBoundary/Transport.lean#L26) 遍历所有具有指定边缘的概率耦合，代价为[全平方距离](../Formalization/SinkhornBoundary/PushCost.lean#L111)，熵的参考测度为 \(\mu\otimes\nu\)。[euclideanBias](../Formalization/SinkhornBoundary/PushCost.lean#L118) 逐项取实值，计算交叉成本减两自成本各一半再减 \(W\)；[euclideanSinkhorn](../Formalization/SinkhornBoundary/SurfaceLaw.lean#L87) 停在减 \(W\) 之前。`#print` 展开与此相符。

- [law](../Formalization/SinkhornBoundary/Plan.lean#L19) 对开域限制体积后加权。[open_costs 和 open_cost_eq_lintegral](../Formalization/NonAffineSinkhorn/Reciprocity.lean#L74) 由有界支撑证明每个耦合的平方距离可积，乘积耦合保证下确界有限。故实积分转非负积分及下确界转实数均有依据；两个自项可分别取同一边缘。
- 查了 Mathlib `InformationTheory/KullbackLeibler/Basic.lean:55–58` 的 `klDiv`。两测度均为概率时总质量修正为零。非绝对连续或对数似然比不可积时返回无穷；在绝对连续情形，负部由 \(z\log z\ge-1/e\) 控制。[all_cost、all_transport](../Formalization/NonAffineSinkhorn/Extended.lean#L27) 和 [Iteration.Box.cost_eq](../Formalization/NonAffineSinkhorn/BalanceGap.lean#L75) 分开处理正参数的无穷熵计划及零参数的无正则成本。没有把 `∞.toReal` 当作有效的零成本候选。`euclideanCost_zero` 在 \(t=0\) 保留奇异耦合。
- 核对了[高斯核](../Formalization/SinkhornBoundary/Gaussian.lean#L22)、[半线方程与唯一性](../Formalization/SinkhornBoundary/Profile.lean#L95)、[对数矩](../Formalization/SinkhornBoundary/Decay.lean#L270) 和[严格下界](../Formalization/SinkhornBoundary/Moments.lean#L191)。\(G(r)=e^{-r^2}/\sqrt\pi\)，\(C,C_1\) 分别为零阶、一阶对数矩。面积用[欧氏归一化 Hausdorff 测度](../Formalization/SinkhornBoundary/SurfaceMeasure.lean#L103)。

**假设。** 对照[原稿第 150–159 行](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L150)，[DomainDensity](../Formalization/SinkhornBoundary/Jacobian.lean#L54) 给出有界开域、闭域上的连续性与严格正性、质量一；[RegularBoundary](../Formalization/SinkhornBoundary/InteriorBall.lean#L25) 给出局部 \(C^2\) 正侧定义函数与非零微分。[GradientMap](../Formalization/SinkhornBoundary/Bregman.lean#L55) 包含源域凸性、闭域内的梯度及导数、椭圆界与 \(M=DT\) 的 Lipschitz 界。最终原正则性定理另取两侧密度的闭域 Lipschitz 界、两边界正则、\(T(U)=V\) 和推前等式。没有附加目标凸性、密度一阶导数、已知二阶展开或预先选好的最优缩放。有限维非平凡实内积空间覆盖每个 \(d\ge2\)。

使用 [surface_expansion](../Formalization/SinkhornBoundary/SurfaceLaw.lean#L68) 的第一分量得到
\[
 a=L_\partial=-C\int_{\partial U} f(1+\|M^{-1}n\|-2\sqrt{n\cdot M^{-1}n})\,dS,\qquad
 q(t)=\frac{S_t-W-at^{3/2}}{t^2}=O(1).
\]
这一步只给有界性。正、反两类特化所需的极限信息另有证明，见第 4 节。

## 3. 新结果的逐段复算

### 3.1 聚点区间与固定取样

[ClusterCost](../Formalization/NonAffineSinkhorn/ClusterCost.lean#L15) 先对每个扩展非负目标比较，再取下确界。对任一单项成本 \(F\)，\(0<s\le t\) 时
\(F(s)\le F(t)\le(t/s)F(s)\)。两个方向的比较给出正半轴连续性，有限性允许转实数。[ClusterInterval](../Formalization/NonAffineSinkhorn/ClusterInterval.lean#L14) 以有界性取得上下极限的聚点，在每个 \((0,\delta)\) 内用介值定理补齐中间值。[Cluster](../Formalization/NonAffineSinkhorn/Cluster.lean#L54) 因而得到非空紧区间和退化为单点的充要条件。首项系数改成 \(a'\ne a\) 会多出 \((a-a')/\sqrt t\)，连有限子列极限也不存在。

取 \(s_n=(n+1)^{-1/4}\)，\(k=\lfloor t^{-4}\rfloor\)，\(s=s_k\)。[SampleScale](../Formalization/NonAffineSinkhorn/SampleScale.lean#L46) 中的 \(k+1\) 保证 \(0<s\le\min(t,1)\) 且 \(1\le(t/s)^2\le1+t^4\)，在 \(t^{-4}\) 为整数时同样成立。于是
\[
 0\le F(s)/s^2-F(t)/t^2
 \le ((t/s)^2-1)F(s)/t^2\le F(1)t^2 .
\]
对常数 \(W\) 和幂 \(t^{3/2}\) 也可逐项估计。[SampleBound](../Formalization/NonAffineSinkhorn/SampleBound.lean#L67) 的常数正是交叉成本在 1 的值、两自成本在 1 的值各一半、\(W\) 和 \(|a|\) 之和。故对所有 \(t>0\)，\(|q(s_k)-q(t)|\le C_{\rm mesh}t^2\)。此处无需假定 \(q\) 已有极限或一致连续。[Sample](../Formalization/NonAffineSinkhorn/Sample.lean#L19) 先证取整下标趋于无穷，再抽严格递增子列，避免误把取整本身当成严格单调。完整右极限和所有有限聚点均得以保留。

### 3.2 从归一化到真实下确界

按 [Iterate](../Formalization/NonAffineSinkhorn/Iterate.lean#L21)，在公共紧度量空间上取 Borel 概率 \(\lambda\)、连续代价 \(0\le c\le A\)，令 \(R=A/t\)，\(F\) 为两边缘均为 \(\lambda\) 的正则成本。从零列势开始，每轮先行后列，打分再做一次行归一化。记行归一化核为 \(P\)，列质量为 \(r\)，列缺陷为 \(d=\int|1-r|\,d\lambda\)，分数为 \(\sigma(v)\)。

1. [ProgressBound](../Formalization/NonAffineSinkhorn/ProgressBound.lean#L32) 在标量不等式中代入 \(\log r,d/2\)，由 \(\int r=1\) 及下一次行更新不减分，得 \(d^2\le4(\sigma(v^+)-\sigma(v))\)。切平面上界为 \(\int(w-v)(1-r)\)；减去一个常数，两个势的振幅各至多 \(R\) 时上界为 \(2Rd\)。
2. [dual_gap](../Formalization/NonAffineSinkhorn/Entropy.lean#L100) 给出 \(\sigma(v)\le F/t\)。固定 \(t\)，连续势分数集非空且有上界；取足够接近上确界的势，由增益界得到任意小的缺陷。[BalanceGap](../Formalization/NonAffineSinkhorn/BalanceGap.lean#L121) 构造 \(Q=P/r\)，列已归一；令 \(e(x)=1-\int Q(x,y)\,d\lambda(y)\)，则 \(\int e=0\)。由 \(e^{-2R}\le Q\le e^{2R}\) 及 \(|e(x)|\le e^{2R}d\)，可令 \(|e|\le\delta<e^{-2R}\)。\(Q+e(x)\) 为正且两边缘精确，熵间隙至多 \(e(x)^2/Q\le\delta\)。[sandwich](../Formalization/NonAffineSinkhorn/Plans.lean#L81) 和下一次行更新给出上界，再用切平面估计。这里不需要假设最优势存在。
3. [RoundCount](../Formalization/NonAffineSinkhorn/RoundCount.lean#L46) 遂得 \(0\le x_n=F/t-\sigma(v_n)\le2Rd_n\)，所以 \(x_n^2\le16R^2(x_n-x_{n+1})\)。归纳给出 \(nx_n\le16R^2\)，含 \(R=0\)。取 \(N=\lceil t^{-4}\rceil\)，单项误差在 \([0,16A^2t^3]\)。上一步的指数常数只用于固定 \(t\) 下构造可行耦合。

**两个不同的近似对象。** [AmbientIteration](../Formalization/NonAffineSinkhorn/AmbientIteration.lean#L53) 用两个可测嵌入把迭代拉回公共源，结合 [embedding_cost](../Formalization/SinkhornBoundary/PushCost.lean#L89) 对推前、逆向提升和熵的处理，保留全部耦合。设 \(K=\overline U\cup\overline V,\ d_K=\operatorname{diam}K\)。三项误差均在同一个单侧区间，交叉误差与两个自误差的平均相减，得 \(|S_t-\texttt{Iteration.raw}(t)|\le16d_K^4t^3\)。计算公式只用两边缘，嵌入和映射用于证明。

已知势与映射时，[GradientMap.reduction](../Formalization/SinkhornBoundary/Pullback.lean#L57) 先去掉 \(W\)，有向代价为两倍 Bregman 差，至多 \(L\operatorname{diam}(\overline U)^2\)。[KernelCriterion](../Formalization/NonAffineSinkhorn/KernelCriterion.lean#L51) 的 `kernel_error` 控制 \(D-\texttt{kernelBias}\)。写 \(J_D=\texttt{kernelBias}\)，\(r_D=(J_D-at^{3/2})/t^2=q+O(t)\)，则
\[
 \frac{t^3J_D(t)-J_D(t^3)}{t^5}=r_D(t)-tr_D(t^3),\qquad
 \frac{J_D(4t)-8J_D(t)}{8t^2}=2r_D(4t)-r_D(t).
\]
[TwoScale](../Formalization/NonAffineSinkhorn/TwoScale.lean#L48) 第一式与 \(q(t)\) 相差 \(O(t)\)；[FixedRatio](../Formalization/NonAffineSinkhorn/FixedRatio.lean#L13) 第二式的收敛逆推在 \(t/4\) 处取值，对有界尾部取上确界。二者的假设均已在原数据类下落实。

### 3.3 有限求和与任意分区

[GridPartition](../Formalization/NonAffineSinkhorn/GridPartition.lean#L41) 与 [FiniteSums](../Formalization/NonAffineSinkhorn/FiniteSums.lean#L18) 先用紧性取得有限球覆盖，逐球作可测选择，再跨尺度选择。仅在 \(K\) 上要求 \(P_t(x)\in K\) 及位移不超过 \(\rho=t^3/(4N+1)\)。同尺度三项共用 \(P_t\)；不同尺度可独立选。全空间简单函数在 \(K\) 外的额外取值若无原像落在 \(K\)，两侧权重均为零。

[GridSum](../Formalization/NonAffineSinkhorn/GridSum.lean#L13) 逐纤维证明加权和等于 \(\int k(P_t x)\,d\lambda(x)\)。权重为各自边缘的精确单元质量。行积分用 \(\nu\)，列积分用 \(\mu\)，列更新转置成本；最后以新行势和末列势打分。零权重允许存在，权重总和为 1 且指数严格正，取对数有依据。

距离变动至多 \(2\rho\)，两距离之和至多 \(2d_K\)，故平方成本误差 \(\delta\le4d_K\rho\)。[GridStep](../Formalization/NonAffineSinkhorn/GridStep.lean#L60) 每次归一化将势误差上界增加至多 \(\delta/t\)。[Grid](../Formalization/NonAffineSinkhorn/Grid.lean#L40) 中末列和新行的系数分别为 \(2N,2N+1\)，乘回 \(t\) 后单项误差至多 \((4N+1)\delta\)。这次误差为双侧，去偏时用绝对权重和 2。由此核得 [Grid.error](../Formalization/NonAffineSinkhorn/FiniteSums.lean#L40)：
\[
 \forall t>0,\qquad |S_t-J(t)|\le(16d_K^4+8d_K)t^3,\qquad J=\texttt{Grid.sums}.
\]
实际定义中，`Grid.sums` 经 `Grid.raw`、`Grid.value` 到有限加权和及迭代。行列势由更新式产生，无需输入 \(W\)、传输下确界、\(T\)、\(\Phi\) 或边界积分。构造合格分区、获得精确质量、控制舍入或抽样误差的工作量不包含在轮数界内。

### 3.4 三尺度消元及逆向蕴含

令 \(r(t)=(J(t)-W-at^{3/2})/t^2\)。由上界得 \(r=q+O(t)\)，故其取样尾部有界。[Comparable](../Formalization/NonAffineSinkhorn/Comparable.lean#L19) 中 \(j(n)=256n+255\) 使 \(s_{j(n)}=s_n/4\)。以 \(s_n/16\) 为单位，三个尺度是 \(16,4,1\)。权重 \(1,-9,8\) 对常数、\(3/2\) 次幂、平方的加权和分别为 \(0,0,120\)。独立用有理数复算得
\[
 Z_n=\frac{J(s_n)-9J(s_n/4)+8J(s_n/16)}{120(s_n/16)^2},
 \qquad 15Z_n=32r_n-18r_{j(n)}+r_{j(j(n))}.
\]
若 \(n\ge m\) 时 \(|Z_n-b|\le\eta\)，取足够大的 \(m\)，令 \(R_m=\sup_{n\ge m}|r_n-b|<\infty\)。两个移位仍在此尾部，[difference_iff](../Formalization/NonAffineSinkhorn/Comparable.lean#L61) 的不等式给出 \(32R_m\le15\eta+19R_m\)，即 \(R_m\le15\eta/13\)。因此 \(Z_n\to b\) 强制 \(q(s_n)\to b\)，再由第 3.1 节回到完整右极限。反向由线性组合直接得到。此处确实使用原表面定理提供的有界性。

[ThreeScales](../Formalization/NonAffineSinkhorn/ThreeScales.lean#L16) 定义 \(W_J(t)=(8J(t)-J(4t))/7\)、\(A_J(t)=(J(4t)-J(t))/(7t^{3/2})\)，分别得到 \(W_J-W=O(t^2)\)、\(A_J-a=O(\sqrt t)\)。将它们代入 \(B_J(t)=(J(t)-W_J(t^3)-A_J(t^3)t^{3/2})/t^2\)，有
\[
 B_J(t)=r(t)+\frac t7\left[(1-8t^3)r(t^3)+16(t^3-1)r(4t^3)\right]=q(t)+O(t).
\]
据此核对 [Recovery](../Formalization/NonAffineSinkhorn/Recovery.lean#L80) 及 [Grid 的最终定理](../Formalization/NonAffineSinkhorn/FiniteSums.lean#L72)：

- 给定 \(a',b\) 时须同时有 \(A_J(s_n)\to a'\) 和 \(Z_n\to b\)；只问是否存在一对系数时，首项已被强制确定，实数完备性使 \(Z_n\) 的柯西条件足够。`Accurate` 在公开结论中由 `Grid.accurate` 或 `raw_accurate` 证明。
- `Grid.cluster` 恢复整个聚点区间，包括端点。`Grid.modulated_expansion` 的 \(O(t^3)\) 余项对应**随尺度变化**的 \(B_J(t)\)。没有由此推出常数系数时也有三次余项，或 \(Z_n\) 在振荡时保留同一聚点集。
- \(n+1,256(n+1),65536(n+1)\) 是计算 \(Z_n\) 的三个尺度上每项成本的完整轮数。\(A_J(s_n)\) 另用 \(4s_n\)；\(B_J(s_n)\) 用 \(s_n,s_n^3,4s_n^3\)。后两种计算不能直接套用该三元组。

## 4. 两个改写模块和正反特化

- [RadialError.shared_deficit](../Formalization/NonAffineSinkhorn/RadialError.lean#L78) 由坐标点、域、剖面、深度、映射和标架两场相同推出 `mid`、`region`、`height` 相同，再用 [Frame.deficit_eq](../Formalization/NonAffineSinkhorn/Height.lean#L124) 消去密度。结论不要求两概率律相等。[Divergence.cross_fields](../Formalization/NonAffineSinkhorn/Divergence.lean#L75) 所用的公共标架确由 [crossFrame](../Formalization/NonAffineSinkhorn/BallModels.lean#L109) 显式沿用 `flat` 的两场；`target_same` 在两侧相同的 `onBody E x` 处比较。乘回各自归一化常数后，原始密度差受深度控制；[compare_limit](../Formalization/NonAffineSinkhorn/RadialError.lean#L128) 用 \(z e^{-cz}\) 的有界性与逐点消失处理边界层。两个改写文件保留的 24 个显式声明与旧日志的打印类型一致。
- [光滑特化](../Formalization/NonAffineSinkhorn/RecoveryCases.lean#L18) 直接用 [nonaffine_expansion 与 second_order_limit](../Formalization/NonAffineSinkhorn/Expansion.lean#L76)。额外条件是源密度在闭域 `ContDiffOn` 一阶和势的 `ExtendsPotential` 三阶延拓。[secondCoefficient](../Formalization/NonAffineSinkhorn/Formula.lean#L79) 为 Hessian 交叉项减两欧氏自项各半。体积项 \(1/16,1/48,-1/64\) 和边界项 \(-2C_1,1/8-2C_1\) 与[式 (1)–(2)](Derivation.md#L64) 相符。`Grid.geometric_limit` 将此系数转到 \(Z_n\)。
- [反例特化](../Formalization/NonAffineSinkhorn/RecoveryCases.lean#L50) 调用 `wave_bound`、`no_expansion`、`wave_cluster`。核对[多项式梯度](../Formalization/NonAffineSinkhorn/PolynomialMap.lean#L13) 在球面的法向伸长为 \(9/4\)，表面括号 \(1+4/9-2(2/3)=1/9\)。三厚度权重 \((2/3)^2-1/2-(4/9)^2/2=-25/162\)，故[振幅](../Formalization/NonAffineSinkhorn/Sharpness.lean#L95)为 \(25|\partial U|C_1/(162Z_{\rm wave})>0\)。[wave_drift 与 wave_cluster](../Formalization/NonAffineSinkhorn/WaveAsymptotics.lean#L94) 给出指定振荡组的整个区间。[wave_finite_sums](../Formalization/NonAffineSinkhorn/FiniteSums.lean#L118) 对任一合格分区族同时推出 \(Z_n\) 非柯西和 \(B_J(s_n)\) 的精确聚点区间。

对实际证明项追踪依赖：通用 `Grid.criterion`、`Grid.cauchy_iff` 到达原 `surface_expansion`、`sample_tendsto_iff`、`difference_iff` 和真实下确界的误差证明；`Grid.cluster` 走 `second_bound` 与 `sample_cluster_iff`。通用判据无须光滑展开或反例；正反特化分别接入既有分析结论，未见循环。

## 5. 两份验证文件的陈述及范围

### 5.1 公开入口验算：独立运行通过

[NonAffineSinkhornDirect.lean](../Audit/NonAffineSinkhornDirect.lean#L1) 只导入公开入口。实跑退出码 0，无警告；[8 对同名检查](../Audit/NonAffineSinkhornDirect.lean#L129) 均返回允许的三项公理，输出与 [Direct.log](Direct.log) 在规范换行及去除首尾空白后相同。共 **3 个定义、5 个定理**，另计于库内 1,737 项之外，入口无反向导入。

| 声明 | 实际验算的内容和量词 |
|---|---|
| [cost、bias、statistic](../Audit/NonAffineSinkhornDirect.lean#L19) | 直接用全平方范数的非负积分、全部耦合、乘积参考 KL 和无熵下确界；直接写入 \(s,s/4,s/16\)。 |
| [same_cost、same_scales](../Audit/NonAffineSinkhornDirect.lean#L34) | 在两项 `DomainDensity` 下证明目标函数相等；对任意 \(J\) 证明三尺度函数相等。 |
| [smooth](../Audit/NonAffineSinkhornDirect.lean#L53) | 对直接定义的偏差展开，显式列出交叉和两个自项，保留加强假设。 |
| [test](../Audit/NonAffineSinkhornDirect.lean#L65) | 原条件下，存在常数二项展开等价于**存在**合格分区族使统计量为柯西列。正向先构造族；逆向把见证代入 `Grid.cauchy_iff`。库定理本身适用于每个合格族。 |
| [ball](../Audit/NonAffineSinkhornDirect.lean#L85) | 每个 \(k\in\mathbb N\) 取 \(\mathbb R^{k+2}\) 的同一开单位球、同一 `Radial.T`，明确排除闭球上的仿射表示，验证两条推前等式。`flat` 有指定系数的展开，`wave` 排除任意 \(a,b\)。一个存在量词下的同一 \(P\) 同时见证前者统计量收敛到 `controlB`、后者非柯西。\(P\) 可依维数而变，两组单元质量各取自己的概率律。 |

这些是对库接口、代价写法和实例化的验算，复用了库内证明。`ball` 的结论未逐项复述全部正则性及聚点区间；相应证据见 [lipschitz_obstruction](../Formalization/NonAffineSinkhorn/Sharpness.lean#L121)、`Grid.geometric_limit` 与 `Radial.wave_finite_sums`。

### 5.2 增强重放程序：源码检查、类型检查和独立计数

本次对 [Replay.lean](Replay.lean) 运行普通 Lean 类型检查，退出码 0，无警告。另在已导入入口的环境独立遍历常量并核对[随包重放记录](Replay.log#L316)。**未再执行 `--run` 全量重放。**

1. [加载与基底](Replay.lean#L35)：由入口沿 `Formalization` 前缀构造依赖顺序，读取模块各数据分片，取完整私有记录。基底只导入外部依赖，检查信任级为 0 且无项目模块。逐批验证常量名清单，拒绝项目内 `unsafe`、`partial`、自加公理、同批重名和不相容冲突。
2. [重名处理](Replay.lean#L85)：Lean 4.36.0 的 `Lean/Replay.lean:84–97` 对已有同名、同型、同层级参数、同 `all` 的定理可提前返回。增强版把再次出现的证明体保留，换用查过未占用的临时名并重设 `all`，在临时内核环境中单独重放，确认新定理出现，后续仍使用原环境。独立比对发现 **19 个重名名称、21 条额外记录**，均为生成的定理；这些记录的类型、层级参数、`all` 及证明体按 Lean `==` 比较均相同。日志重查名称及其出现次数吻合。
3. [依赖遍历](Replay.lean#L17)：根为项目声明名，并[加入重名证明直接用到的常量](Replay.lean#L109)，避免只遍历最终保留的那份证明。`getUsedConstantsAsSet` 读取类型与值（含不透明值）并处理归纳相关声明。程序另核对八个关键定理存在。独立检查先核过重名证明相同，再从导入环境中按名称去重的 **5,796 个项目常量** 出发，用 `Expr.getUsedConstants` 读取类型与值中的引用，并补入归纳类型的构造子等依赖。实得 **71,683 个可达常量**，只遇到 `propext`、`Classical.choice`、`Quot.sound`，与日志一致。这个数量包含外部依赖，不能解读为重放了 71,683 个证明。
4. **边界**：重放对象为本题入口的本地导入闭包；外部 Lean、Mathlib 等构成基底，`DirectCheck` 和重放程序本身均在闭包之外。信任级检查、遍历公理、重新编译源码、内核重放各自回答不同问题。

## 6. 实际检查清单、命令与限制

**版本和覆盖。** Lean 4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`），[Mathlib 固定版本](../lake-manifest.json#L8) `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。先从源码独立生成导入图和声明表，再与 Lean 实际模块数据、审计源和现有记录对照。主入口直接公开导入 `Cancellation`、`FiniteSums`、`FixedRatio`、`Reciprocity`、`Sharpness`、`Specializations`。源码与导入对象间的 428 条本地模块边完全一致，无环，覆盖目录内 158 个子模块。加入口及所需的 134 个原项目模块，共 293 个。与 [Sources.sha256](Sources.sha256) 中这 293 份源码逐一相符；[隔离构建](CleanBuild.log#L293) 的第 294 个文件是独立工程外层的 `Formalization.lean`。

| 核查项 | 本次所得 |
|---|---|
| 23 个新增模块 | 144 个显式定理、52 个定义、1 个结构，共 197 项。 |
| 两个改写模块 | 19 个显式定理、8 个定义，共 27 项。相对旧清单新增 `Radial.shared_deficit`、`Radial.frame_fields`、`Radial.cross_fields`；故本轮净增 147 个定理、200 项。 |
| 独立 Lean 检查 | 上述 224 项加 86 个关键依赖，逐名 `#check` 与 `#print axioms`；另 `#print` 27 个定义或结构，并为 6 个外部测试定理做同样的成对检查。316 对中 314 对列出三项公理，`Recovery.shift` 无公理，`Recovery.shift_ge` 只用 `propext`、`Quot.sound`。无报错或警告。 |
| 源码与对象 | 25 个重点文件及入口逐个编译到外部目录，全部成功。读取新旧 `.olean`、`.server`、`.private`，按完整数据的导入表和逐名 `ConstantInfo` 比较，322 条记录（含 256 条定理记录）全部一致。对象原始字节有差异，未把文件逐字节相等作为判断依据。 |
| 入口闭包 | 5,817 条记录，其中本题 3,283 条、原项目依赖 2,534 条；定理记录 4,609 条，含自动生成项。逐模块数量与 [Replay.log](Replay.log) 相同。另查 4,585 个项目直接引用的外部常量的公理摘要，结果与第 5.2 节的独立遍历一致。 |
| 随包专项审计 | 独立统计源码为 1,246 个定理、465 个定义、9 个缩写、17 个结构。[审计源](../Audit/NonAffineSinkhorn.lean) 与[输出](Audit.log)的 1,737 项名称、顺序吻合；[旧记录](Audit-v1.log) 的 1,537 个名称均保留，打印类型在规范空白后一致。独立检查与库审计重合的 270 项，在统一命名空间前缀及空白后打印类型一致。 |

6 个外部测试分别证明：三尺度式的字面等式；用 `euclideanSinkhorn − W` 重述存在一个合格族的充要条件；任意两合格族的给定系数测试等价；二维球振荡例确实有合格族且统计量非柯西；两边缘相同时 `Recovery.sequence` 恒零；此时任何重取下标都不能使数值严格递增。后两项专门检验“严格递增”修饰的对象。

对上述 293 份证明源码去注释扫描，未见 `sorry`、`admit`、`sorryAx`、自加 `axiom` 或 `native_decide`；项目常量及实际依赖检查也未发现禁用项。本题库源码中六处局部 `set_option` 均只提高 `maxHeartbeats`。复核时按模块名排序，对每行 `模块名 空格 源文件原始字节的SHA256 LF` 拼接后再取 SHA-256，所得为 `f989f70f86ad7c6b6374dcd675ec96d144d4f2ff7d87b921e0bed4a7015f79e9`。

**实际命令。** 在工程根目录运行，Lean 检查进程均限制为两线程。下列 `$T` 代指工作区外的临时目录，几个 Python 文件仅供本次复核使用。`recheck.py` 在 `lake env` 内串行调用 `lean -j2 -M 4096 -o <外部对象路径> <相对源码路径>`；`consumer.py compare` 用 `lean --run` 读取新旧模块数据并比较。

```powershell
$env:LEAN_NUM_THREADS = '2'
lean --version
python -B -X utf8 "$T/probe.py" run
python -B -X utf8 "$T/probe.py" parse
python -B -X utf8 "$T/recheck.py" 0 4
python -B -X utf8 "$T/recheck.py" 4 26
python -B -X utf8 "$T/consumer.py" compare
lake env lean -j2 -M 4096 "$T/Closure.lean"
lake env lean -j2 -M 4096 Audit/NonAffineSinkhornDirect.lean
lake env lean -j2 -M 4096 NonAffineSinkhorn/Replay.lean
```

其中 `probe.py run` 实际调用 `lake env lean -j2 -M 4096 "$T/V2.lean"`，文件只导入公开入口。已有编译产物时，可在包内直接运行上面最后两条，并用以下简短命令复查关键类型及公理；同一组输入已通过 `--stdin` 跑通：

```powershell
$env:LEAN_NUM_THREADS = '2'
$names = @(
  'SinkhornBoundary.euclideanBias', 'SinkhornBoundary.surface_expansion',
  'NonAffineSinkhorn.sample_cluster_iff', 'NonAffineSinkhorn.Iteration.Box.certified_error',
  'NonAffineSinkhorn.Grid.error', 'NonAffineSinkhorn.Grid.criterion',
  'NonAffineSinkhorn.Grid.cauchy_iff', 'NonAffineSinkhorn.Grid.cluster',
  'NonAffineSinkhorn.Radial.wave_finite_sums'
)
@('import Formalization.NonAffineSinkhorn'; foreach ($n in $names) {
  "#check $n"; "#print axioms $n"
}) | lake env lean -j2 -M 4096 --stdin
```

**未覆盖范围。** 这是对该证明包本轮工作的模型独立复核。未执行整库构建、隔离重建、全量 `leanchecker`，也未代替原会话重跑 1,737 项专项审计或 `Replay.lean --run`。相关构建、审计、重放完成状态来自[随包记录](Progress.md#L175)。本次逐文件编译复用已有依赖；历史分析模块按本轮所需定义、类型、关键证明和依赖链核查，未逐行重新推导全部几何展开或验证外部库自身。没有评估最弱正则性、数值计算复杂度、文献优先权或原稿其余开放问题。
