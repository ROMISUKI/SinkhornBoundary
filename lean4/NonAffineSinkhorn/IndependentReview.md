# 非仿射 Sinkhorn 偏差的二阶系数：独立复审

> **第一版历史报告。** 本文的行号、审计数字和未核范围对应第一版，审计链接保留第一版输出。原报告指出的两处文字问题已在英文推导第 7 节修改。新增的 Lipschitz 逐对判据、有限和与完整重放见[第二版复核](IndependentReview-v2.md)及[当前验收记录](Progress.md#5-验证记录)。

**结论：通过，须保留正反两项结论各自的假设。** 在原稿定理 1.2 的整个数据类上，常数二阶系数一般不存在。项目给出了每个 $d\ge 2$ 都适用的明确反例。在源密度闭域 $C^1$、势有 $C^3$ 邻域延拓的加强条件下，项目确实给出了含体积、法向导数及曲率的完整系数，余项为 $o(\varepsilon^2)$。两项结论都针对原稿的同一个偏差。不能将通过理解为原 Lipschitz 类上存在通用常数公式。

复审日期：2026-12-29。先读[原题](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L990)，再审 [Lean 入口](../Formalization/NonAffineSinkhorn.lean)及证明，最后对照 [Derivation.md](Derivation.md) 和 [Progress.md](Progress.md)。下文未加路径的 Lean 文件均在 `Formalization/NonAffineSinkhorn/`；`SB/` 指 `Formalization/SinkhornBoundary/`。

## 1. 按严重性列示发现

| 严重性 | 位置与裁决 |
|---|---|
| 阻断 | 未发现。正定理的量词、原始成本、独立于极限的系数定义及反例的固定数据均可核实。未发现空假设、偷换目标、循环、占位证明、违规公理或跳过内核检查的设置。 |
| 重大 | 未发现。边界层、反对称修正、精确边缘、非凸目标自项和极限换元所需的分析条件都有后续证明。两份说明均区分了原假设与加强假设。 |
| 低：表述精度 | [Derivation.md:420–424](Derivation.md#L420) 称逆映射 smooth。`PolynomialMap.lean:129–140` 直接给全空间同胚及逆的 $C^2$，这已满足原题。若 smooth 专指 $C^\infty$，可由多项式及处处可逆的微分用逆函数定理推出；该 Lean 声明的阶数是 2。[Progress.md:74](Progress.md#L74) 写得准确。 |
| 低：辅助估计的层次 | [Derivation.md:440–446](Derivation.md#L440) 对两组加权差中的局部误差写了中心化尺度 $O(h^3)$。`RadialError.lean:113–117`、`BallComparison.lean:84–92` 直接证明所需的 $o(h^2)$。文中的较强估计可另行积分验证，见第 3 节。它不提供整个非仿射偏差的 $O(h^5)$ 余项。 |

上述两处不影响主定理、反例或公式。未改动原稿、证明、统一入口、审计源、日志或配置。

## 2. 原题、假设和 Lean 目标

原稿 [89–114 行](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L89) 固定边缘，使用全平方距离、相对于两边缘概率乘积的 KL 和 $h=\sqrt\varepsilon$。[150–159 行](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L150) 假设有界 $C^2$ 域、凸源、闭域严格正 Lipschitz 概率密度、均匀椭圆的 $C^{1,1}$ 梯度微分同胚；目标可非凸。定理 1.2 给出首项和 $O(\varepsilon^2)$ 界。按末尾问题 (i)，我用以下右极限检验“常数二阶系数”：

$$
D_\varepsilon=S_\varepsilon(\mu,\nu)-W_2^2(\mu,\nu),\qquad
\lim_{\varepsilon\downarrow0}
\frac{D_\varepsilon-L_\partial\varepsilon^{3/2}}{\varepsilon^2}=B_2,\qquad
L_\partial=-C\int_{\partial U}f(1+|M^{-1}n|-2\sqrt{n\cdot M^{-1}n})\,dS .
$$

仅有大 $O$ 界并不推出此极限。常数 $C,C_1$ 分别是 $\log m(s)$ 在正半轴的零阶和一阶矩，$m$ 是核 $\exp(-r^2)/\sqrt\pi$ 的半线归一化剖面。对照 `SB/Gaussian.lean:22`、`SB/Profile.lean:95–99,140–148`、`SB/Decay.lean:270–272`，剖面和矩与原稿一致。

[命题 5.2，607–631 行](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L607) 另取 $C^3$ 域、可 $C^2$ 延拓的正密度和仿射正定对称传输，允许非凸源，给出 $O(h^5)$ 余项。这里据此核对系数及符号，未把其余项阶数作为一般情形的已证事实。

**成本。** 查 `SB/Plan.lean:19–22`、`SB/Transport.lean:26–36`、`SB/PushCost.lean:111–125`、`SB/Pullback.lean:20–24`、`SB/SurfaceCoefficient.lean:22,85–92`。`law` 在开域限制体积再乘密度；外部取值不影响测度，边界用内侧迹。`euclideanBias` 依次减两项自成本各一半及无正则的平方运输成本。`Coupling` 要求概率及两个给定边缘。概率情形 Mathlib 的 `klDiv` 质量修正为零，非绝对连续或熵无穷时为无穷。

`Reciprocity.lean:69–104` 的 `open_costs`、`open_cost_eq_lintegral` 消除了实积分或 `toReal` 在不可积、无穷处取默认值的风险：任一耦合下平方距离均可积，乘积计划给有限上界，两下确界等于用非负积分对全部耦合求得的值。`Extended.lean:27–102` 证明正参数时限制到有限熵计划不改变下确界，参数为零时保留奇异计划。`DomainLaw.lean:17–32` 将辅助偏差和闭支撑测度换回原定义；交叉、源自项、目标自项的中心化分别见 `DomainCenter.lean:14–39,47–55,77–97`。熵及对数平移相消，与原稿 172–177 行一致。

**换坐标是否丢失计划。** `Ambient.lean:14–92` 对可测嵌入及其像上的逆各用一次 KL 数据处理不等式，得到等号。`lift_margins` 由两个边缘推出任一像空间计划几乎处处落在乘积像上，再构造原空间计划。`transport_embed`、`cost_embed` 双向比较可行目标值集合。`General.lean:50–57` 用紧支撑上的连续单射得到所需嵌入，故公共源坐标没有缩小优化范围。

**正定理。** [Expansion.lean:36–96](../Formalization/NonAffineSinkhorn/Expansion.lean#L36) 的 `domain_limits` 第三个合取项和 `second_order_limit` 就是上述极限，`nonaffine_expansion` 再证等价小余项；过滤器为 `𝓝[>] 0`。前两项给出交叉与目标自成本的中心化极限，源自项见 28–34 行。维数由非平凡有限维实内积空间量化，含全部 $d\ge2$。未要求传输非仿射，故同时可用于仿射核对。

| 实际输入 | 核对结果 |
|---|---|
| `DomainDensity U f`、`DomainDensity V g`、两侧 `RegularBoundary` | `SB/Jacobian.lean:54–59` 是有界开集、闭域连续严格正、开域积分 1；`SB/InteriorBall.lean:25–27` 是局部正侧 $C^2$ 定义函数且微分非零。质量条件排除空域。 |
| `GradientMap U Φ T M c L B`、`ho`、`hp` | `SB/Bregman.lean:55–64` 含源凸、闭域内微分 $T=\nabla\Phi,\ M=DT$、椭圆上下界及 $M$ 的 Lipschitz 界；另有 $T(U)=V$、$T_\#\mu=\nu$。参数 `B` 是 Lipschitz 上界。 |
| `hd`、`hΦ` | 额外要求 `ContDiffOn ℝ 1 f (closure U)` 和 `ExtendsPotential U Φ`。后者在 `Expansion.lean:18–19` 明确定义为一个在闭域同值、闭域每点附近 $C^3$ 的延拓。原定理 1.2 没有这两项保证。 |

`DomainDensity` 单独不含 Lipschitz。加强条件下，源密度在紧凸闭域上 Lipschitz；沿弦强单调给出 $T$ 单射及逆的 Lipschitz 界。闭域上 $g(Tx)=f(x)/\det M(x)$，故目标密度亦 Lipschitz。`Extension.lean:83–126,132–168`、`Geometric.lean:43–68`、`Integrability.lean:42–53` 给出提升、闭域逆、目标可微性及导数连续性。延拓同值经闭域微分唯一性固定了原来的 $T,M$。无需给目标凸性、另给 $g$ 的光滑延拓或对零延拓求导。

**非空性实测。** 我在项目外用 `EuclideanSpace ℝ (Fin 2)` 构造 `IndependentNAS.smooth_witness`：单位圆盘、下节的非仿射多项式映射、常数源密度 `flat` 及其推前，同时证得全部输入、非仿射、严格负首项及 `nonaffine_expansion` 的结论。另证 `IndependentNAS.obstruction_plane (A B : ℝ)`，对同一映射换用 `wave`，直接否定任意 $A,B$ 的极限。两项均经 Lean 检查。

另作一个**手算**的非凸像检验：二维单位圆盘取 $\Phi=(x^2+y^2)/2+x^4$，$T=(x+4x^3,y)$，$M=\operatorname{diag}(1+12x^2,1)$。它是光滑微分同胚，圆盘上 $I\le M\le13I$。常数源密度及按行列式换元的像密度满足加强条件。像域水平截面的右端点为 $w(y)=\sqrt{1-y^2}+4(1-y^2)^{3/2}$，$w''(\sqrt3/2)=4>0$，故像域非凸。这个例子用于检验假设范围，未另作 Lean 实例化。

## 3. 原正则性下的反例

固定单位开球 $U=V$。令 $t=1-|x|$，$\chi(t)=\sin(\log(1+|\log t|))$，$t\chi(t)$ 在零处取零。取

$$
\Phi=\tfrac3{16}|x|^2+\tfrac5{32}|x|^4,\quad
T(x)=(\tfrac38+\tfrac58|x|^2)x,\quad
f(x)=\frac{1+t\chi(t)/2}{Z},\quad
g(Tx)=\frac{f(x)}{\det DT(x)} .
$$

1. **原假设成立。** `Trace.lean:15–65`、`Radial.lean:14–49` 证明 $t\chi(t)$ 为 2-Lipschitz，分子在 $[1/2,3/2]$；$Z$ 是其球内积分。`PolynomialMap.lean`、`BallModels.lean:15–62`、`Counterexample.lean:49–89`、`WaveDomain.lean` 核对正性、两侧 Lipschitz、概率、推前及开球像。直接微分得切向、径向特征值 $3/8+5|x|^2/8,\ 3/8+15|x|^2/8$，闭球上界 $9/4$、下界 $3/8$；映射固定球面，沿半径不线性。逆的 $C^2$ 足以给出闭球上的 $C^{1,1}$。沿内法线的源密度差商含 $\chi(t)/(2Z)$，无极限，故此例不满足正定理的 `hd`。
2. **从真实成本得到振荡。** `Divergence.lean:54–115` 对三项使用只需 Lipschitz 密度的内部极限，保留边界层。`BallDepth.lean:47–81`、`BallComparison.lean:47–111` 对 `wave` 与 `flat` 各乘回归一化常数，使原始边界迹相同。图坐标的行误差与密度无关，两组之差多一因子 $O(t)$。球壳体积因子有界，故 $\int_0^1 th e^{-ct/h}\,dt=O(h^3)$；目标深度 $1-|T(x)|=9t/4+O(t^2)$ 的对数剖面替换误差同样由 $\int_0^1 t^3 e^{-ct/h}\,dt/h=O(h^3)$ 控制。Lean 在此只用加权差除以 $h^2$ 趋零。
3. **复算系数。** 球面 $M^{-1}n=4n/9$，表面括号 $1+4/9-4/3=1/9$。交叉、源、目标三项在源坐标中的相对厚度为 $2/3,1,4/9$。代入 $t=bhs$，振荡项带 $b^2$，合并系数为 $(2/3)^2-1/2-(4/9)^2/2=-25/162$。`SB/HalfLine.lean:103–114` 保证 $C_1>1/32$。写 $S_d=|\partial U|$，得到

$$
L_\partial=-\frac{CS_d}{9Z},\qquad
\frac{D_\varepsilon-L_\partial\varepsilon^{3/2}}{\varepsilon^2}
=b_*-a_*\chi(\sqrt\varepsilon)+o(1),\qquad
a_*=\frac{25S_d C_1}{162Z}>0.
$$

其中 $b_*=(ZI_w-Z_0I_0+Z_0B_0)/Z$，$I_w,I_0$ 为两组各自三项相减的内部贡献，$Z_0,B_0$ 为常数对照的归一化常数与二阶系数。取 $h_n=\exp(1-\exp(2\pi n+\theta))$、$\varepsilon_n=h_n^2$ 实现 $b_*-a_*\sin\theta$；`PhaseDrift.lean:67–101` 和 [WaveAsymptotics.lean:85–161](../Formalization/NonAffineSinkhorn/WaveAsymptotics.lean#L85) 还给全尺度余项和聚点集的反向包含，恰为 $[b_*-a_*,b_*+a_*]$。

**反例的逻辑强度。** `Obstruction.lean:68–93` 单独只能排除两组同时有系数。`Wave.lean:27–49` 对 `flat` 单独证明有展开，再锁定 `wave`；`WaveDomain.lean:73–100` 回到开域。`WaveAsymptotics.lean:66–80` 仅对 `flat` 使用 `second_order_limit` 来确定中心。`wave_not_C1` 是推论。最终 [Sharpness.lean:121–147](../Formalization/NonAffineSinkhorn/Sharpness.lean#L121) 同时给出原条件、严格负首项、原 $O(\varepsilon^2)$ 界及对任意 $A,B$ 的二项小余量展开的否定。换首项会引入 $(L_\partial-A)/\sqrt\varepsilon$，亦无法恢复有限极限。

## 4. 加强正则性后的系数与证明链

直接从 [Formula.lean:18–80](../Formalization/NonAffineSinkhorn/Formula.lean#L18) 和 [Geometric.lean:15–25](../Formalization/NonAffineSinkhorn/Geometric.lean#L15) 读出如下公式。记 $M=DT$、$\rho=f/\sqrt{\det M}$、$A=D^3\Phi$、$\tau=d\log\det M$、$\sigma=\sqrt{n\cdot M^{-1}n}$、$N=M^{-1}n/\sigma$。协向量及 $A$ 的每个指标各用一次 $M^{-1}$ 收缩。用欧氏体积和欧氏面积写为

$$
\begin{aligned}
\mathcal C={}&\int_U f\left(
  \frac{|d\log\rho|_M^2}{16}
  +\frac{|A|_M^2}{48}-\frac{|\tau|_M^2}{64}\right)dx\\
 &+\int_{\partial U}\sigma\sqrt{\det M}
  \left[-2C_1\,d\rho(N)+(\tfrac18-2C_1)H_M\rho\right]dS,\\
\mathcal E(W,q)={}&\frac1{16}\int_W\frac{|dq|^2}{q}\,dx+
  \int_{\partial W}\left[-2C_1\,dq(n_W)+(\tfrac18-2C_1)H_Wq\right]dS,\\
B_2={}&\mathcal C-\tfrac12\mathcal E(U,f)-\tfrac12\mathcal E(V,g).
\end{aligned}
$$

$H_M=\operatorname{div}N+d\log\sqrt{\det M}(N)$ 使用 `Hessian.normal` 的内侧延拓；其度量长度平方在边界的一阶变化为零。$H_W$ 为欧氏外向主曲率之和，球取正。`SB/SurfaceMeasure.lean:87–106` 的面积是欧氏归一化 Hausdorff 测度。`Hessian.bulk` 的全微分仅用于开域内部；边界使用 `fderivWithin`。`Integrability.lean:84–114` 在正定理的相同输入下证明六个积分可积。`secondCoefficient` 不含 $\varepsilon$、成本下确界、待定缩放或所求极限。

### 4.1 从试探核到下确界

- `Transport.lean:17–40,89–116` 将平方成本拆成可分离势与两倍 Bregman 差 $D$，后者在对角为零，椭圆性及凸源弦积分给非负性。记其对称部分为 $D_s$。对角耦合及对所有计划的下界一起确定未正则化最优值。拉回第二坐标后的参照为 $\mu\otimes\mu$。`Entropy.lean:100–142` 用有限熵计划的 Radon–Nikodym 导数证明对偶差恒等式和成本上下界，未预设最优缩放的存在或渐近。
- 对称试探核 $P$ 一般有行误差 $e(x)=1-\int P(x,y)\,d\mu(y)$。`Model.lean:210–219`、`Repair.lean` 用归一化局部平均核 $k$ 构造 $R_e=e(x)k(x,y)+e(y)k(y,x)-\int e(z)k(z,x)k(z,y)\,d\mu(z)$。后两项的行积分相消，故行积分为 $e(x)$，对称性给列积分。`Repair.Average.energy` 控制其加权平方误差。`Residual.lean:85–134`、`Height.lean:143–181` 利用内部一阶项为奇函数、几乎处处可微与统一界，推出 $\int e^2\,d\mu=o(h^2)$。
- 倾斜量 $V_h=(D-D_s)/h^2-(\log\det M(y)-\log\det M(x))/4$。`Stream.lean:73–100,158` 的负混合方向导数给逐行逐列为零的反对称修正。`Mesh.lean:30–75,109`、`Frozen.lean:73–87,130–137`、`Mismatch.lean:79–86,116–134,205` 处理局部截断、冻结高斯的严格衰减余量及从体积到概率乘积的密度转换。[Approximation.lean:191–206](../Formalization/NonAffineSinkhorn/Approximation.lean#L191) 的顺序是任给 $\delta>0$，先定常数 $B$，对所有充分小 $h>0$ 再得连续 $J$，两边缘为零，$|J|\le BhP$，$\int P(J/P+V_h)^2\,d\mu^2<\delta h^2$。
- `SharpGap.lean:108–138`、`Centered.lean:127–152`、`Estimate.lean:62–81` 与 `Infimum.lean:16–58` 合用，保证充分小的 $h$ 下相对变动至多 $1/2$，从而 $P+R_e+J$ 非负且精确满足两个边缘。`Plans.lean:59–93` 把这样的密度及可积性转换为有限熵耦合和成本上界。先在固定容差下取极限，继而消去容差。这里构造的是静态耦合修正。`infimum_limit` 的行界由 `chart_decay` 给出；`SmoothData.lean:117–156,195–200` 中初始深度虽置为 1，`Coefficient.lean:56–73` 证明成本与试探深度无关，实际用归一化深度。`Root.lean:103–139` 构造标架。这些均无须另作假设。

### 4.2 内部、边界与目标域

- **内部。** `Chart`、`Jacobian`、`Chord`、`Bulk.lean:48–56,84–116` 用中点坐标和行质量差分离内部项。复算度量正交标架中协方差 $I/2$ 的高斯矩：对称质量差贡献 $|A|_M^2/32-|\tau|_M^2/64$；反对称三次式 $(A[r,r,r]-3\tau(r)/2)/6$ 的二阶矩为 $|A|_M^2/48$，在成本中乘 $-1/2$，故 $1/32-1/96=1/48$。$\sqrt{\rho}$ 的 Dirichlet 项给 $1/16$。见 `Contraction.lean:79–99`、`Interior.lean:140`、`FullContraction.lean:39–79`。这里只用 $M$ 的一阶变化。我另用有理数逐单项式积分抽验了四组二维对称三阶张量，结果一致。
- **边界。** `Stop.lean:57`、`BoundaryJet.lean:53–98`、`RowVariation.lean:13–30,43–62` 处理实际像域上的移动跳跃。平半空间与实际域的指示函数差沿缩放法向积分为 $B_s$，保留了 $m(0)$ 的跃点。`RowTrace.lean:98–109`、`WallIntegral.lean:15–20,47–55` 给 $H_M/8+4C_1p_0$。`NormalTrace.lean:144–152`、`LevelField.lean:155`、`LevelDivergence.lean:119–152`、`InvariantWall.lean:75–120` 使法向深度项相消，切向散度积分为零。`Area.lean:82–100`、`SurfaceFormula.lean:82–97`、`Formula.lean:119–144` 换回原面积。于是外法向系数为 $-2C_1$，曲率系数为 $1/8-2C_1$。
- **非凸目标。** `ImageCost.lean:57–122`、`ImageRow.lean:119`、`ImageJet.lean:77–131`、`ImageLayer.lean:74–108,179–198` 在凸源标签上使用实际目标位移 $T(y)-T(x)$，对目标自项无反对称倾斜。拉回度量是 $M^2$，相对密度为 $f/\det M$。`TargetCurvature.lean:88`、`TargetSurface.lean:55–62`、`Intrinsic.lean:17–32`、`Geometric.lean:87–117` 将曲率、面积因子 $\det M\,|M^{-1}n|$ 和 Fisher 项还原至目标。`General.lean:71–108` 的一般证明在 `convex_agreement` 之前完成。
- **合并。** `DomainExpansion.lean:25–33,59–66,88–96` 三个中心化成本的 $h$ 阶密度拉回后为 $2Cf$ 乘 $\sigma,1,|M^{-1}n|$。按 $1,-1/2,-1/2$ 合并再乘 $h^2$，得到原首项和 $h^4=\varepsilon^2$ 项。`Subtraction.lean:13–32` 以正平方根换元，覆盖全部正参数趋零。`Intrinsic.lean:36–62`、`Geometric.lean:138–147`、`Expansion.lean:46–96` 接到原偏差。

## 5. 说明文档与附加结论

对读 `Derivation.md:21–99,101–377,379–489,491–708` 和 `Progress.md:3–87,89–132`。假设、中心化约定、公式 (1)–(2)、边界计算 (13)–(15)、反例振幅与余项范围相符。除第 1 节两点表述精度外，未见影响结论的文稿偏差。

- `MatchedNormals.lean:50–109` 和 `Cancellation.lean:107–136` 从整个边界 $Mn=n$（等价于首项为零）推出三种度量下二阶边界贡献相消，得到纯内部公式；该结论没有断言整个二阶系数为零。
- `LinearCase.lean:91–124`、`Specializations.lean:18–20,69–100` 以真实正定平方根和同一成本的系数唯一性核对 $2C\Delta_M P,\Delta_M B$。$-dq(n)$ 即原稿的内向导数。此核对保留源凸并使用 $C^2$ 密度代表，未推广到命题 5.2 的非凸源及更强余项。
- `Specializations.lean:102–117` 的一维核对要求同一对概率律有相应平移区间与分位数表示，匹配原稿 116–130 行。`Reciprocity.lean:106–126` 的首项、次项、交叉项对称性要求两个方向各自满足假设。正向展开不依赖这两项特化。

## 6. 实际检查与未核范围

工作目录 `C:\AI4MATH`。Lean 4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`），本机 Mathlib HEAD `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。

```powershell
lake build +Formalization.NonAffineSinkhorn
lake env lean -j2 Audit/NonAffineSinkhorn.lean
python -B -X utf8 NonAffineSinkhorn/check_audit.py
```

1. 入口增量构建成功，Lake 报告 7,193 jobs（包含依赖和缓存）。审计命令由我调用 `Audit.verify.paper_audit` 实际执行，退出码 0，无警告或错误。重新运行的输出去掉末尾空白后与 `Audit.log` 一致。`check_audit.py` 仅用无参数模式核对清单。
2. 入口覆盖目录内 135 个模块；1,537 组配对且无重复：1,099 个 theorem、413 个 def、9 个 abbrev、16 个 structure。1,536 项只依赖 `propext`、`Classical.choice`、`Quot.sound`，`NonAffineSinkhorn.Cubes.Idx` 无公理依赖。类型定位：[正定理](Audit-v1.log#L2006)、[成本](Audit-v1.log#L4914)、[反例](Audit-v1.log#L5561)、[聚点](Audit-v1.log#L6602)。
3. `Audit.verify.source_check()` 扫描 1,266 个 Lean 文件；另查本题源码，未见 `sorry`、`admit`、自加 `axiom`、`native_decide`、内核检查绕过或可疑自定义执行入口，六处 `set_option` 只调 `maxHeartbeats`。另用 `lake env lean -j2 --stdin` 和 `Lean.collectAxioms` 遍历入口实际导入的项目声明，含自动生成声明：`Formalization` 下 236 模块、5,003 个常量记录，其中本题含入口 136 模块、2,994 个常量记录；公理并集仍仅上述三项。
4. 经 `ConstantInfo.getUsedConstantsAsSet` 追踪项目内传递依赖。正定理确实经过双边缘修正、下确界、曲率、目标面积和成本转换，不依赖反例。`Radial.no_coefficient` 经 `flat_limit`，不经 `second_order_limit`；`lipschitz_obstruction` 的大 $O$ 界与 `wave_cluster` 经 `control_limit` 调用正定理。未见倒用 `wave_not_C1`。第 2 节两项额外二维检查由 `lake env lean -j2` 对项目外临时文件执行，两个 `#print axioms` 均仅有允许的三项。
5. 额外内核重放：分别运行 `lake env leanchecker -v Formalization.NonAffineSinkhorn.Expansion` 和 `lake env leanchecker -v Formalization.NonAffineSinkhorn.Sharpness` 均成功。对整个 `Formalization.NonAffineSinkhorn` 前缀批量运行时，Windows 进程两次异常退出（`0xC0000005`，分别限 2、1 线程），没有输出被拒绝的声明。该批量命令未计入通过项目，和上面的构建、类型及公理审计分开记录。

**未核范围。** 人工核对的是定义、主命题、关键中间引理及其衔接，并复算易错项；未逐行人工重证全部 tactic，未从零重建 Lean 或 Mathlib，未复审原稿的其他开放问题、数值证书、文献优先权或历史版本。本结论限于当前工作区的形式化及两份说明；不主张已找出最弱正则性或全部 Lipschitz 数据的充要判据。
