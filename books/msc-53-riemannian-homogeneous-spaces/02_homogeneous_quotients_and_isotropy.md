# 固定基点的子群决定商空间的度量

球面上的任意一点都能由旋转从北极送到。若先在北极选一个内积，再用旋转搬到其他点，就会遇到一个选择。通常有许多旋转都能把北极送到同一点，搬运后的内积必须与旋转的选法无关。要检查这一点，只需研究固定北极的旋转对子空间怎样作用。对圆球，绕南北极连线的旋转虽然固定北极，仍会转动北极的切平面。因此即使只在一点选内积，也要问这个内积是否尊重切平面上的所有旋转。

## 从稳定子的表示判断是否能搬运

设 $G$ 为有限维实 Lie 群，$H$ 为闭 Lie 子群。空间 $G/H$ 的点写成左陪集 $gH$，取商拓扑。群 $G$ 从左作用，$a\cdot(gH)=(ag)H$。这个作用是传递的，基点记作 $o=eH$，固定它的元素恰为 $H$。令 $\mathfrak h=T_eH$，视为 $\mathfrak g=T_eG$ 的子空间。

**外部输入（闭 Lie 子群的商）。** $G/H$ 有光滑流形结构，使 $\pi:G\to G/H$、$\pi(g)=gH$ 成为光滑满射下沉，并有光滑局部截面。左作用光滑，且 $(d\pi)_e$ 的核是 $\mathfrak h$。所以 $(d\pi)_e$ 诱导同构 $\mathfrak g/\mathfrak h\cong T_o(G/H)$。这里只使用这些结论。商流形的构造可见 Etingof 讲义定理 4.1。[Etingof，MIT 18.745，§4.1 定理 4.1](https://ocw.mit.edu/courses/18-745-lie-groups-and-lie-algebras-i-fall-2020/mit18_745_f20_lec_full.pdf#page=26)

记左作用的映射为 $L_a^{G/H}:G/H\to G/H$。对 $h\in H$，$\pi\circ C_h=L_h^{G/H}\circ\pi$，因为 $h^{-1}H=H$。因此固定基点的 $L_h^{G/H}$ 的微分对应于

$$
 \operatorname{Ad}_h^{\,\mathrm{quot}}:\mathfrak g/\mathfrak h\longrightarrow\mathfrak g/\mathfrak h,\qquad
 [X]\longmapsto[\operatorname{Ad}_h X].
$$

由于 $C_h(H)=H$，$\operatorname{Ad}_h$ 保持 $\mathfrak h$，所以式子与 $X$ 的代表选择无关。这是稳定子在基点切空间的表示。

**定理 2.1（齐性度量的内积判据）。** $G$ 不变的黎曼度量与 $\mathfrak g/\mathfrak h$ 上被每个 $\operatorname{Ad}_h^{\,\mathrm{quot}}$（$h\in H$）保持的正定内积一一对应。

**证明。** 一个 $G$ 不变度量限制到 $T_o(G/H)$，其中固定基点的元素 $h\in H$ 仍按等距作用，因此得到所说内积。反过来，给定这样的内积 $\langle\cdot,\cdot\rangle_o$。对 $x=gH$ 和 $U,V\in T_x(G/H)$，规定

$$
 \langle U,V\rangle_x
 =\big\langle (dL_{g^{-1}}^{G/H})_x U,(dL_{g^{-1}}^{G/H})_x V\big\rangle_o .
$$

若用另一代表 $gh$，逆映射在上式右侧多了固定 $o$ 的 $L_{h^{-1}}^{G/H}$。它的微分保持 $\langle\cdot,\cdot\rangle_o$，所以定义无歧义。确定一个局部光滑截面 $\sigma$ 时，可以局部取 $g=\sigma(x)$。群作用、取逆、截面与微分都随坐标光滑，故内积场光滑。又因 $L_a^{G/H}$ 把 $x=gH$ 送到 $(ag)H$，在像点可用 $ag$ 作代表，并且 $L_{(ag)^{-1}}^{G/H}\circ L_a^{G/H}=L_{g^{-1}}^{G/H}$，得到不变性。最后，任何不变度量都必须用这种方式由它在 $o$ 的值搬运得到，故唯一。$\square$

若 $G$ 本身有一个双不变度量，则可给商构造一个具体内积。令 $V=\mathfrak h^\perp\subset\mathfrak g$，按单位元内积取正交补。由于 $H$ 的共轭同时保持 $\mathfrak h$ 和内积，它也保持 $V$。从 $V$ 到 $\mathfrak g/\mathfrak h$ 的自然映射是同构，因此可把 $V$ 的内积搬到商上，符合定理 2.1 的要求。这样得到的齐性度量常称为由该双不变度量诱导的法齐性度量。

## 球面只剩一个尺度

**例 2.2（旋转群的球面商）。** 对 $n\ge2$，$SO(n+1)$ 从左作用在单位球面 $S^n\subset\mathbb R^{n+1}$ 上，取 $o=e_0=(1,0,\ldots,0)$。任何单位向量都可以补成正定向的正交基，所以作用传递。固定 $e_0$ 的矩阵形如 $\operatorname{diag}(1,h)$，其中 $h\in SO(n)$。故映射 $gH\mapsto ge_0$ 从 $SO(n+1)/SO(n)$ 到 $S^n$ 双射。它光滑，因为 $g\mapsto ge_0$ 光滑，可以通过商投影的局部截面表达。其逆也光滑。对任意点 $x_0$，先选一组与 $x_0$ 正交补相配的向量，在附近把第一列改成 $x$ 并对后续列作 Gram–Schmidt，所得正定向标架随 $x$ 光滑，提供局部逆的矩阵代表。因而球面是这个齐性商。

在 $o=e_0$ 处，$T_oS^n=\{0\}\times\mathbb R^n$，稳定子作用就是 $SO(n)$ 对 $\mathbb R^n$ 的通常旋转。若一个正定内积 $b$ 被所有旋转保持，$b(u,u)$ 在欧氏单位球面上恒为某个 $\lambda>0$，因为 $SO(n)$ 对单位向量传递。由齐次性 $b(u,u)=\lambda|u|^2$，再通过实内积的极化公式得到 $b(u,v)=\lambda u\cdot v$。通常的球面度量由欧氏内积限制而来，且旋转等距。故定理 2.1 说明，每个旋转不变的黎曼度量都等于标准圆球面度量乘一个正常数。

在 $S^2\times S^2$ 上，作用群改为 $SO(3)\times SO(3)$，稳定子分别旋转两个 $2$ 维切平面。若在一个切平面上转半圈并保持另一个不动，不变内积在两个切平面之间的交叉项会变号，因而只能为零。各块内部则只能是欧氏内积的正常数倍，所以这里有两个独立尺度。这两个例子表明，稳定子的表示分成几个互不混合的方向会影响度量的选取。

## 齐性作用有时不给出黎曼度量

**例 2.3（带缩放的直线）。** 令 $G$ 为正向仿射群的矩阵模型

$$
 G=\left\{\begin{pmatrix}a&b\\0&1\end{pmatrix}:a>0,\ b\in\mathbb R\right\}.
$$

它作用在 $\mathbb R$ 上为 $x\mapsto ax+b$，平移已经能把 $0$ 送到任一点。固定 $0$ 的子群由 $b=0$ 给出。商点 $gH$ 由 $g(0)=b$ 唯一决定，坐标 $b$ 的光滑逆可用 $a=1$ 的平移表示。固定基点的 $a=2,b=0$ 在切空间 $T_0\mathbb R$ 作用为乘以 $2$。若一个正定内积保持该作用，则对任一非零切向量 $v$ 都应有 $\langle 2v,2v\rangle=\langle v,v\rangle$，而左侧为四倍，矛盾。因此这个传递作用没有保持它的黎曼度量。

## 练习

<div data-mb-exercise="rhs02-sphere-tangent-block">

**2.1。** 在 $SO(n+1)/SO(n)$ 中采用例 2.2 的基点。写出每个切向量 $(0,u)\in T_oS^n$ 的斜对称矩阵提升 $A_u$，求基点投影的微分，并用分块计算验证 $\operatorname{Ad}_{\operatorname{diag}(1,h)}A_u=A_{hu}$。

</div>

<div data-mb-exercise="rhs02-two-spheres">

**2.2。** 对标准作用下的 $S^2\times S^2$，证明它的任一 $SO(3)\times SO(3)$ 不变度量是两个标准球面度量分别乘正数后形成的乘积。把两个正数均取为 $1$ 与分别取为 $1,2$ 的两组度量，判断后一组是否为前一组的整体常数倍。

</div>

<div data-mb-exercise="rhs02-flat-quotient">

**2.3。** 把平坦环面写成 $\mathbb R^n/\mathbb Z^n$（$n\ge2$）。求稳定子和稳定子表示，并证明每个加法群不变的黎曼度量在局部提升到 $\mathbb R^n$ 后是常系数正定矩阵，因此是平坦的。

</div>

<div data-mb-exercise="rhs02-positive-affine-obstruction">

**2.4。** 在正向仿射群 $G$ 中，求一个缩放元素对 $\mathfrak g/\mathfrak h$ 的共轭诱导作用，用定理 2.1 再证例 2.3 的无度量结论。若限定为平移子群，说明直线上的哪些度量保持该子群。

</div>

<div data-mb-exercise="rhs02-normal-metric-horizontal">

**2.5。** 给 $G$ 一个双不变度量和闭 Lie 子群 $H$，令 $V=\mathfrak h^\perp$。设 $G/H$ 取正文构造的法齐性度量。证明 $(d\pi)_g$ 将 $(dL_g)_eV$ 等距映到 $T_{gH}(G/H)$，并解释换一个代表 $gh$ 时为什么得到相同的商内积。

</div>
