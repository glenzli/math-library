# 第一百一十章　一般多项式的 Green 边界测度、平衡测度及容量

第108、109章利用全局 Böttcher 共形坐标构造了连通填充 Julia 集的平衡测度。对不连通的填充集，不能使用同样的全局共形参数化。然而第95章构造的逃逸 Green 函数对一般多项式均存在，其无穷远增长常数仅依赖最高次项系数及次数。本章通过 Green 函数的分布 Laplace 算子构造边界概率测度，建立全局对数位势公式，进而确定一般填充 Julia 集的平衡测度和对数容量。

## 110.1 Green 函数的次调和性与 Riesz 测度

设 $p(z)=a_d z^d+\cdots+a_0$，$d\ge2$、$a_d\ne0$，填充 Julia 集为 $K$、边界为 $J$。采用第95章已证明的函数

$$
G(z)=\lim_{n\to\infty}d^{-n}\log^+|p^{\circ n}(z)|.
$$

该函数在全平面连续，是上述函数序列的一致极限。且 $G=0$ 在 $K$ 上成立、$G>0$ 在逃逸域 $\mathbb C\setminus K$ 中成立，并在逃逸域调和。此外还满足

$$
G(p(z))=dG(z),\qquad
G(z)=\log|z|+c+o(1)\quad(|z|\to\infty),
\quad c=\frac{\log|a_d|}{d-1}.
$$

对任意全纯函数 $h$，$\log|h|$ 为次调和函数（零点取值为 $-\infty$），因而 $\log^+|h|=\max(0,\log|h|)$ 亦为次调和函数；若 $h\equiv0$，所得最大值恒为零。因此每个 $G_n=d^{-n}\log^+|p^{\circ n}|$ 均次调和。其连续的局部一致极限 $G$ 同样次调和，这是因为可以在任意闭圆盘内对平均值不等式取一致极限。

由第38、39章的次调和函数与分布 Laplace 的关系，定义正 Radon 测度

$$
\mu=\frac1{2\pi}\Delta G .
$$

该测度支撑于 $J$：在 $\operatorname{int}K$ 中，函数 $G$ 恒为零，而在逃逸域中 $G$ 调和，故其分布 Laplace 在这两个开集内均为零。由于 $J$ 为紧集，且 Radon 测度局部有限，故 $\mu$ 为有限正测度。其总质量须利用无穷远处的增长归一化进一步确定。

## 110.2 调和差函数与测度质量归一化

记 $m=\mu(\mathbb C)$，令

$$
U(z)=\int_{\mathbb C}\log|z-w|d\mu(w).
$$

由第108章的局部可积性证明，任意紧支撑有限正测度的对数位势均局部可积。根据对数基本解恒等式 $\Delta\log|z-w|=2\pi\delta_w$ 及 Fubini 定理，得 $\Delta U=2\pi\mu$。因此局部可积函数 $G-U$ 的分布 Laplace 为零。由 Weyl 引理（分布意义下的调和函数具有调和代表），存在整平面上的调和函数 $H$，使 $H=G-U$ 几乎处处成立。

取共同支撑包含在固定圆盘内，则对无穷远处 $z$，

$$
U(z)=m\log|z|+O(|z|^{-1}),
$$

这是因为估计 $\log|z-w|-\log|z|=O(|z|^{-1})$ 对紧支撑上的 $w$ 一致成立（可由线段上的梯度估计直接得到）。包含无穷远的外部开集内，函数 $U$ 调和且连续，$G$ 亦连续，故几乎处处等式提升为逐点等式。因此

$$
H(z)=(1-m)\log|z|+c+o(1).
$$

对充分大的半径 $R$ 所对应圆周取平均，由整平面调和函数的平均值性质得到恒定值 $H(0)$，而右端的平均为 $(1-m)\log R+c+o(1)$（误差在该圆周上一致趋零）。令半径趋于无穷，得 $m=1$ 且 $H(0)=c$。此时 $H(z)\to c$ 于无穷远处，故 $H$ 在全平面有界；由调和函数的 Liouville 定理知它恒等于常数 $c$。由此得

$$
U(z)=G(z)-c
\qquad\text{作为局部可积函数几乎处处成立},
$$

且 $\mu$ 的总质量恰为一。

## 110.3 圆盘平均与全局逐点位势公式

为了避免在可能拥有正面积的 $J$ 上遗失信息，还需要逐点恢复。第108章证明任意紧支撑有限正测度的对数位势满足

$$
\frac1{\pi\epsilon^2}\int_{|v-z|<\epsilon}U(v)dA(v)
=\int M_\epsilon(|z-w|)d\mu(w),
$$

其中

$$
M_\epsilon(D)=
\begin{cases}
\log D,&D\ge\epsilon,\\
\log\epsilon-\frac12+\dfrac{D^2}{2\epsilon^2},&0\le D<\epsilon.
\end{cases}
$$

当 $\epsilon$ 下降至零，该核单调下降至 $\log D$（允许 $D=0$ 时负无穷）；固定 $z$、$\epsilon\le1$ 又有公共有限上界 $C_z$，对非负递增的 $C_z-M_\epsilon(|z-w|)$ 应用单调收敛，便知右侧趋于 $U(z)$。另一方面，左侧由几乎处处等式等于 $G-c$ 的圆盘平均，连续性使其趋于 $G(z)-c$。因此

$$
\boxed{\int\log|z-w|d\mu(w)=G_p(z)-\frac{\log|a_d|}{d-1}
\quad(z\in\mathbb C).}
$$

上述全局位势公式无需连通性假设。特别是在 $K$ 上，位势恒为 $-c$，并且处处取有限实值，故 $\mu$ 无原子。若 $K$ 连通，则前文构造的 Böttcher 径向测度具有相同的分布 Laplace（非首一情形先通过线性伸缩归一化），因而与本章的测度一致。

此外，$\operatorname{supp}\mu=J$。若有 $z\in J$ 不属于 $\operatorname{supp}\mu$，则在它的某个圆盘邻域中 $\Delta G=2\pi\mu=0$（分布意义）。由 Weyl 引理及 $G$ 的连续性可知 $G$ 在该圆盘内调和。由于 $G\ge0$ 且 $G(z)=0$，最小值原理迫使它在该圆盘内恒为零。然而每个 $J$ 点的邻域均含有逃逸点，而逃逸点处 $G>0$，矛盾。结合 110.1 的支撑包含关系，即得所述等式。

## 110.4 一般填充 Julia 集的平衡测度与容量

对任意支撑于 $K$ 的概率 $\nu$，第109章使用的对数能量记号仍为 $\mathcal E(\nu)=\iint\log|z-w|\,d\nu(z)d\nu(w)$。由上节 $U_\mu=-c$ 在 $K$ 上处处成立，得到

$$
\mathcal E(\mu)=-c,\qquad
\mathcal E(\nu,\mu)=-c.
$$

由于两式中的测度均支撑于紧集，核的正部分积分有限；再由固定内层积分等于有限常数，结合 Tonelli 定理可知负部分亦积分有限。若 $\mathcal E(\nu)=-\infty$，其能量严格小于 $\mu$ 的能量；若 $\mathcal E(\nu)$ 有限，则实符号测度 $\sigma=\nu-\mu$ 总质量为零，且三个正测度配对的能量均有限，故可应用第109章的平滑 Dirichlet 能量论证，该论证不依赖支撑集的连通性。展开得到

$$
\mathcal E(\sigma)=\mathcal E(\nu)-c+2c=\mathcal E(\nu)+c\le0,
$$

等号仅在 $\sigma=0$。所以 $\mu$ 是唯一的平衡概率，最大能量为 $-c$。按对数容量的定义，

$$
\boxed{\operatorname{cap}(K)=e^{-c}=|a_d|^{-1/(d-1)}.}
$$

由于 $\mu$ 支撑于 $J$，同样得到 $\operatorname{cap}(J)=\operatorname{cap}(K)$。因此即使填充集不连通且各连通分支的几何形状尚不清楚，容量仍完全由最高次系数和次数决定，而不必计算所有分支的边界。

## 110.5 习题

<div data-mb-exercise="ch110-ex01">

证明一般多项式的逃逸 Green 函数次调和，以及其分布 Laplace 测度正、有限且支撑在 Julia 边界。

</div>

<div data-mb-exercise="ch110-ex02">

对紧支撑有限正测度 $\mu$ 的对数位势，证明其无穷远增长为 $m\log|z|+O(|z|^{-1})$。应用 Weyl 引理与大圆平均证明本章构造的测度总质量为一。

</div>

<div data-mb-exercise="ch110-ex03">

由调和差的无穷远极限和 Liouville 定理建立 $U=G-c$ 的几乎处处公式，再借圆盘平均证明逐点公式和无原子性。

</div>

<div data-mb-exercise="ch110-ex04">

利用第109章的零质量符号能量定理证明任意填充 Julia 集的唯一平衡概率、对数容量和 Julia 边界的相同容量。

</div>

<div data-mb-exercise="ch110-ex05">

对 $p(z)=z^2+3$，直接证明其唯一临界点零的轨道逃逸，再由第98章的连通判据推出填充 Julia 集不连通，并计算其对数容量与 Green 测度的对数能量。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十章)
