# 第一百一十章　一般多项式的 Green 测度与对数容量

第108、109章通过全局 Böttcher 共形坐标构造并确定了连通填充 Julia 集的平衡测度。若填充集不连通，就不能依赖这个全局一一坐标。然而第95章的逃逸 Green 函数始终存在，且其无穷远增长只涉及多项式的最高次系数。本章直接从它的分布 Laplace 构造概率测度，在不预设连通性的条件下证明全局位势，并由对数能量推出容量。

## 110.1 Green 函数的次调和性与 Riesz 测度

设 $p(z)=a_d z^d+\cdots+a_0$，$d\ge2$、$a_d\ne0$，填充 Julia 集为 $K$、边界为 $J$。采用第95章已证明的函数

$$
G(z)=\lim_{n\to\infty}d^{-n}\log^+|p^{\circ n}(z)|.
$$

它在全平面连续，收敛全局一致，$G=0$ 在 $K$ 上，$G>0$ 在逃逸域 $\mathbb C\setminus K$，且在逃逸域调和。此外

$$
G(p(z))=dG(z),\qquad
G(z)=\log|z|+c+o(1)\quad(|z|\to\infty),
\quad c=\frac{\log|a_d|}{d-1}.
$$

对任意全纯函数 $h$，$\log|h|$ 次调和（零点取 $-\infty$），故 $\log^+|h|=\max(0,\log|h|)$ 次调和；如 $h\equiv0$，后者仍为零。每个 $G_n=d^{-n}\log^+|p^{\circ n}|$ 因而次调和。其连续局部一致极限 $G$ 仍次调和，因为平均值不等式可在任意闭圆盘内一致取极限。

由第38、39章的次调和函数与分布 Laplace 的关系，定义正 Radon 测度

$$
\mu=\frac1{2\pi}\Delta G .
$$

它支撑于 $J$：在 $\operatorname{int}K$ 中 $G$ 恒为零，在外域 $G$ 调和，故 Laplace 分布在这两开集都为零。$J$ 紧，由 Radon 测度局部有限性可知 $\mu$ 为有限正测度。尚需证明其总质量为一；这必须使用无穷远归一化而非直接声称它已是概率。

## 110.2 调和差和总质量

记 $m=\mu(\mathbb C)$，令

$$
U(z)=\int_{\mathbb C}\log|z-w|d\mu(w).
$$

根据第108章局部可积性的证明，任意紧支撑有限正测度的该位势都局部可积。又由对数基本解恒等式 $\Delta\log|z-w|=2\pi\delta_w$ 与 Fubini，得到 $\Delta U=2\pi\mu$。因此 $G-U$ 作为局部可积函数具有零分布 Laplace。由 Weyl 引理（分布意义的调和函数有调和代表），存在整平面调和函数 $H$ 使 $H=G-U$ 几乎处处。

取共同支撑包含在固定圆盘内，则对无穷远处 $z$，

$$
U(z)=m\log|z|+O(|z|^{-1}),
$$

因为 $\log|z-w|-\log|z|=O(|z|^{-1})$ 在紧支撑 $w$ 上一致（可由线段梯度估计证明）。在包含无穷远的外部开集内，$U$ 调和连续、$G$ 也连续，所以几乎处处的等式确实是逐点等式。于是

$$
H(z)=(1-m)\log|z|+c+o(1).
$$

对大半径 $R$ 的圆周取平均，整平面调和函数的平均值性质给恒定值 $H(0)$；而右端平均为 $(1-m)\log R+c+o(1)$（误差在该圆周一致趋零）。因此 $m=1$，并且 $H(0)=c$。此时 $H(z)\to c$ 于无穷远，所以 $H$ 在全平面有界，由调和 Liouville 定理为常数 $c$。这证明

$$
U(z)=G(z)-c
\qquad\text{作为局部可积函数几乎处处成立},
$$

且 $\mu$ 的总质量恰为一。

## 110.3 由圆盘平均恢复逐点位势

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

当 $\epsilon$ 下降至零，该核单调下降至 $\log D$（允许 $D=0$ 时负无穷）；固定 $z$、$\epsilon\le1$ 又有公共上界，故单调收敛使右侧趋于 $U(z)$。另一方面，左侧由几乎处处等式等于 $G-c$ 的圆盘平均，连续性使其趋于 $G(z)-c$。因此

$$
\boxed{\int\log|z-w|d\mu(w)=G_p(z)-\frac{\log|a_d|}{d-1}
\quad(z\in\mathbb C).}
$$

这是无需连通性的全局位势公式；特别在 $K$ 上位势恒为 $-c$，且处处有限，故 $\mu$ 没有原子。若 $K$ 连通，前面章节建立的 Böttcher 径向测度已有相同分布 Laplace（非首一情形可先经线性伸缩归一化），所以它与本章构造一致。

## 110.4 一般填充 Julia 集的平衡测度与容量

对任意支撑于 $K$ 的概率 $\nu$，第109章使用的对数能量记号仍为 $\mathcal E(\nu)=\iint\log|z-w|\,d\nu(z)d\nu(w)$。由上节 $U_\mu=-c$ 在 $K$ 上处处成立，得到

$$
\mathcal E(\mu)=-c,\qquad
\mathcal E(\nu,\mu)=-c.
$$

两式中对数正部因为紧支撑而积分有限，负部由固定内层积分为有限常数及 Tonelli 得有限。若 $\mathcal E(\nu)=-\infty$，当然不能优于 $\mu$；若 $\mathcal E(\nu)$ 有限，符号测度 $\sigma=\nu-\mu$ 总质量为零，三个正配对均有限，可使用第109章的平滑 Dirichlet 能量证明（该部分完全不依赖支撑连通）。展开可得

$$
\mathcal E(\sigma)=\mathcal E(\nu)-c+2c=\mathcal E(\nu)+c\le0,
$$

等号仅在 $\sigma=0$。所以 $\mu$ 是唯一的平衡概率，最大能量为 $-c$。按对数容量的定义，

$$
\boxed{\operatorname{cap}(K)=e^{-c}=|a_d|^{-1/(d-1)}.}
$$

由于 $\mu$ 支撑于 $J$，同样得到 $\operatorname{cap}(J)=\operatorname{cap}(K)$。因此即使填充集是断开的、多数开连通分支消失，容量仍完全由最高次系数和次数决定，而不必计算所有分支的边界。

## 110.5 习题

<div data-mb-exercise="ch110-ex01">

证明一般多项式的逃逸 Green 函数次调和，以及其分布 Laplace 测度正、有限且支撑在 Julia 边界。

</div>

<div data-mb-exercise="ch110-ex02">

对紧支撑有限测度 $\mu$ 的对数位势，证明其无穷远增长为 $m\log|z|+O(|z|^{-1})$。应用 Weyl 引理与大圆平均证明本章构造的测度总质量为一。

</div>

<div data-mb-exercise="ch110-ex03">

由调和差的无穷远极限和 Liouville 定理建立 $U=G-c$ 的几乎处处公式，再借圆盘平均证明逐点公式和无原子性。

</div>

<div data-mb-exercise="ch110-ex04">

利用第109章的零质量符号能量定理证明任意填充 Julia 集的唯一平衡概率、对数容量和 Julia 边界的相同容量。

</div>

<div data-mb-exercise="ch110-ex05">

对 $p(z)=z^2+3$，直接验证唯一临界点零的轨道逃逸，使用第98章连通判据说明填充集不连通；然后计算其对数容量及 Green 测度的能量。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十章)
