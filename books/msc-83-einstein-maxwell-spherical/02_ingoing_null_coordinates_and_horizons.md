# 第二章　内外两个根怎样在同一张入射坐标图内通过

在静态坐标中，只要 $f(r)$ 降到零，径向系数 $1/f$ 就会发散。带电时可以出现两个这样的半径，也可以让两个根并成一个。要区分坐标发散与几何问题，需要同时检查度量的逆、入射零测地线与电磁场。本章把它们全部写到同一张入射坐标图，再用归一化的 Killing 场比较两个根上的表面引力。

## 2.1　度量和电磁场在正根上都光滑

用[第一章](01_spherical_electrovac_and_charge.md)的 $f=1-2M/r+Q^2/r^2$。在外部静态区取一个局部原函数 $r_*'(r)=1/f(r)$，令 $v=t+r_*(r)$。代入 $dt=dv-dr/f$，两项 $dr^2/f$ 抵消，得到

$$
g=-f(r)\,dv^2+2\,dv\,dr+r^2d\Omega^2,\qquad
F=\frac Q{r^2}\,dr\wedge dv.
\tag{2.1}
$$

在 $(v,r)$ 坐标上的度量块和逆块分别为

$$
\begin{pmatrix}-f&1\\1&0\end{pmatrix},
\qquad
\begin{pmatrix}0&1\\1&f\end{pmatrix}.
\tag{2.2}
$$

块行列式恒为 $-1$，所以这个二维块始终有一正一负两个方向。对 $r>0$，球面部分也光滑，于是 (2.1) 给出了跨越任意正根的 Lorentz 度量与二形式。在固定的球面坐标补丁内，Einstein–Maxwell 方程各分量按 (2.1)–(2.2) 计算都是 $r$ 的有理函数，在 $r>0$ 无极点。它们在外部开区间成立，乘以公共分母后是多项式恒等式，故也在这张图的其余 $r>0$ 处成立。

由 (2.2)，$g^{-1}(dv,dv)=0$，所以 $v=\mathrm{const}$ 是零超曲面。取 $v,\theta,\phi$ 固定并让 $r$ 随仿射参数线性减少，则切向为 $-\partial_r$；它是零向量，且 $\Gamma^\mu_{rr}=0$，故曲线是入射径向零测地线。为明确未来向，可以取光滑类时单位场 $U=\partial_v+(f-1)\partial_r/2$ 来定时向。直接算得 $g(U,U)=-1$ 和 $g(U,-\partial_r)=-1$。因此这族零测地线在有限仿射参数内通过任意正根，包括重根。相较之下，练习 1.2 的 $R_{\mu\nu}R^{\mu\nu}=4Q^4/r^8$ 在 $Q\ne0$ 时随 $r\downarrow0$ 发散。

## 2.2　根的分类与带符号的表面引力

固定 $M>0$。当 $0<|Q|<M$，两正根为

$$
r_\pm=M\pm\sqrt{M^2-Q^2},\qquad
f(r)=\frac{(r-r_+)(r-r_-)}{r^2}.
\tag{2.3}
$$

由两个线性因子的符号，$f$ 在两根之间为负，在两根外侧为正。当 $|Q|=M$，只剩一个正双根 $r=M$，且 $f=(1-M/r)^2$。当 $|Q|>M$，分子平方配方为 $(r-M)^2+Q^2-M^2>0$，故没有正根。$Q=0$ 时，$f=1-2M/r$ 在 $r>0$ 只有根 $2M$。

**命题 2.1（Killing 视界的表面引力）。** 令 $K=\partial_v$，用 $g(K,K)\to-1$ 在外部无穷远定其归一化。对 $f$ 的任一正根 $r_h$，超曲面 $r=r_h$ 是这张图中的 Killing 视界。以 $\nabla_KK=\kappa_h K$ 定义其带符号的表面引力，则

$$
\kappa_h=\frac{f'(r_h)}2,\qquad
\kappa_\pm=\frac{r_\pm-r_\mp}{2r_\pm^2}
\quad (0<|Q|<M).
\tag{2.4}
$$

**证明。** 因为 (2.1) 不显含 $v$，$K$ 是 Killing 场。由 (2.2)，$g^{-1}(dr,dr)=f$ 且 $\nabla r=\partial_v+f\partial_r$，所以在根处 $\nabla r=K$。这表明视界是零的，并且由这个 Killing 向量生成。计算连接项，

$$
\Gamma^\mu_{vv}=-\frac12g^{\mu r}\partial_r g_{vv}
=\frac{f'}2 g^{\mu r},\qquad
\nabla_KK=\frac{f'}2(\partial_v+f\partial_r).
$$

在根处得到第一式；对 (2.3) 求导，得到第二式。$\square$

以这里的同一个 $K$ 来量，外根的 $\kappa_+>0$，内根的 $\kappa_-<0$，极端双根的 $\kappa=0$。例如取 $M=5/2,Q=2$，则 $r_+=4,r_-=1$，所得带符号值为 $3/32$ 与 $-3/2$。

## 2.3　双根并合时，哪个量出现了不同的极限

简单根 $r_h$ 附近，$1/f=1/[f'(r_h)(r-r_h)]+O(1)$，所以 $r_*$ 的奇异项为 $\log|r-r_h|/f'(r_h)$。在极端情形，$1/f=r^2/(r-M)^2$，因此可以取

$$
r_*(r)=r+2M\log|r-M|-\frac{M^2}{r-M}+C .
$$

双根除了对数项还有极点；这两种坐标原函数在视界处的发散都已在 (2.1) 的度量中消去。若固定 $M$ 并从 $|Q|<M$ 取极限，则 $r_\pm\to M$，(2.4) 的两个带符号值都趋向零。在共同的 $(v,r)$ 变量中，(2.1) 的系数及其导数在 $r>0$ 的每个紧坐标集上收敛到极端形式。这与入射零测地线的穿越相容。[第三章](03_neutral_null_orbits_and_critical_impact.md)会用这些根的位置确定外部圆形零测地线。

## 习题

<div data-mb-exercise="ingoing-chart-inverse-and-electrical-contraction">

**2.1　直接用入射图计算电场不变量。** 用 (2.1)–(2.2) 升高 $F$ 的两个指标，求 $F^{rv}$ 和 $F_{\alpha\beta}F^{\alpha\beta}$。说明在 $r_h>0$ 处哪些因子经过了抵消。

</div>

<div data-mb-exercise="affine-ingoing-rays-cross-both-roots">

**2.2　逐项核对入射曲线是仿射零测地线。** 令 $r=r_0-\lambda$ 而 $v,\theta,\phi$ 固定。用 $g_{rr}$ 与 $\partial_rg_{r\mu}$ 计算 $\Gamma^\mu_{rr}$，判断曲线的时向，并求从 $r_0>r_+$ 到两个正根的仿射参数增量。

</div>

<div data-mb-exercise="signed-gravities-from-two-horizon-radii">

**2.3　从两个视界半径倒算。** 给定 $r_+=5,r_-=2$。求 $M,|Q|$，算出两个有符号的 $\kappa$。若使用 $\widetilde K=3K$ 作生成向量，沿同一个定义算出的两个数如何变化？

</div>

<div data-mb-exercise="extremal-tortoise-and-null-crossing">

**2.4　比较极端原函数的两项奇异部分。** 令 $M=|Q|=1$，核对 $r_*$ 的极点和对数项，并求 $r=1$ 处的表面引力。用 (2.2) 说明重根处二维度量块仍可逆。

</div>

<div data-mb-exercise="zero-charge-limit-and-disappearing-inner-root">

**2.5　电荷趋零时内根去了哪里。** 固定 $M>0$，化简 $r_-$ 以求 $\lim_{Q\to0}r_-/Q^2$。求外根和外侧表面引力的极限，再直接检查 $Q=0$ 时的正根个数。

</div>

[查看习题解答](SOLUTIONS.md#第二章)
