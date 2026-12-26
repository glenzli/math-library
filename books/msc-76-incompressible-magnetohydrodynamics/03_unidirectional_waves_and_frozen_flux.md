# 第三章　非线性单向波与冻结磁通

线性方程里的两支 Alfvén 波由背景场带向相反方向。回到非线性方程，若让其中一支扰动恰好为零，另一支的非线性输运项也会消失。这时可以把一个任意光滑的无散形状整体平移，得到振幅不必小的精确解。

要追踪一般理想流里的磁场，还可以改用随流移动的曲面。曲面发生剪切时，法向与面积都会改变，磁场本身也在伸长。磁通守恒需要比较三者的变化，而不能把磁场在固定位置处的改变直接当作磁通的改变。

## 3.1 一支扰动为零时，非线性输运关闭

沿用周期无量纲的 Elsässer 方程，取均匀背景 $u=0$、$b=B_0$。现在不作线性化，定义完整的扰动 $w^+=z^+-B_0$、$w^-=z^-+B_0$。在等扩散 $\nu=\eta=\mu$ 时有
$$
\partial_t w^\pm\mp(B_0\cdot\nabla)w^\pm
+(w^\mp\cdot\nabla)w^\pm=-\nabla P+\mu\Delta w^\pm .
$$
$w^+,w^-$ 仍为无散场。第三项保留了完整的非线性耦合。

**命题 3.1（单向精确解）。** 在理想系统中，给定任意光滑实周期无散向量场 $F$，取 $P$ 为空间常量，则
$$
w^+(t,x)=F(x+B_0t),\qquad w^-(t,x)=0
$$
给出原非线性方程的精确解，对应 $u=w^+/2$、$b=B_0+w^+/2$。交换两支后，也有 $w^+=0$、$w^-(t,x)=F(x-B_0t)$ 的精确解，对应 $u=w^-/2$、$b=B_0-w^-/2$。

**证明。** 对第一种取法，两个乘积 $(w^-\cdot\nabla)w^+$ 和 $(w^+\cdot\nabla)w^-$ 都为零。直接求导得 $\partial_t F(x+B_0t)=(B_0\cdot\nabla)F(x+B_0t)$。压力梯度和扩散均为零，且平移保持无散，所以两式都满足。对第二种取法，两个乘积仍为零，且 $\partial_t F(x-B_0t)=-(B_0\cdot\nabla)F(x-B_0t)$，正好消去负支的背景输运。还原 $u,b$ 即得结论。$\square$

若 $\mu>0$ 且 $w^-=0$，正支仍满足线性平流扩散方程，但非平凡的平移剖面一般会改变。例如 $B_0=B\mathbf e_3$、$F=\cos x_3\,\mathbf e_1$ 时，精确的正支变为 $\exp(-\mu t)\cos(x_3+Bt)\,\mathbf e_1$。直接代入有 $\Delta(\cos x_3\,\mathbf e_1)=-\cos x_3\,\mathbf e_1$，所以这个衰减正好来自保留下来的扩散项。

两支都非零时，非线性项可能具有非零旋度。以 $B_0=\mathbf e_3$ 为例，给定 $w^+(0,x)=\sin x_2\,\mathbf e_1$、$w^-(0,x)=\sin x_1\,\mathbf e_2$。二者与 $x_3$ 无关，若只沿各自背景方向平移，这两个剖面都不会改变。可是正支的非线性项为 $\sin x_1\cos x_2\,\mathbf e_1$，它的第三个旋度分量等于 $\sin x_1\sin x_2$。周期压力梯度的旋度恒为零，无法抵消这项，因此这些初态的两支不能按原形状各自平移来解理想方程。

## 3.2 用流映射搬运磁场

令 $X(t,a)$ 为流速 $u$ 的轨道，满足 $\partial_tX(t,a)=u(t,X(t,a))$、$X(0,a)=a$，其中 $a\in\mathbb T^3$ 是流体点的初始位置。对有限时间区间上的光滑周期速度，可在实空间的周期延拓中求轨道，再取模。周期延拓光滑且在有限时间内有界、空间导数也有界，正向和反向常微分方程都解到整个区间，给出互逆的流映射。记 $L(t,a)=D_aX(t,a)$ 为流对初始位置的导数。

流的变分方程为
$$
\partial_t L=(\nabla u)(t,X)L,\qquad L(0,a)=I.
$$
这是对光滑流取得初值导数后的方程。Jacobi 行列式公式与 $\nabla\cdot u=0$ 给出 $\partial_t\det L=(\nabla\cdot u)(t,X)\det L=0$，故 $\det L=1$。

**命题 3.2（磁场的物质传输）。** 对光滑理想解，令 $b_0(a)=b(0,a)$。则
$$
b(t,X(t,a))=L(t,a)b_0(a).
$$

**证明。** 沿轨道取导数，感应方程给出 $(\mathrm d/\mathrm dt)b(t,X)=(\nabla u)(t,X)b(t,X)$。另一方面，$L(t,a)b_0(a)$ 由变分方程满足同一线性常微分方程，而且两者初值同为 $b_0(a)$。由该线性初值问题的唯一性，二者相等。$\square$

因此轨道上的磁矢量一般会改变，它是初始矢量被流的空间导数伸长和转动后的结果。接下来要把这一矢量变化与被流带走的面积元素合起来。

## 3.3 移动曲面上的磁通守恒

**定理 3.3（冻结磁通）。** 设 $\Sigma_0$ 是由光滑正则有向参数 $a(s_1,s_2)$ 给出的一块曲面，参数区域有界，参数方向与曲面方向一致。令 $\Sigma_t=X(t,\Sigma_0)$，按同一参数次序定向。对光滑的理想不可压缩周期解，穿过 $\Sigma_t$ 的磁通 $\int_{\Sigma_t} b(t,x)\cdot\mathbf n\,\mathrm dS$ 等于初始磁通。

**证明。** 曲面被搬运后的参数式是 $X(t,a(s_1,s_2))$。它的两个切向量分别是 $L\partial_{s_1}a$、$L\partial_{s_2}a$。其叉积就是包含方向与面积的向量面积元素。由命题 3.2 和标量三重积的行列式公式，
$$
\begin{aligned}
b(t,X(t,a))\cdot\big((L\partial_{s_1}a)\times(L\partial_{s_2}a)\big)
&=\det L\,b_0(a)\cdot(\partial_{s_1}a\times\partial_{s_2}a)\\
&=b_0(a)\cdot(\partial_{s_1}a\times\partial_{s_2}a).
\end{aligned}
$$
在同一个参数区域上积分，便得到所述磁通等式。若曲面需用多块一致定向的参数片分割，可对各片分别用此式，再求和。$\square$

磁扩散破坏了命题 3.2 中的齐次轨道方程，因为沿流导数会多出 $\eta\Delta b$。可以用一个无流的精确解检验。令 $u=0$，$b(t,x)=\mathrm e^{-\eta t}\sin x_2\,\mathbf e_1$，$\eta>0$，并取总压力为零。这个场无散，磁张力 $(b\cdot\nabla)b$ 为零，而 $b_t=\eta\Delta b$。故它满足扩散系统。曲面 $x_1=0$、$0\le x_2\le\pi/2$、$0\le x_3\le1$ 随流保持原位，取法向量 $\mathbf e_1$。其磁通为
$$
\int_0^{\pi/2}\int_0^1 \mathrm e^{-\eta t}\sin x_2\,\mathrm dx_3\,\mathrm dx_2
=\mathrm e^{-\eta t},
$$
随时间严格下降。这个反例仍满足不可压缩和磁场无散，失去的是无磁扩散的物质传输关系。

## 练习

<div data-mb-exercise="mhd-exact-wave-reconstruct-fields">

**练习 3.1.** 对理想系统取 $B_0=2\mathbf e_3$、$F=(\cos x_3,\cos2x_3,0)$，令负支扰动为零。求随时间的 $u,b$，并给出令总压力为零时的原压力 $p$。

</div>

<div data-mb-exercise="mhd-exact-wave-equal-diffusion">

**练习 3.2.** 沿用练习 3.1 的背景和初值，但取 $\nu=\eta=\mu>0$。求在负支扰动保持为零的解中，正支的两个模怎样演化。计算扰动能量 $\tfrac12\int_{\mathbb T^3}(|u|^2+|b-B_0|^2)\,\mathrm dx$。

</div>

<div data-mb-exercise="mhd-counterpropagating-curl">

**练习 3.3.** 在理想方程中令 $B_0=\mathbf e_3$，取初态 $w^+=\cos x_2\,\mathbf e_1$、$w^-=\cos2x_1\,\mathbf e_2$。若让两支分别只按背景磁场的方向平移，剖面会怎样变化？通过计算一支的非线性项及其旋度，判定这个提议是否能给出精确解。

</div>

<div data-mb-exercise="mhd-moving-shear-surface">

**练习 3.4.** 取理想场 $u=\sin x_2\cos t\,\mathbf e_1$、$b=\mathbf e_2+\cos x_2\sin t\,\mathbf e_1$，总压力为零。先核对方程，再求流映射 $X(t,a)$。初始曲面是 $a_1=0$、$0\le a_2\le\pi/2$、$0\le a_3\le1$，法向为 $\mathbf e_1$。用搬运后曲面的两个切向量，直接求其磁通。

</div>

<div data-mb-exercise="mhd-resistive-flux-counterexample">

**练习 3.5.** 取 $u=0$、$b(t,x)=\mathrm e^{-4\eta t}\cos(2x_2)\,\mathbf e_1$、$\eta>0$，总压力为零。核对这是扩散系统的解。求以 $\mathbf e_1$ 定向的矩形曲面 $x_1=0$、$0\le x_2\le\pi/4$、$0\le x_3\le1$ 的磁通及其时间导数，再将该导数与 $\eta\int_{\Sigma_t}\Delta b\cdot\mathbf n\,\mathrm dS$ 比较。

</div>
