# 习题解答

## 第一章　应变梯度怎样改变变分方程和端部条件

<div data-mb-solution="solution-gradient-bar-polynomial-tractions" data-mb-for="gradient-bar-polynomial-tractions">

**1.1　解。** 先求导：

$$
u'=2x-6x^2+4x^3,\quad u''=2-12x+12x^2,\quad
u'''=-12+24x,\quad u''''=24 .
$$

于是 $f=E(-2+12x-12x^2+24\ell^2)$。两端 $u'=0,u''=2$，而 $u'''(0)=-12,u'''(1)=12$，所以 $T(0)=12E\ell^2$、$T(1)=-12E\ell^2$、$M(0)=M(1)=2E\ell^2$。若应变自由且没有端部外功，自然条件要求两端 $M=0$，故该位移不满足所给端部问题。

</div>

<div data-mb-solution="solution-gradient-bar-cauchy-linear-minimum" data-mb-for="gradient-bar-cauchy-linear-minimum">

**1.2　解。** $D=\int_0^L u'\,dx$，故 $D^2\le L\int_0^L(u')^2dx$。梯度项非负，所以 $\mathcal J(u)\ge ED^2/(2L)$。取等要求 $u'$ 为常数，并使 $u''=0$。按端点位移，唯一位移是 $u(x)=Dx/L$，实际能量恰等于下界。

</div>

<div data-mb-solution="solution-gradient-bar-free-compatibility" data-mb-for="gradient-bar-free-compatibility">

**1.3　解。** 两端自由时 $v=1$ 是可容许变分。在弱方程左边，两项因 $v'=v''=0$ 而为零，故右边必须满足 $\int_0^L f\,dx=0$。若该条件成立，$\mathcal J(u+c)=\mathcal J(u)-c\int_0^L f=\mathcal J(u)$。弱方程左边也只含位移的导数，因此将任一平衡加常数后仍满足同一平衡条件。

</div>

<div data-mb-solution="solution-gradient-bar-one-clamped-one-free" data-mb-for="gradient-bar-one-clamped-one-free">

**1.4　解。** 左端夹持使 $v(0)=v'(0)=0$。右端的 $v(L)$、$v'(L)$ 均可独立选取。内部方程成立后，(1.2) 剩下 $T(L)v(L)+M(L)v'(L)$，无端部外功时必须对所有试验迹为零，故 $T(L)=M(L)=0$。

</div>

<div data-mb-solution="solution-gradient-bar-variable-coefficients" data-mb-for="gradient-bar-variable-coefficients">

**1.5　解。** 一次变分的内能部分为 $\int_0^L(Au'v'+Bu''v'')dx$。前项分部积分一次，后项先把导数从 $v''$ 移到 $Bu''$，再分部积分一次，得到

$$
\int_0^L\bigl(-(Au')'+(Bu'')''\bigr)v\,dx
+\big[(Au'-(Bu'')')v+Bu''v'\big]_0^L.
$$

因此内部平衡方程为 $-(Au')'+(Bu'')''=f$，端部系数分别为 $T=Au'-(Bu'')'$ 与 $M=Bu''$。在左端按括号的下端符号取反。

</div>

## 第二章　周期杆的高频响应和经典极限

<div data-mb-solution="solution-gradient-periodic-single-mode" data-mb-for="gradient-periodic-single-mode">

**2.1　解。** 唯一有载荷的波数是 $k=\pm3$。应变梯度模型的分母是 $2\cdot 3^2(1+(3/3)^2)=36$，经典模型的分母是 $2\cdot3^2=18$。所以 $u_\ell(x)=\tfrac19\cos(3x)$，$u_0(x)=\tfrac29\cos(3x)$，振幅之比为 $1/2$。

</div>

<div data-mb-solution="solution-gradient-periodic-nonzero-mean" data-mb-for="gradient-periodic-nonzero-mean">

**2.2　解。** 在 Fourier 零模处，$-u''$ 与 $u''''$ 的系数都为零，但 $\widehat f_0=1$，所以零模方程矛盾。等价地，在一个周期上积分，两个导数项的积分都因为相应迹周期匹配而为零，右边积分为 $2\pi$，也不可能相等。

</div>

<div data-mb-solution="solution-gradient-periodic-second-derivative-worst-case" data-mb-for="gradient-periodic-second-derivative-worst-case">

**2.3　解。** 用 $f_k=\sqrt2\cos(kx)$，$k=1,2,\ldots$；相对于本章归一化积分，其范数为一。对所有这些载荷，二阶误差范数为 $\ell^2 k^2/[E(1+\ell^2k^2)]$，当 $k\to\infty$ 趋于 $1/E$。此处载荷随 $k$ 改变，且 $\ell$ 保持固定。定理 2.1 的收敛则是先固定同一个 $f$，再令 $\ell\downarrow0$，适用的量词次序不同。

</div>

<div data-mb-solution="solution-gradient-periodic-load-regularity" data-mb-for="gradient-periodic-load-regularity">

**2.4　解。** 二阶差值的乘子为 $\ell^2k^2/[E(1+\ell^2k^2)]$。置 $x=\ell|k|$，由 $(x-1)^2\ge0$ 有 $x^2/(1+x^2)\le x/2$，所以

$$
|\widehat{(u_\ell-u_0)''}_k|\le \frac{\ell}{2E}|k\widehat f_k|.
$$

取平方和并用 Parseval 恒等式，得到 $\|(u_\ell-u_0)''\|_2\le\ell\|f'\|_2/(2E)$。

</div>

<div data-mb-solution="solution-gradient-periodic-sharp-first-derivative" data-mb-for="gradient-periodic-sharp-first-derivative">

**2.5　解。** 取 $f=\cos(Nx)$。非零系数只在 $k=\pm N$，而 $\ell|k|=1$。两项的一阶差值乘子的模均为 $(\ell/E)/(1+1^2)=\ell/(2E)$，逐项取到定理 2.1 的估计，故整个范数也恰好取等。

</div>

## 第三章　夹持端的边界层和轴向刚度

<div data-mb-solution="solution-gradient-clamped-free-energy-ratio" data-mb-for="gradient-clamped-free-energy-ratio">

**3.1　解。** 两个最小能量分别为 $ED^2/(2P)$ 与 $ED^2/(2L)$，比值为 $L/P$。若 $L=2\ell$，有 $P=2\ell(1-\tanh 1)$，所以比值为 $1/(1-\tanh 1)>1$。夹持的最小能量更大。

</div>

<div data-mb-solution="solution-gradient-clamped-midpoint-maximum" data-mb-for="gradient-clamped-midpoint-maximum">

**3.2　解。** $D>0$ 使 $c>0$。在内部有 $|x-L/2|<L/2$，而双曲余弦是偶函数，且在非负轴上严格递增，所以括号内为正。双曲余弦的分子在 $x=L/2$ 最小，取 $1$，故最大应变为 $c(1-1/\cosh(L/(2\ell)))$。

</div>

<div data-mb-solution="solution-gradient-clamped-layer-bound" data-mb-for="gradient-clamped-layer-bound">

**3.3　解。** 分子分母按双曲余弦定义展开，再同除以 $e^{L/(2\ell)}$，得到

$$
\frac{\cosh((x-L/2)/\ell)}{\cosh(L/(2\ell))}
=\frac{e^{-x/\ell}+e^{-(L-x)/\ell}}{1+e^{-L/\ell}}.
$$

当 $x\ge d$、$L-x\ge d$，分子至多是 $2e^{-d/\ell}$，分母至少为一。乘以 $|c|$ 即得所求估计。

</div>

<div data-mb-solution="solution-gradient-clamped-large-length-limit" data-mb-for="gradient-clamped-large-length-limit">

**3.4　解。** 令 $z=L/(2\ell)$。因为 $z-\tanh z=z^3/3+O(z^5)$，有 $P=2\ell(z-\tanh z)\sim L^3/(12\ell^2)$。定理 3.1 给 $w(L/2)=D(1-\operatorname{sech}z)/P$，而 $1-\operatorname{sech}z=z^2/2+O(z^4)$。将主项相除，得到 $w(L/2)\to 3D/(2L)$。全剖面公式在中点为 $6D(L/2)^2/L^3=3D/(2L)$，与之相同。

</div>

<div data-mb-solution="solution-gradient-clamped-end-reactions" data-mb-for="gradient-clamped-end-reactions">

**3.5　解。** 由 $u''=w'$ 与 (3.1)，

$$
M(x)=-E\ell c\frac{\sinh((x-L/2)/\ell)}{\cosh(L/(2\ell))}.
$$

令 $q=E\ell c\tanh(L/(2\ell))$，则 $M(0)=q,M(L)=-q$，内部轴向力为 $T=Ec$。因此右端广义反力的两个配对系数是 $(Ec,-q)$，左端因取上下端之差，系数为 $(-Ec,-q)$。

</div>
