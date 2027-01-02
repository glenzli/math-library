# 第八十五章　Bargmann 变换、升降算子与时频平移

Hermite 函数构成实轴上平方可积函数空间的一组正交归一基，归一化单项式构成 Fock 空间的一组正交归一基。在两组基之间建立逐项对应便可定义酉变换。本章给出该变换的积分核表示，并在固定归一化及符号约定下推导微分、平移与调制的共轭公式。

## 85.1 Hermite 基的归一化

采用物理学中 Hermite 多项式的约定，定义 $H_n$：

$$
e^{2xt-t^2}=\sum_{n=0}^\infty H_n(x)\frac{t^n}{n!},
\qquad
h_n(x)=\frac{\pi^{-1/4}}{\sqrt{2^n n!}}H_n(x)e^{-x^2/2}.
$$

将两个生成函数相乘，以 $e^{-x^2}$ 为权积分并配方，得 $\sqrt\pi e^{2ts}$。在 $t,s=0$ 处比较各阶偏导数，即得 $h_n$ 系的正交归一性。有限阶偏导可与积分交换，因为有界的 $t,s$ 仅在 Gauss 衰减之外引入线性指数与多项式因子。

以下证明该函数系的完备性。若 $f\in L^2(\mathbb R)$ 与每个 $h_n$ 正交，则所有矩积分 $\int f(x)x^n e^{-x^2/2}\,dx$ 均为零，因为 $H_n$ 的首项为 $2^n x^n$，Hermite 多项式系张成全部多项式。函数 $\int f(x)e^{-x^2/2}e^{wx}\,dx$ 关于 $w$ 为整函数，且可在紧集上一致地交换微分与积分。其在原点的所有 Taylor 系数均为零，故恒等于零。该函数在虚轴上的限制对应于 $L^1$ 函数 $f(x)e^{-x^2/2}$ 的 Fourier 变换。由 Fourier 变换的唯一性定理，后者几乎处处为零，故 $f=0$。

## 85.2 Bargmann 积分核与酉映射

在本章取 $\alpha=1$。定义

$$
(\mathcal Bf)(z)=\pi^{-1/4}\int_\mathbb R
e^{-x^2/2+\sqrt2 xz-z^2/2}\,f(x)\,dx.
$$

对每个 $z$，积分均收敛；当 $z$ 取值于任一紧集时，核及其任意固定阶 $z$ 导数作为 $x$ 的函数均具有一致的 $L^2$ 控制。将 $t=z/\sqrt2$ 代入 Hermite 生成函数，得到核关于 $x$ 的展开 $\sum_{n\ge0}h_n(x)z^n/\sqrt{n!}$。由基函数的正交性及 $\sum |z|^{2n}/n!=e^{|z|^2}<\infty$，该展开亦在 $L^2(dx)$ 中收敛于积分核：有限和逐点趋于生成函数，而其 $L^2$ 极限可由几乎处处收敛的子列得到，因而与逐点极限一致。

为明确积分的全纯性，固定紧集上的界 $|z|\le R$，积分核的任意固定阶导数均可由 $C_{R,j}(1+|x|)^j e^{-x^2/2+\sqrt2 R|x|}$ 支配。这个函数平方可积；与 $|f(x)|$ 相乘后由 Cauchy–Schwarz 不等式得到可积支配，故积分定义整函数，并可在积分号内求复导数。

因此

$$
\mathcal B f(z)=\sum_{n=0}^\infty \langle f,h_n\rangle_{L^2}\frac{z^n}{\sqrt{n!}}.
$$

由 Hermite 基的完备性及[Fock 空间的系数范数](84_gaussian_fock_space_and_coherent_kernels.md)，可知 $\mathcal B$ 是从 $L^2(\mathbb R)$ 到 $\mathcal F_1^2$ 的满酉映射，且 $\mathcal B h_n=z^n/\sqrt{n!}$。积分核关于复变量全纯，故不含 $\overline z$；若将复变量替换为其共轭，所得函数一般不再全纯。

## 85.3 升降算子的共轭关系

在 Schwartz 函数上令 $A=(x+\partial_x)/\sqrt2$、$A^\dagger=(x-\partial_x)/\sqrt2$。设 $G(z,x)$ 为 85.2 的积分核，含常数 $\pi^{-1/4}$。有

$$
\partial_xG=(-x+\sqrt2 z)G,\qquad
\partial_zG=(\sqrt2 x-z)G.
$$

对 $x$ 导数项分部积分（边界项由 Gauss 衰减而消失），得

$$
\mathcal B(Af)=\partial_z(\mathcal Bf),\qquad
\mathcal B(A^\dagger f)=z\,\mathcal Bf.
$$

注意这里的等号先在 Schwartz 类成立；将这些微分、乘法运算视为 Hilbert 空间上的无界算子时，必须另行指定其稠密定义域，不能默认为整个 Hilbert 空间。比如在整函数一侧，导数与乘 $z$ 的自然最大定义域，均为系数满足 $\sum_{n\ge0}(n+1)|c_n|^2<\infty$ 的 $F=\sum_{n\ge0} c_n z^n/\sqrt{n!}$（见习题 85.3）；这是真子空间，例如 $c_n=1/(n+1)$ 给出一个不在该定义域中的 Fock 函数。有限 Hermite 和足够检查每个归一化系数：对应 $\sqrt n$ 降一级和 $\sqrt{n+1}$ 升一级。

## 85.4 实轴上的平移与调制

令

$$
(U_{q,p}f)(x)=e^{ip(x-q/2)}f(x-q),\qquad
\zeta=(q-ip)/\sqrt2,\qquad q,p\in\mathbb R.
$$

作变量替换 $x=y+q$，则关于 $y$ 的线性指数项为 $\sqrt2 (z-\zeta)y$。合并其余含 $z$、$q$、$p$ 的项，得

$$
\mathcal B(U_{q,p}f)(z)
=e^{z\overline\zeta-|\zeta|^2/2}(\mathcal Bf)(z-\zeta)
=T_\zeta(\mathcal Bf)(z).
$$

由于积分核采用 $e^{+\sqrt2xz}$，调制因子采用 $e^{+ipx}$，相应的平移坐标含 $-ip$。采用其他符号约定时，应相应地调整上述关系。

由 $\mathcal B h_0=1$ 可知 $\mathcal B(U_{q,p}h_0)=k_\zeta$。因此上一章的连续核恒等式转回实轴，给出

$$
\frac{1}{2\pi}\int_{\mathbb R^2}|\langle f,U_{q,p}h_0\rangle_{L^2}|^2\,dq\,dp
=\|f\|_2^2.
$$

系数 $1/(2\pi)$ 源于面积元变换 $dA(\zeta)=dq\,dp/2$。该恒等式表明，固定 Gauss 窗函数的时频平移系给出的内积模平方积分恰等于原函数的范数平方。

## 85.5 习题

<div data-mb-exercise="ch85-ex01">

取 $h_0(x)=\pi^{-1/4}e^{-x^2/2}$，直接由积分表示求 $\mathcal B h_0$。说明如何在保持实轴积分路径不变的条件下，证明配方后所得的复参数 Gauss 积分公式。

</div>

<div data-mb-exercise="ch85-ex02">

从 $H_1(x)=2x$ 写出 $h_1$，并分别用 $\mathcal B h_1=z$ 和 85.3 求出 $Ah_1$、$A^\dagger h_1$。

</div>

<div data-mb-exercise="ch85-ex03">

若 $F=\sum_{n\ge0} c_n z^n/\sqrt{n!}\in\mathcal F_1^2$，证明 $F'$ 与 $zF$ 同时属于或同时不属于 $\mathcal F_1^2$；在属于时，给出它们的范数平方之差。

</div>

<div data-mb-exercise="ch85-ex04">

分别令 $p=0$ 与 $q=0$，求两种情况下 $\mathcal B U_{q,p} h_0$ 的表达式。当各自的参数固定且 $z$ 取实值时，指出何者取正实值，何者可能具有振荡性。

</div>

<div data-mb-exercise="ch85-ex05">

仅利用一维实轴上的 Parseval 恒等式验证 85.4 的最后一个等式：先固定 $q$ 对 $p$ 积分，再对 $q$ 积分。验证有关乘积函数同时属于 $L^1$ 与 $L^2$。

</div>

[本章习题解答](SOLUTIONS.md#第八十五章)
