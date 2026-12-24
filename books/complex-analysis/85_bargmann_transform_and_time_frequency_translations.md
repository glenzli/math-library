# 第八十五章　Bargmann 变换与时频平移

实轴上的 Hermite 函数按次数排成正交基，Fock 空间里的归一化单项式也是如此。让两列基逐项对应就得到一个酉变换；积分核随后能把实轴上的微分、平移和调制译成整函数上的操作。我们先固定归一化，再逐项检查相位，避免把位置平移和频率平移的符号弄反。

## 85.1 Hermite 基的归一化

用物理学约定定义 $H_n$：

$$
e^{2xt-t^2}=\sum_{n=0}^\infty H_n(x)\frac{t^n}{n!},
\qquad
h_n(x)=\frac{\pi^{-1/4}}{\sqrt{2^n n!}}H_n(x)e^{-x^2/2}.
$$

对两个生成函数以 $e^{-x^2}$ 为权相乘积分，完成平方，得到 $\sqrt\pi e^{2ts}$。在 $t,s=0$ 比较偏导，说明 $h_n$ 正交且归一；有限阶偏导可在积分内取，因为有界的 $t,s$ 仅在 Gauss 衰减外增加线性指数和多项式因子。

也可简短证明完备性。若 $f\in L^2(\mathbb R)$ 与每个 $h_n$ 正交，则所有 $\int f(x)x^n e^{-x^2/2}\,dx$ 为零，因为 $H_n$ 的首项为 $2^n x^n$，所以张成所有多项式。函数 $\int f(x)e^{-x^2/2}e^{wx}\,dx$ 对 $w$ 整解析，局部一致可在积分下取导数；其在零点所有 Taylor 系数均为零，故恒为零。沿虚轴就是 $L^1$ 函数 $f(x)e^{-x^2/2}$ 的 Fourier 变换。由唯一性该函数几乎处处为零，进而 $f=0$。

## 85.2 积分核如何把两列基接起来

在本章取 $\alpha=1$。定义

$$
(\mathcal Bf)(z)=\pi^{-1/4}\int_\mathbb R
e^{-x^2/2+\sqrt2 xz-z^2/2}\,f(x)\,dx.
$$

这对每个 $z$ 都收敛；对 $z$ 在紧集内，核及其任意固定阶的 $z$ 导数作为 $x$ 的函数有一致的 $L^2$ 控制。将 $t=z/\sqrt2$ 代入 Hermite 的生成式，得到核在 $x$ 上的展开 $\sum_{n\ge0}h_n(x)z^n/\sqrt{n!}$。基函数正交且 $\sum |z|^{2n}/n!=e^{|z|^2}<\infty$，故这一展开也在 $L^2(dx)$ 收敛到核：有限和逐点趋于生成函数，$L^2$ 极限有子序列几乎处处收敛，两个极限只能相同。

所以

$$
\mathcal B f(z)=\sum_{n=0}^\infty \langle f,h_n\rangle_{L^2}\frac{z^n}{\sqrt{n!}}.
$$

由 Hermite 基的完备性和 [Fock 空间的系数范数](84_gaussian_fock_space_and_coherent_kernels.md)，$\mathcal B$ 是 $L^2(\mathbb R)$ 到 $\mathcal F_1^2$ 的满酉映射，且 $\mathcal B h_n=z^n/\sqrt{n!}$。这里核里没有 $\overline z$；这是为了让输出全纯。把它改成共轭会改变输出空间。

## 85.3 梯子算子变成求导和乘法

在 Schwartz 函数上令 $A=(x+\partial_x)/\sqrt2$、$A^\dagger=(x-\partial_x)/\sqrt2$。设 $G(z,x)$ 为 85.2 的积分核，含常数 $\pi^{-1/4}$。有

$$
\partial_xG=(-x+\sqrt2 z)G,\qquad
\partial_zG=(\sqrt2 x-z)G.
$$

把 $x$ 导数分部积分（边界项由 Gauss 衰减消失），得到

$$
\mathcal B(Af)=\partial_z(\mathcal Bf),\qquad
\mathcal B(A^\dagger f)=z\,\mathcal Bf.
$$

注意这里的等号先在 Schwartz 类成立；无界算子若扩张到整个 Hilbert 空间，必须另给定义域。有限 Hermite 和足够检查每个归一化系数：对应 $\sqrt n$ 降一级和 $\sqrt{n+1}$ 升一级。

## 85.4 实轴上的平移与调制

令

$$
(U_{q,p}f)(x)=e^{ip(x-q/2)}f(x-q),\qquad
\zeta=(q-ip)/\sqrt2,\qquad q,p\in\mathbb R.
$$

换元 $x=y+q$，则 $y$ 的线性指数是 $\sqrt2 (z-\zeta)y$。其余的 $z$、$q$、$p$ 项合成

$$
\mathcal B(U_{q,p}f)(z)
=e^{z\overline\zeta-|\zeta|^2/2}(\mathcal Bf)(z-\zeta)
=T_\zeta(\mathcal Bf)(z).
$$

核用的是 $e^{+\sqrt2xz}$，调制用的是 $e^{+ipx}$，所以平移坐标确实含 $-ip$。不同书可以选相反约定，但两边需要成套改。

由 $\mathcal B h_0=1$ 可知 $\mathcal B(U_{q,p}h_0)=k_\zeta$。因此上一章的连续核恒等式转回实轴，给出

$$
\frac{1}{2\pi}\int_{\mathbb R^2}|\langle f,U_{q,p}h_0\rangle_{L^2}|^2\,dq\,dp
=\|f\|_2^2.
$$

系数 $1/(2\pi)$ 来自 $dA(\zeta)=dq\,dp/2$。也就是说，用所有位置和频率上的同一 Gauss 窗做测试，总平方强度恰是原函数的能量。

## 85.5 习题

<div data-mb-exercise="ch85-ex01">

用 $h_0(x)=\pi^{-1/4}e^{-x^2/2}$ 在积分式中直接求 $\mathcal B h_0$。如果完成平方时移到了复数中心，如何不用搬动积分路径来证明其中的复参数 Gauss 积分？

</div>

<div data-mb-exercise="ch85-ex02">

从 $H_1(x)=2x$ 写出 $h_1$，并分别用 $\mathcal B h_1=z$ 和 85.3 求出 $Ah_1$、$A^\dagger h_1$。

</div>

<div data-mb-exercise="ch85-ex03">

若 $F=\sum_{n\ge0} c_n z^n/\sqrt{n!}\in\mathcal F_1^2$，证明 $F'$ 与 $zF$ 同时属于或同时不属于 $\mathcal F_1^2$；在属于时，给出它们的范数平方之差。

</div>

<div data-mb-exercise="ch85-ex04">

分别令 $p=0$ 与 $q=0$，写出两种情况下 $\mathcal B U_{q,p} h_0$ 的式子。在各自的参数固定时，沿实轴取 $z$，指出哪一个结果是实正、哪一个可以振荡。

</div>

<div data-mb-exercise="ch85-ex05">

只用 Parseval 在一维实轴上验证 85.4 的最后一个等式：先固定 $q$ 对 $p$ 积分，再对 $q$ 积分。为什么在所需的乘积中 $L^1$ 与 $L^2$ 都够用？

</div>

[本章习题解答](SOLUTIONS.md#第八十五章)
