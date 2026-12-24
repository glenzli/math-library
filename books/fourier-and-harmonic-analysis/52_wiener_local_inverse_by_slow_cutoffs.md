# 第五十二章　Wiener 局部逆与慢变化截断

一个可积函数的 Fourier 变换如果在某个点不为零，那一小段频率就可以逐点取倒数。问题在于：取倒数以后还能否由某个可积函数的 Fourier 变换表示？不能直接把连续频率函数的倒数写成可积函数。真正可以使用的是一个局部化结构：先把某段不为零的频率限制在小邻域，将相应的物理空间核拉得足够宽，再在卷积代数中求一个小扰动的逆。

## 52.1 在卷积代数里暂时加一个单位

使用 [实线 Fourier 变换](06_real_line_fourier_transform_and_convolution.md) 的约定

$$
\widehat f(\xi)=\int_{\mathbb R} f(x)e^{-2\pi i x\xi}\,dx.
$$

$L^1(\mathbb R)$ 关于卷积封闭，且 $\|f*g\|_1\le\|f\|_1\|g\|_1$。但卷积的单位应为 Dirac 质量 $\delta_0$，并非一个 $L^1$ 函数。于是暂时考察形如 $a\delta_0+g(x)\,dx$ 的测度，赋范数 $|a|+\|g\|_1$，按卷积相乘。它是一个有单位的 Banach 代数。

若 $a\ne0$、$\|g\|_1<|a|$，则几何级数形式的卷积逆

$$
(a\delta_0+g)^{-1}
=a^{-1}\sum_{k=0}^{\infty}(-g/a)^{*k}
$$

绝对收敛于这个代数；第零次幂为 $\delta_0$。用有限几何和相乘再取极限即核对逆关系，且逆的范数不超过 $1/(|a|-\|g\|_1)$。对这种代数元素，Fourier 变换仍为 $a+\widehat g$，卷积变成逐点乘积。

## 52.2 缓慢变化的核把卷积变成近似标量乘法

取 $\chi\in C_c^\infty(\mathbb R)$ 且在零点的某个邻域等于一。令 $\phi$ 为它的逆 Fourier 变换，则 $\phi$ 是 Schwartz 函数，$\widehat\phi=\chi$、$\int\phi=1$。定义 $\phi_\varepsilon(x)=\varepsilon\phi(\varepsilon x)$。它在实空间被拉宽，而频率空间有

$$
\widehat{\phi_\varepsilon}(\xi)=\chi(\xi/\varepsilon).
$$

特别地，它只在一个随 $\varepsilon$ 缩小的频带非零，并在更小的零点邻域恒为一。对固定 $f\in L^1$，记 $a=\widehat f(0)=\int f$。根据卷积的定义，

$$
\|f*\phi_\varepsilon-a\phi_\varepsilon\|_1
\le \int_{\mathbb R}|f(y)|\|\tau_y\phi_\varepsilon-\phi_\varepsilon\|_1\,dy.
$$

换元给 $\|\tau_y\phi_\varepsilon-\phi_\varepsilon\|_1=\|\tau_{\varepsilon y}\phi-\phi\|_1$，由平移连续性，对每个固定 $y$ 趋零，又被 $2\|\phi\|_1$ 控制。于是支配收敛给左侧趋零。这不是通常把核缩小来逼近恒等卷积；恰恰相反，这里让一个核变化足够慢，使卷积近似为总质量乘上这个核。

## 52.3 在非零频率附近实现倒数

**局部逆引理。** 若 $f\in L^1(\mathbb R)$、$\widehat f(\xi_0)\ne0$，则存在 $h\in L^1(\mathbb R)$，使 $\widehat h(\xi)\widehat f(\xi)=1$ 在 $\xi_0$ 的某个邻域上成立。

先取 $\xi_0=0$，所以 $a=\int f\ne0$。由 52.2 选小 $\varepsilon$ 使 $\|f*\phi_\varepsilon-a\phi_\varepsilon\|_1<|a|$。设

$$
u=a\delta_0+f*\phi_\varepsilon-a\phi_\varepsilon.
$$

它有逆 $v$，且 $\widehat u=a+(\widehat f-a)\widehat{\phi_\varepsilon}$。在 $\widehat{\phi_\varepsilon}=1$ 的邻域内，恰有 $\widehat u=\widehat f$。故此处 $\widehat v\widehat f=1$。为了得到真正的 $L^1$ 函数而不是带 $\delta_0$ 的元素，取 $h=v*\phi_\varepsilon$；它属于 $L^1$，而在上述邻域仍有 $\widehat h=\widehat v$。这就完成零频率情形。

对于任意 $\xi_0$，先令 $f_0(x)=e^{-2\pi i x\xi_0}f(x)$，则 $\widehat f_0(\eta)=\widehat f(\eta+\xi_0)$。将上面引理应用到 $f_0$ 得 $h_0$，再置 $h(x)=e^{2\pi i x\xi_0}h_0(x)$，即可将局部逆移回原频率。

## 52.4 局部倒数不能直接升级为全局倒数

即使 $\widehat f$ 在实线上处处非零，也因 Riemann–Lebesgue 性质，在无穷远趋于零。因此不可能有一个 $L^1$ 函数 $h$ 满足 $\widehat h\widehat f\equiv1$，因为它们都在无穷远趋零。局部逆只保证一个可控频带上的一；频率位置不同，所得逆核通常也不同。下一章将利用有限频带可以被有限个这样的邻域覆盖，证明由 $f$ 的平移生成的闭空间足以逼近整个 $L^1$。

## 52.5 习题

<div data-mb-exercise="ch52-ex01">

计算 $f(x)=\tfrac12e^{-|x|}$ 的 Fourier 变换，并验证在任何实频率附近都可使用局部逆引理。

</div>

<div data-mb-exercise="ch52-ex02">

若 $\widehat\phi=\chi$ 且 $\chi=1$ 于 $[-1,1]$，$\chi=0$ 于 $[-2,2]$ 之外，计算 $\widehat{\phi_\varepsilon}$ 的两层频带。再说明 $\|\tau_y\phi_\varepsilon-\phi_\varepsilon\|_1$ 当 $\varepsilon\downarrow0$ 的极限。

</div>

<div data-mb-exercise="ch52-ex03">

设 $a\ne0$ 且 $\|g\|_1\le|a|/2$。由卷积几何级数证明逆 $(a\delta_0+g)^{-1}$ 的范数不超过 $2/|a|$，并给有限截断逆的余项界。

</div>

<div data-mb-exercise="ch52-ex04">

对任意 $\xi_0$，逐步核对从 $f$ 到 $f_0$、从 $h_0$ 回到 $h$ 的调制符号。为何不能两次都用同一个负号调制？

</div>

<div data-mb-exercise="ch52-ex05">

证明若 $\widehat f(\xi_0)=0$，不可能存在 $h\in L^1$ 使 $\widehat h\widehat f=1$ 在 $\xi_0$ 的邻域上成立。若 $\widehat f$ 处处非零，说明全局逆仍不可能。

</div>

[本章习题解答](SOLUTIONS.md#第五十二章)
