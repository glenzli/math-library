# 第一百零九章 超平面分数阶 Sobolev 迹、锐常数及最小能量延拓

上一章的 Fourier Sobolev 范数能够用二次非局部空间差分表达。现在考虑另一个基本问题：完整空间中的平方可积函数通常只按几乎处处相等定义，那么沿某个零测超平面限制函数时，结果是否由原来的空间范数控制？这里丢失的正则性不是一个任意的参数，而是由横向频率的一维积分精确决定。本章用 Fourier 变换证明正则性阈值、迹空间、最佳常数，并构造在具有指定迹的所有函数中能量最小的延拓。

## 109.1 全空间 Fourier Sobolev 阶数

设 $d\ge2$，写 $\mathbb R^d=\mathbb R^{d-1}\times\mathbb R$，物理变量 $(x,y)$、频率 $(\xi,\eta)$。对任意 $s\ge0$ 定义
$$
\|U\|_{H^s(\mathbb R^d)}^2=\int_{\mathbb R^{d-1}}\int_{\mathbb R}
(1+|\xi|^2+\eta^2)^s|\widehat U(\xi,\eta)|^2d\eta\,d\xi .
$$
采用上一章的酉 Fourier 规范。这个空间的完备性与 Schwartz 稠密性证明和上一章一样（任意固定 $s\ge0$ 的权在紧集有正的有限上下界）。对 Schwartz 函数，迹 $g(x)=U(x,0)$ 仍为 Schwartz，并由 Fourier 反演与 Fubini 得
$$
\widehat g(\xi)=(2\pi)^{-1/2}\int_{\mathbb R}\widehat U(\xi,\eta)d\eta .
$$
对一般 $H^s$ 元素，不能直接在零测集取点值；我们先在稠密光滑类证明上式控制，再以连续延拓定义迹算子。

## 109.2 锐迹不等式

令 $s>1/2$，$A(\xi)=1+|\xi|^2>0$。横向可积性为
$$
\int_{\mathbb R}(A+\eta^2)^{-s}d\eta=A^{1/2-s}I_s,\qquad
I_s=\int_{\mathbb R}(1+t^2)^{-s}dt .
$$
此积分有限恰当 $2s>1$；通过先在正半轴令 $r=t^2$，再作 Beta 积分，得
$$
I_s=\int_0^\infty r^{-1/2}(1+r)^{-s}dr
=\frac{\sqrt\pi\,\Gamma(s-1/2)}{\Gamma(s)}.
$$
对固定 $\xi$，用带权 Cauchy–Schwarz 控制 $\int\widehat U d\eta$：
$$
|\widehat g(\xi)|^2\le
\frac{I_s A^{1/2-s}}{2\pi}
\int (A+\eta^2)^s|\widehat U(\xi,\eta)|^2d\eta .
$$
乘 $A^{s-1/2}$ 并在 $\xi$ 上积分，即得
$$
\boxed{\|g\|_{H^{s-1/2}(\mathbb R^{d-1})}^2\le
\frac{I_s}{2\pi}\|U\|_{H^s(\mathbb R^d)}^2.}
$$
该估计与 Schwartz 稠密、目标空间完备一起，定义了唯一连续迹算子 $\operatorname{Tr}:H^s(\mathbb R^d)\to H^{s-1/2}(\mathbb R^{d-1})$，它在 Schwartz 类与普通限制一致。对一般 $U$，Fubini 保证横向加权能量几乎每个 $\xi$ 都有限；因此 Cauchy–Schwarz 也说明 $\widehat U(\xi,\cdot)$ 几乎处处绝对可积。由同一估计，横向积分所定义的函数是有界线性算子，且对 Schwartz 与迹一致，故它给出了所有 $H^s$ 元素的迹 Fourier 表示。

## 109.3 指定迹的最小能量延拓

对于任意 $g\in H^{s-1/2}(\mathbb R^{d-1})$，定义 Fourier 延拓
$$
\boxed{
\widehat{E_sg}(\xi,\eta)=
\frac{\sqrt{2\pi}}{I_s} A(\xi)^{s-1/2}(A(\xi)+\eta^2)^{-s}\widehat g(\xi).
}
$$
由横向积分公式，$\int\widehat{E_sg}(\xi,\eta)d\eta=\sqrt{2\pi}\widehat g(\xi)$，同时直接平方积分为
$$
\int (A+\eta^2)^s|\widehat{E_sg}|^2d\eta
=\frac{2\pi}{I_s}A^{s-1/2}|\widehat g(\xi)|^2 .
$$
故延拓属于 $H^s$、迹恰为 $g$，并且
$$
\|E_sg\|_{H^s}^2=\frac{2\pi}{I_s}\|g\|_{H^{s-1/2}}^2 .
$$
因此迹算子满射，前一节常数恰为最佳值。还可证明最小值的唯一性：若 $U$ 是另一指定迹延拓，令 $V=U-E_sg$，则 $\int\widehat V(\xi,\eta)d\eta=0$ 几乎处处。Hilbert 内积中的交叉项 $\langle E_sg,V\rangle_{H^s}$ 由 Fubini 及上式等于 $\xi$ 积分中 $\widehat g(\xi)$ 乘 $\overline{\int\widehat V d\eta}=0$ 的结果（内积绝对可积由 Cauchy–Schwarz），故
$$
\|U\|_{H^s}^2=\|E_sg\|_{H^s}^2+\|V\|_{H^s}^2 .
$$
于是只有 $V=0$ 时达到最小值。延拓公式并不要求边界函数具有额外的点态光滑性。

当 $s=1$，$I_1=\pi$，频域延拓相对横向变量为 $\sqrt{2/\pi}\sqrt A\,\widehat g/(A+\eta^2)$。由一维 Fourier 变换 $\int_{\mathbb R}e^{-a|y|}e^{-iy\eta}dy=2a/(a^2+\eta^2)$（分两半轴积分，$a>0$），可知只变换切向坐标的延拓写成
$$
\mathcal F_x(E_1g)(\xi,y)=e^{-\sqrt{1+|\xi|^2}|y|}\widehat g(\xi).
$$
它在每个半空间向内部指数衰减，且全空间能量恰 $2\|g\|_{H^{1/2}}^2$。这解释了半阶迹损失以及上下半空间同时延拓时的因子二。

## 109.4 临界与低阶的不可控性

**命题。** 若 $0\le s\le1/2$，不存在从 $H^s(\mathbb R^d)$ 到 $L^2(\mathbb R^{d-1})$ 的有界线性算子，在 Schwartz 函数上与超平面限制一致。

取非零 $\phi\in C_c^\infty(\mathbb R^{d-1})$，支撑在 $|\xi|\le1$。取 $0\le\chi\le1$ 的光滑函数，在 $|t|\le1$ 等于一、在 $|t|\ge2$ 等于零。对 $N\ge1$ 令
$$
k_N(\eta)=(1+\eta^2)^{-s}\chi(\eta/N),\qquad
\widehat U_N(\xi,\eta)=\phi(\xi)k_N(\eta).
$$
它紧支撑光滑，因此 $U_N$ 为 Schwartz。在 $\phi$ 的支撑处 $1+|\xi|^2+\eta^2\le2(1+\eta^2)$，
$$
\|U_N\|_{H^s}^2\le 2^s\|\phi\|_2^2
\int(1+\eta^2)^{-s}\chi(\eta/N)^2d\eta
\le 2^s\|\phi\|_2^2 K_N ,
\quad
K_N=\int k_N(\eta)d\eta .
$$
最后使用 $\chi^2\le\chi$。而迹频域正是 $(2\pi)^{-1/2}K_N\phi(\xi)$，从而迹的平方范数除以原函数平方范数至少为 $K_N/(2\pi 2^s)$。$K_N\ge\int_{-N}^N(1+\eta^2)^{-s}d\eta\to\infty$（临界 $s=1/2$ 为对数发散）。所以这些 Schwartz 函数的范数比无界，证得命题。这说明上一节的 $s>1/2$ 不是估计技巧造成的可以随意放宽的限制，而是在全空间平方范数下定义 $L^2$ 迹的真实门槛。

## 习题

<div data-mb-exercise="ch109-ex01">

从 Schwartz 函数的 Fourier 反演推出迹的横向积分公式，并计算横向权的 Beta 积分。

</div>
<div data-mb-exercise="ch109-ex02">

证明 $s>1/2$ 时迹算子连续扩展到 $H^s$，并解释为何一般元素不必先定义点态限制。

</div>
<div data-mb-exercise="ch109-ex03">

构造具有给定 $H^{s-1/2}$ 迹的最小能量延拓，证明其唯一性并确定锐迹常数。

</div>
<div data-mb-exercise="ch109-ex04">

当 $s=1$ 时求切向 Fourier 延拓的指数形式，并验证原能量与边界 $H^{1/2}$ 能量相差因子二。

</div>
<div data-mb-exercise="ch109-ex05">

构造临界及低阶下的 Schwartz 序列，证明 $0\le s\le1/2$ 时不存在有界的 $L^2$ 迹算子。

</div>

[本章习题解答](SOLUTIONS.md#第一百零九章)
