# 第十四章　先乘局部系数，再滤波，会多出什么

一块平滑的窗能取出信号的一段，它却不是一扇在频域里原封不动地截断的窗。若先乘窗再滤波，原本在频率 $\xi$ 的部分会被送到附近的 $\xi+\eta$，滤波器于是读到了不同值。这个频率偏移的 Taylor 展开，正好给出交换两个操作的首项和误差阶；下一章将用它决定除掉最高阶后还剩什么。

## 14.1 一个对合成足够稳定的符号类

沿用[第八章](08_pseudodifferential_symbols_and_pseudolocality.md)的 Fourier 约定，记 $\langle\xi\rangle=(1+|\xi|^2)^{1/2}$、$D_x^\alpha=(1/i)^{|\alpha|}\partial_x^\alpha$。左量子化为
$$
\operatorname{Op}(a)u(x)=(2\pi)^{-n}
\int e^{ix\cdot\xi}a(x,\xi)\widehat u(\xi)\,d\xi .
$$
为了使合成以后的阶数和空间位置都能追踪，本章用一个具体的全局符号类 $\mathcal A^m$。其中 $a(x,\xi)=a_\infty(\xi)+a_0(x,\xi)$，$a_\infty$ 满足 $|\partial_\xi^\beta a_\infty|\le C_\beta\langle\xi\rangle^{m-|\beta|}$，而 $a_0$ 满足
$$
\sup_{x,\xi}\langle x\rangle^L\langle\xi\rangle^{-m+|\beta|}
 |\partial_x^\gamma\partial_\xi^\beta a_0(x,\xi)|<\infty
\tag{14.1}
$$
对所有 $L\ge0$ 与多重指标 $\beta,\gamma$ 成立。它涵盖紧支撑的局部符号和普通 Fourier 乘子；紧支撑的修正并不必在合成后仍紧支撑，所以允许任意阶快降。$\operatorname{Op}(a)$ 保持 Schwartz 空间，因为乘子部分保持频域 Schwartz；修正部分在求任意有限次 $x$ 导数后仍可用 (14.1) 和 $\widehat u$ 的快降控制任意空间权。

**引理 14.1（Sobolev 阶数）。** 若 $a\in\mathcal A^m$，对每个 $s\in\mathbb R$，$\operatorname{Op}(a)$ 有界地把 $H^s$ 映到 $H^{s-m}$。

**证明。** 对 $a_\infty(D)$，在频域直接乘 $\langle\xi\rangle^{s-m}$ 即得。对 $a_0$，反复在 $x$ 上积分分部得 $|\widehat{a_0}_x(\eta,\xi)|\le C_N\langle\eta\rangle^{-N}\langle\xi\rangle^m$；用 (14.1) 的 $L>n$ 控制每个被积导数的 $x$ 积分。余下按第八章的频域卷积证明。关键不等式是 $\langle\xi+\eta\rangle^r\le C_r\langle\xi\rangle^r\langle\eta\rangle^{|r|}$：$r\ge0$ 时用三角估计，$r<0$ 时对 $\xi=(\xi+\eta)-\eta$ 使用相同估计再取倒数。选 $N>n+|s-m|$，由 Young 不等式得界，并从 Schwartz 空间作唯一的有界延拓。

## 14.2 右边乘一个系数的精确符号

令 $b=b_\infty+b_0(x)$，其中 $b_\infty$ 是常数，$b_0\in C_c^\infty(\mathbb R^n)$，$M_b$ 表示乘以 $b$。若 $a\in\mathcal A^m$，则在 Schwartz 空间上 $\operatorname{Op}(a)M_b=\operatorname{Op}(c)$，其中
$$
c(x,\xi)
=b_\infty a(x,\xi)
+(2\pi)^{-n}\int e^{ix\cdot\eta}a(x,\xi+\eta)\widehat b_0(\eta)\,d\eta .
\tag{14.2}
$$
这是将 $\widehat{b_0u}(\zeta)=(2\pi)^{-n}\int\widehat b_0(\zeta-\xi)\widehat u(\xi)\,d\xi$ 代入量子化公式，再置 $\eta=\zeta-\xi$ 得到。两份 Fourier 变换的快降抵消符号的多项式增长，因此这里交换两个积分有绝对收敛的依据。

**定理 14.2（右乘系数的有限展开）。** 对每个整数 $N\ge1$，
$$
c(x,\xi)=\sum_{|\alpha|<N}\frac{1}{\alpha!}\,
       (\partial_\xi^\alpha a)(x,\xi)\,D_x^\alpha b(x)+r_N(x,\xi),
\qquad r_N\in\mathcal A^{m-N}.
\tag{14.3}
$$
而且 $r_N$ 的空间无穷远乘子部分为零。因而 $c\in\mathcal A^m$，其无穷远乘子部分恰是 $b_\infty a_\infty$。

**证明。** 在 (14.2) 对 $\xi+t\eta$ 沿 $t\in[0,1]$ 作 Taylor 展开。前 $N$ 阶产生的积分
$$
(2\pi)^{-n}\int e^{ix\cdot\eta}\eta^\alpha\widehat b_0(\eta)\,d\eta
=D_x^\alpha b_0(x)
$$
正是 (14.3) 的各项；$\alpha=0$ 时再加常数贡献，$\alpha\ne0$ 时常数的导数为零。其余每项是某个 $\eta^\alpha$（$|\alpha|=N$）乘
$$
\frac{N}{\alpha!}\int_0^1(1-t)^{N-1}(\partial_\xi^\alpha a)(x,\xi+t\eta)\,dt
$$
以后与 $\widehat b_0(\eta)$ 作振荡积分。在整个 $t\in[0,1]$ 上，$\partial_x^\gamma\partial_\xi^\beta$ 导数后的这些振幅用引理中的权不等式可由 $\langle\xi\rangle^{m-N-|\beta|}$ 乘某个 $\eta$ 的固定多项式幂控制。这里若 $x$ 导数落到指数，也只是多一个 $\eta$ 因子。要补足 (14.1) 的空间权，让 $(1-\Delta_\eta)^k$ 先作用在指数上给出 $\langle x\rangle^{2k}$，再分部积分把它移到振幅上。$\eta$ 导数可能打到 $\eta^\alpha$ 或 $\widehat b_0$，也可能落到 $\xi+t\eta$ 中的符号、再改善频率阶数，并带至多一的 $t$ 因子。无论哪种情形，$\widehat b_0$ 连同其导数都快降，故积分仍得同一 $\langle\xi\rangle^{m-N-|\beta|}$ 界。$k$ 可任意大，于是余项空间快降，证明完毕。

## 14.3 交换子的阶数为什么下降

左边乘 $b$ 时，$M_b\operatorname{Op}(a)$ 的符号正是 $ba$，无需平移频率。把 (14.3) 的零阶项减去就得到
$$
[\operatorname{Op}(a),M_b]
=\operatorname{Op}\left(\tfrac{1}{i}\partial_\xi a\cdot\partial_x b+r_2\right),
\qquad r_2\in\mathcal A^{m-2}.
\tag{14.4}
$$
因此交换子比原算子低至少一阶。这说的是算子阶数的上界，不是保证首项在每一个方向都非零。更一般的符号合成历史可参读 [Kohn 与 Nirenberg 的原论文](https://doi.org/10.1002/cpa.3160180121)；这里仅证明下一章要用的右乘系数情形。

**例题 14.3（二阶微分符号的核对）。** 若 $a(\xi)=|\xi|^2$，三阶及以上的频率导数为零，展开在二阶项终止。于是 $[-\Delta,M_b]u=-2\nabla b\cdot\nabla u-(\Delta b)u$，和乘积求导完全一样。这里 $D_x=-i\partial_x$ 的因子关系决定了符号首项里的符号，不是可删的记号。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 在一维取 $A=D^2+d(x)D$，其中 $d$ 光滑且在紧集外为常数。对光滑紧支撑 $b$，分别用乘积求导和 (14.3) 求 $[A,M_b]$。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 令 $b(x)=e^{ix\cdot\eta_0}$。它一般不属于定理 14.2 假设的乘子类；不要调用定理，直接从 Fourier 移位计算 $[\operatorname{Op}(a),M_b]$ 的符号，并用一次中值积分说明固定 $\eta_0$ 下阶数仍至少降一阶。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 在一维令 $A=(1-\partial_x^2)^{-1}$、$b$ 光滑且紧支撑。求 $[A,M_b]$ 的首个非平凡符号项，指出余项阶数，以及整个交换子把 $H^{-1}$ 映到哪个 Sobolev 空间。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 若 $a=a_\infty+a_0\in\mathcal A^m$，$b=b_\infty+b_0$ 如 (14.2)，指出 $AM_b$ 和交换子的无穷远乘子部分。若 $a_\infty=b_\infty=1$，证明 $AM_b-I$ 的符号在空间无穷远处快降，但说明为何这不足以判定它在频率上任意阶平滑。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 在一维取 $a(\xi)=(1+\xi^2)^{-1}$，$b\ge0$ 非零且光滑紧支撑。用 (14.2) 计算 $c(x,0)$，说明 $c$ 不必支撑在 $b$ 的支撑中，即使 $b_\infty=0$。

</div>
