# 第二十七章　伯努利繁殖下的重尾移民与大输入批次

如果大输入并不常见，但它的规模服从幂尾，平稳过程偶尔出现极大人数时，通常是因为某一次输入特别大，还是因为许多中等批次正好堆在一起？只有单个批次的尾渐近式还不能回答：一共有无限个旧批次，随阈值增大时不能未经证明就逐项取极限再相加。本章从每条谱系只有一条可能延续的链出发，先精确算一个批次，再统一控制远处年龄层的总量。

## 单个批次：独立稀释不会改变尾指数

子代数现在服从参数 $0<m<1$ 的伯努利分布。仍采用[上一章](26_subcritical_immigration_log_moment_threshold.md)的年龄批次，给定移民数有 $B_j\mid I_j\sim\mathrm{Bin}(I_j,m^j)$。设某个 $c>0$、$\alpha>0$ 满足
$$
\mathbb P(I>x)\sim c x^{-\alpha},\qquad x\to\infty.
\tag{27.1}
$$
这里 $\sim$ 指比值趋一。尾积分给出 $\mathbb E I^\gamma<\infty$ 对每个 $0<\gamma<\alpha$，所以平稳分布 $W$ 已存在。

**引理 27.1（固定概率稀释）。** 给定 $I$，令 $Y_p\sim\mathrm{Bin}(I,p)$，其中 $p\in(0,1]$ 固定。则 $\mathbb P(Y_p>x)\sim c p^\alpha x^{-\alpha}$。

**证明。** 对任意固定 $0<\delta<1$，分别比较 $I$ 与 $(1-\delta)x/p$ 和 $(1+\delta)x/p$。若 $Ip\le(1-\delta)x$，有
$$
\mathbb E(e^{tY_p}\mid I)\le\exp\{Ip(e^t-1)\},\qquad t>0.
$$
取 $t=-\log(1-\delta)$ 作指数 Markov 界，得 $\mathbb P(Y_p>x\mid I)\le e^{x(\delta+\log(1-\delta))}$。若 $Ip\ge(1+\delta)x$，同一个矩母函数界在 $t=-\log(1+\delta)<0$ 下给 $\mathbb P(Y_p\le x\mid I)\le e^{x(\log(1+\delta)-\delta)}$。两个指数均严格为负，且界在相应的整个 $I$ 范围内一致。因此
$$
\mathbb P\big(I>(1+\delta)x/p\big)(1-e^{-c_\delta x})
\le\mathbb P(Y_p>x)
\le\mathbb P\big(I>(1-\delta)x/p\big)+e^{-c_\delta x}
$$
可取某个 $c_\delta>0$。乘 $x^\alpha$、令 $x\to\infty$ 后再让 $\delta\downarrow0$，得到所求常数。误差比较基于实数阈值，不需要 $x/p$ 为整数。

## 有限批次与无限尾项的两套估计

给定 $K\ge1$ 先看 $W_K=B_0+\cdots+B_{K-1}$。只要任一 $B_j>x$ 就有 $W_K>x$，而两个这样的事件同时发生的概率为 $O(x^{-2\alpha})$，这是独立性和引理 27.1 的结果。对上界，若 $W_K>x$ 但各项都不超过 $(1-\varepsilon)x$，最大的那项超过 $x/K$，其余项合计超过 $\varepsilon x$，故至少还有另一项超过 $\varepsilon x/(K-1)$。当 $K\ge2$ 固定，这一支的概率也是 $O(x^{-2\alpha})$；$K=1$ 直接用引理。比较 $\max_j B_j>(1-\varepsilon)x$ 和 $\max_j B_j>x$ 的尾，再让 $\varepsilon\downarrow0$，得到
$$
\lim_{x\to\infty} x^\alpha \mathbb P(W_K>x)=c\sum_{j=0}^{K-1}m^{\alpha j}.
\tag{27.2}
$$

无限和需要一个对小 $p$ 一起成立的界。取整数 $\ell>\alpha$ 和实数 $0<\gamma<\min(1,\alpha)$。对 $x\ge2\ell$，将 $\{Y_p>x\}$ 按 $I>x/p$ 或 $I\le x/p$ 拆开。第一项概率至多 $C(p/x)^\alpha$。在第二项内，若 $Y_p>x$，下降阶乘 $(Y_p)_\ell=Y_p(Y_p-1)\cdots(Y_p-\ell+1)$ 至少为 $(x/2)^\ell$。条件期望 $\mathbb E[(Y_p)_\ell\mid I]=(I)_\ell p^\ell$，由计算互异试次的有序成功组得到。又对 $y\ge1$ 有
$$
\mathbb E[I^\ell\mathbf1\{I\le y\}]
\le\int_0^y\ell u^{\ell-1}\mathbb P(I>u)\,du\le C y^{\ell-\alpha}.
$$
故第二项也至多是常数乘 $p^\alpha x^{-\alpha}$。对 $0<x<2\ell$，用 $\mathbb P(Y_p\ge1)\le\mathbb E\min(1,pI)\le p^\gamma\mathbb E I^\gamma$，并增大常数合并两段：
$$
\mathbb P(Y_p>x)\le C p^\gamma x^{-\alpha},\qquad 0<p\le1,\quad x>0.
\tag{27.3}
$$
这不是固定 $p$ 的精确渐近，而是以较弱的 $p$ 指数换来的全范围上界。

取 $m^{\gamma/\alpha}<b<1$，令 $w_j=(1-b)b^{j-K}$ 对 $j\ge K$，使 $\sum_{j\ge K}w_j=1$。若 $\sum_{j\ge K}B_j>\varepsilon x$，至少有一个 $B_j>\varepsilon x w_j$；否则逐项相加会得到相反不等式。用 (27.3) 对这些事件求和得到
$$
\mathbb P\left(\sum_{j\ge K}B_j>\varepsilon x\right)
\le
\frac{C\varepsilon^{-\alpha}}{(1-b)^\alpha(1-m^\gamma b^{-\alpha})}\,
m^{\gamma K}x^{-\alpha}.
\tag{27.4}
$$

**定理 27.2（平稳尾与批次年龄）。** 在 (27.1) 的伯努利繁殖模型中，有
$$
\mathbb P(W>x)\sim\frac{c}{1-m^\alpha}x^{-\alpha}.
$$
给定 $W>x$，恰好一个批次超过 $x$ 的概率趋一；该批次的年龄极限律在 $j=0,1,\ldots$ 的概率为 $(1-m^\alpha)m^{\alpha j}$。

**证明。** 下界用 $W\ge W_K$ 和 (27.2)。上界把 $W>x$ 包含在 $W_K>(1-\varepsilon)x$ 或后段和超过 $\varepsilon x$ 中。乘 $x^\alpha$、先取 $x\to\infty$ 的上下极限，再取 $K\to\infty$，后一支由 (27.4) 消失，余下上下界相差因子 $(1-\varepsilon)^{-\alpha}$。让 $\varepsilon\downarrow0$ 得平稳尾常数。

对固定 $K$，前 $K$ 个批次至少一个过线的尾渐近常数仍为 $c\sum_{j<K}m^{\alpha j}$，由联合界和有限的两两交项夹出。除以 $\mathbb P(W>x)$ 后令 $K\to\infty$，得到给定总量过线时至少一个批次过线的概率趋一。由独立性和 (27.3)，任意两批次同时过线的并集概率至多
$$
C^2x^{-2\alpha}\sum_{i<j}m^{\gamma(i+j)}=O(x^{-2\alpha}),
$$
除以平稳尾后趋零。对于固定年龄 $j$，引理给 $\mathbb P(B_j>x)\sim c m^{\alpha j}x^{-\alpha}$。此事件本身蕴含 $W>x$，且剔除多批次过线只改变低阶项。因此条件质量就是所述几何型概率；这些概率相加为一，因而没有质量逃向无穷年龄。

这条结论允许较旧的批次胜出。例如假如 $m^\alpha=1/2$，最大的过线批次有一半的机会不是最新输入。这里精确计算的是移民重尾、子代至多为一的模型；若单个谱系本身也能因重尾繁殖而突然变大，原因和尾常数都需要重新分解。

## 习题

<div data-mb-exercise="ch27-ex01">

设 $m=1/4$、$\alpha=1/2$、$c=2$。求平稳尾常数，及总量过线时唯一过线批次年龄为 $0$、为 $1$、至少为 $2$ 的三个极限概率。

</div>

<div data-mb-exercise="ch27-ex02">

在 (27.1) 下求出哪些正指数 $\eta$ 使 $\mathbb EW^\eta$ 有限。特别说明边界 $\eta=\alpha$，并比较 $\alpha=1$ 与 $\alpha>1$ 的平稳均值。

</div>

<div data-mb-exercise="ch27-ex03">

设 $m=1/4$、$\alpha=1$、$\gamma=1/2$，在 (27.4) 用 $b=3/4$。若 (27.3) 的常数是 $C$，算出所得误差界中的系数。

</div>

<div data-mb-exercise="ch27-ex04">

只保留最年轻的三个批次。固定 $m,\alpha$，截断总量的过线概率与全量过线概率之比趋于多少？在 $m^\alpha=4/5$ 时，保留三个批次是否足以在极限中捕获过半的过线事件？

</div>

<div data-mb-exercise="ch27-ex05">

把幂尾假设换成 $I=3$ 恒成立。设 $L$ 是当前总体所含的最老活动批次的年龄。对整数 $K\ge0$，求 $\mathbb P(L\ge K)$ 的一个几何上界，并说明为何不能沿用定理 27.2 的年龄极限结论。

</div>

## 延伸阅读

[Basrak、Kulik 与 Palmowski 的《Heavy-Tailed Branching Process with Immigration》](https://arxiv.org/abs/1207.6874) 研究更一般的重尾分支移民模型。本章利用伯努利谱系把后代数写成二项稀释，明确分出固定年龄的尾估计和对无限后段的一致估计。
