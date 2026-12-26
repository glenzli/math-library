# 第二章　途中重置会怎样改变首达时间

在重置点右边放一个目标，记录粒子第一次真正到达它的时刻。时钟响起前，粒子可能已经走到目标附近，也可能一直往左走。每次响铃都会丢掉这段位置记录，再从重置点出发。要计算总耗时，需要同时保留单次尝试持续多久、它是否成功两条信息。它们在同一轮里相关，但下一轮用的时钟和布朗增量又是新的。

## 2.1　把首达问题分成独立的尝试

设一次不重置尝试的完成时间为 $T\in[0,\infty]$。给每次尝试一个独立的指数时限 $J$，速率为 $r>0$。每一轮独立重抽一对 $(T,J)$，其中 $T$ 与 $J$ 独立。若 $T<J$，则在当前尝试成功。否则在时间 $J$ 重置并开始下一次。因为 $J$ 的分布连续且有限，$T=J$ 的概率为零。把直到第一次成功的总耗时记作 $T_r$，若从未成功则记为 $+\infty$。对 $u>0$ 定义 $\varphi(u)=\mathbb E e^{-uT}$，这里 $e^{-u\cdot\infty}=0$。

在上一章的布朗模型里，一轮尝试可以用一条新的标准布朗路径构造。给定全部重置时刻时，全局布朗运动在不相交的时间段上的增量相互独立，每段的律与从零开始的新布朗运动在给定长度上的律相同。因此使用独立的新路径，并在期限处舍弃剩余部分，可以得到同一个重置首达问题。对本章的目标 $x_0+a$（$a>0$），每轮都从 $x_0$ 开始，两次重置间的完成时间由布朗增量首次到达 $a$ 决定。

**命题 2.1（总耗时的 Laplace 变换）。** 若 $\varphi(r)>0$，则 $T_r<\infty$ 几乎必然。对 $s\ge0$，有
$$
\mathbb E e^{-sT_r}=
\frac{(r+s)\varphi(r+s)}{s+r\varphi(r+s)},\qquad
\mathbb E T_r=\frac{1-\varphi(r)}{r\varphi(r)}.
\tag{2.1}
$$

**证明。** 在给定 $T$ 的条件下，本次成功的概率为 $e^{-rT}$。因此单次成功概率是 $\varphi(r)$，独立重复的第一次成功编号是几何随机变量。各轮都在有限的期限 $J$ 内结束，故 $T_r$ 几乎必然有限。记 $D=T\wedge J$。成功、失败的加权贡献分别为
$$
\begin{aligned}
c(s)&=\mathbb E[e^{-sD}\mathbf1_{\{T<J\}}]=\varphi(r+s),\\
d(s)&=\mathbb E[e^{-sD}\mathbf1_{\{J<T\}}]
=\int_0^\infty r e^{-(r+s)t}\mathbb P(T>t)\,\mathrm dt
=\frac r{r+s}\bigl(1-\varphi(r+s)\bigr).
\end{aligned}
$$
最后一个积分恒等式由对非负量 $\int_0^T e^{-(r+s)t}\,\mathrm dt$ 求期望得到，允许 $T=\infty$。如果第一次成功前共有 $j$ 次失败，该部分对变换的贡献为 $d(s)^j c(s)$，因为每轮独立。按 $j\ge0$ 求和，且 $d(s)\le d(0)=1-\varphi(r)<1$，得到 $c(s)/(1-d(s))$，即式（2.1）的第一个公式。

对 $s>0$，将 $1-\mathbb E e^{-sT_r}$ 除以 $s$，由变换得到 $(1-\varphi(r+s))/(s+r\varphi(r+s))$。原表达式也等于 $\mathbb E\int_0^{T_r}e^{-su}\,\mathrm du$。当 $s\downarrow0$，由单调收敛与 $\varphi$ 在正参数处的连续性，即得平均总耗时。这个均值也与《更新论》中指数截止的[平均代价公式](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/renewal-theory/41_random_and_adaptive_restart_deadlines_and_small_rate_effects.md)在没有重置延迟时一致。

## 2.2　布朗目标的首达变换

**命题 2.2（没有重置的首达时间）。** 令 $Y_t=\sigma B_t$，$a>0$，$T=\inf\{t\ge0:Y_t=a\}$。对 $u>0$，
$$
\varphi(u)=\exp\!\left(-\frac{a\sqrt{2u}}{\sigma}\right).
\tag{2.2}
$$
从零出发时，$T$ 几乎必然有限，但 $\mathbb ET=\infty$。

**证明。** 写 $\lambda=\sqrt{2u}/\sigma$、$f(y)=e^{\lambda(y-a)}$，于是 $(\sigma^2/2)f''=uf$。对 $e^{-ut}f(Y_t)$ 在 $T\wedge t$ 以前用 [Itô 公式与停止积分](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/stochastic-calculus/08_stopped_integrals_local_martingales.md)。漂移项因上式抵消，随机项系数为 $\sigma e^{-uv} f'(Y_v)$（$v\le T\wedge t$），它的模至多为 $\sigma\lambda$，所以在每个确定的有限时段内平方可积，随机积分期望为零。由此 $\mathbb E[e^{-u(T\wedge t)}f(Y_{T\wedge t})]=f(0)=e^{-\lambda a}$。

被积量始终不超过 $1$。当 $T<\infty$，它最终等于 $e^{-uT}$。当 $T=\infty$，$Y_t<a$，它至多为 $e^{-ut}$ 并趋于零。令 $t\to\infty$，控制收敛给出式（2.2）。由单调收敛，$\mathbb P(T<\infty)=\lim_{u\downarrow0}\varphi(u)=1$。同样，由 $\mathbb E T=\lim_{u\downarrow0}(1-\varphi(u))/u$，其无穷性来自 $1-e^{-a\sqrt{2u}/\sigma}$ 与 $\sqrt u$ 成正比的首项。

## 2.3　随重置率变化的均值和最优点

由式（2.1）和（2.2），布朗目标在速率 $r>0$ 的重置下平均首达时间有限，且
$$
\mathbb E T_r=\frac{e^{a\sqrt{2r}/\sigma}-1}{r}.
$$
例如 $a=\sigma=1$ 且 $r=(\log2)^2/2$ 时，单次成功率为 $1/2$，平均首达时间为 $2/(\log2)^2$。同一速率对应的未吸收稳态在距离 $a$ 之外的概率也为 $1/2$，因为上一章的双边尾概率恰为 $e^{-a\sqrt{2r}/\sigma}$。这两个概率分别由一次尝试的首达与未吸收过程的位置给出。

**定理 2.3（最优常数重置率）。** 在所有 $r>0$ 中，布朗首达平均时间在唯一的速率 $r_*=\sigma^2 z_*^2/(2a^2)$ 处最小，其中 $z_*>0$ 是
$$
z-2+2e^{-z}=0
\tag{2.3}
$$
的唯一正根。

**证明。** 令 $z=a\sqrt{2r}/\sigma>0$，平均时间等于 $(2a^2/\sigma^2)(e^z-1)/z^2$。它在 $z\downarrow0$ 时因 $e^z-1\sim z$ 而趋于无穷，在 $z\to\infty$ 时也趋于无穷。导数的符号为 $h(z)=z-2+2e^{-z}$ 的符号。这个函数满足 $h(0)=0$，其导数 $1-2e^{-z}$ 在 $(0,\log2)$ 为负，随后为正。又有 $h(2)>0$，故 $h$ 在 $(\log2,2)$ 恰有一个根，且在这个根前后依次为负和正。于是平均时间先降后升，最优值唯一。这里比较的是互相独立、速率恒定的指数重置钟。若允许时钟观察轨迹后再重置，需重新陈述可用的信息和可选规则。

## 习题

<div data-mb-exercise="reset-02-01">

**2.1　完成时间固定。** 若每次没有重置时都需恰好 $b>0$ 才完成，求 $T_r$ 的 Laplace 变换以及 $\mathbb P(T_r=b)$。比较有重置和无重置的平均时间。

</div>

<div data-mb-exercise="reset-02-02">

**2.2　完成时间本来就是指数分布。** 若每次没有重置的完成时间服从速率 $\rho>0$ 的指数分布，求 $\mathbb E e^{-sT_r}$。再从给定时钟后各段独立存活的概率出发，证明 $T_r$ 仍服从速率 $\rho$ 的指数分布。

</div>

<div data-mb-exercise="reset-02-03">

**2.3　同时记录失败次数。** 记 $F$ 为第一次成功前的失败轮数。在命题 2.1 的条件下，对 $0\le v\le1$、$s\ge0$ 求 $\mathbb E[v^F e^{-sT_r}]$，其中 $v^0=1$。在 $s=0$ 时求 $\mathbb E F$，再代入 $a=\sigma=1$ 且 $r=(\log2)^2/2$ 的布朗模型。

</div>

<div data-mb-exercise="reset-02-04">

**2.4　首达时间的二阶矩。** 在命题 2.1 的条件下，先用每轮耗时至多为指数期限以及到达该轮的几何尾，证明 $T_r$ 平方可积。再在 $s=0$ 处展开式（2.1），求 $\mathbb E T_r^2$。当布朗参数 $a=\sigma=1$、$r=(\log2)^2/2$ 时，计算 $\operatorname{Var}(T_r)$。

</div>

<div data-mb-exercise="reset-02-05">

**2.5　首轮从另一处出发。** 取目标 $y>x_0$、初始点 $x<y$，每次重置仍回到 $x_0$。设 $\varphi_x(r)=e^{-(y-x)\sqrt{2r}/\sigma}$，$\varphi_{x_0}(r)$ 同样定义。将首轮耗时和失败后的新过程分开，求这次从 $x$ 发出的平均首达时间。讨论当 $x$ 逐渐靠近 $y$ 时平均时间的变化。

</div>
