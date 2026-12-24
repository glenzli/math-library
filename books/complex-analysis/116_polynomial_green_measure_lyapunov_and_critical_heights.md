# 第一百一十六章 多项式 Green 平衡测度的 Lyapunov 指数与临界逃逸高度

第110章在不要求填充 Julia 集连通的情况下建立了全局对数位势，第115章证明其 Green 平衡测度具有混合性和遍历性。这两条结果结合起来，可以把几乎处处的导数增长率精确化为临界点的逃逸高度之和。这个公式将长期动力学的不稳定性与 Green 函数联系起来，而且不必假定不存在临界点或 Julia 集上处处一致膨胀。我们还利用对数奇点的可积性，证明典型轨迹虽然可能任意靠近临界点，却不会无限次以固定指数速率贴近它们。

## 116.1 全局位势与对数导数积分

设 $p(z)=a_dz^d+\cdots+a_0$，$d\ge2$，以 $\mu$ 表示其 Green 平衡概率测度，$G$ 表示无穷远逃逸 Green 函数。由第110章，

$$
\int\log|z-c|\,d\mu(z)=G(c)-\frac{\log|a_d|}{d-1},\qquad c\in\mathbb C.
$$

记 $c_1,\ldots,c_{d-1}$ 为所有有限临界点，按 $p'$ 的零点重数列出。因此

$$
p'(z)=d a_d\prod_{j=1}^{d-1}(z-c_j).
$$

对于每个 $c_j$，$\log|z-c_j|$ 在紧支撑 $J$ 上有有限上界，且其积分由位势公式给出有限实数，故它的负部也可积。于是 $\log|p'|$ 属于 $L^1(\mu)$（临界点处的取值可在零测集上修改，平衡测度无原子）。逐项积分得

$$
\begin{aligned}
\chi_\mu(p)&=\int\log|p'(z)|\,d\mu(z)\\
&=\log d+\log|a_d|
+\sum_{j=1}^{d-1}\left(G(c_j)-\frac{\log|a_d|}{d-1}\right)\\
&=\boxed{\log d+\sum_{j=1}^{d-1}G(c_j)}.
\end{aligned}
$$

这就是 Green 平衡测度的 Lyapunov 指数公式。由于 $G\ge0$，它至少为 $\log d>0$。等号成立恰当全部有限临界点都在填充 Julia 集内，即所有临界轨道有界。由多项式填充集的经典连通性判据（前面关于填充 Julia 集的讨论），这也与填充集连通等价。这里临界高度的总和必须按重数计数，不能擅自改成不同临界点的集合之和。

## 116.2 几乎处处的导数增长率

第115章证明 $\mu$ 不变且遍历。由 Birkhoff 遍历定理应用于可积函数 $\log|p'|$，对 $\mu$-几乎处处的 $z$，

$$
\frac1n\sum_{k=0}^{n-1}\log|p'(p^{\circ k}(z))|\longrightarrow\chi_\mu(p).
$$

所有最终到达临界点的初始点构成可数集（有限临界点的各阶有限原像的可数并），故其 $\mu$ 质量为零。对其他初始点链式法则给

$$
\log|(p^{\circ n})'(z)|=\sum_{k=0}^{n-1}\log|p'(p^{\circ k}(z))|.
$$

因此

$$
\lim_{n\to\infty}|(p^{\circ n})'(z)|^{1/n}
=d\exp\left(\sum_{j=1}^{d-1}G(c_j)\right)
\quad\text{对 }\mu\text{-几乎处处 }z.
$$

这是一条典型轨迹结论，不意味着对每个 Julia 点都有相同指数，也不声明逐点一致的导数膨胀。

例如 $p(z)=z^d$，只有临界点零（重数 $d-1$），$G(0)=0$，$J$ 为单位圆，直接得到每个圆周点的导数模 $d^n$。又如 $p(z)=z^2-2$，临界点零先到 $-2$ 再到不动点 $2$，所以 $\chi_\mu=\log2$。但是 $z=2$ 处每次导数均为 $4$，该点的指数为 $\log4$。这具体展示了点态指数可以不同于平衡测度指数，即使填充集连通。

## 116.3 迭代和坐标变换

对任意整数 $m\ge1$，多项式 $q=p^{\circ m}$ 与 $p$ 有相同填充集和 Green 函数：看原定义中取指标为 $m$ 的倍数的子序列。故平衡测度也相同。用链式法则并利用不变性，

$$
\chi_\mu(q)=\sum_{j=0}^{m-1}\int\log|p'|\circ p^{\circ j}d\mu=m\chi_\mu(p).
$$

从临界高度公式也可核对。因 $q'(z)=\prod_{j=0}^{m-1}p'(p^{\circ j}(z))$，对于固定临界点 $c$（依重数计数）及 $j$，方程 $p^{\circ j}(z)=c$ 有 $d^j$ 个计重根，每个根的高度为 $d^{-j}G(c)$。故该因子带来的临界高度和为 $G(c)$，对所有 $j$ 和 $c$ 相加得 $m\sum_cG(c)$，次数项为 $\log(d^m)=m\log d$。

对可逆仿射变换 $A(z)=az+b$（$a\ne0$），令 $q=A\circ p\circ A^{-1}$。由于 $\log^+|A(w)|-\log^+|w|$ 全局有界，逃逸 Green 函数满足 $G_q(Az)=G_p(z)$。分布 Laplace 或位势公式给 $\mu_q=A_\#\mu_p$。临界点映为 $A(c)$ 且重数保持，从而 $\chi_{\mu_q}(q)=\chi_{\mu_p}(p)$。直接微分 $q'(Az)=p'(z)$ 也给同一结论。

## 116.4 典型轨迹不会指数贴近固定点

对于任意固定 $c\in\mathbb C$，令 $H_c(z)=\max(0,-\log|z-c|)$。上述位势公式保证 $H_c\in L^1(\mu)$。给定 $\eta>0$，非增的分布尾满足

$$
\sum_{n=1}^\infty \mu(H_c>\eta n)\le
\frac1\eta\int_0^\infty\mu(H_c>t)\,dt=\frac1\eta\int H_c\,d\mu<\infty.
$$

不变性将 $\mu(H_c\circ p^{\circ n}>\eta n)$ 化为同一尾概率。因此由 Borel–Cantelli 第一引理（不要求独立性），$\mu$-几乎每点只发生有限次 $|p^{\circ n}(z)-c|<e^{-\eta n}$。取 $\eta=1/j$ 的可数交，可得

$$
\frac1n\log^-|p^{\circ n}(z)-c|\longrightarrow0,\qquad
\log^-s=\max(0,-\log s).
$$

这对于每个固定 $c$ 成立；对有限个临界点可取共同的满测集。它不排除无穷多次缓慢靠近临界点，也不声称对不可数多个任意变化的目标点可以同时选择一个共同满测集。

## 116.5 习题

<div data-mb-exercise="ch116-ex01">

对非首一多项式 $p(z)=a z^d$（$a\ne0,d\ge2$），计算填充 Julia 集半径、Green 函数以及平衡测度的 Lyapunov 指数。核对公式中 $a$ 的消失。

</div>

<div data-mb-exercise="ch116-ex02">

对 $p(z)=z^2+c$ 且实数 $c\ge2$，证明零点逃逸，并证明

$$
\frac12\log c\le G(0)\le\frac12\log c+\frac12\log(1+1/c).
$$

进而给出 Lyapunov 指数的区间。

</div>

<div data-mb-exercise="ch116-ex03">

从导数链式因子证明 $p^{\circ m}$ 的临界高度总和是 $p$ 临界高度总和的 $m$ 倍，包括不同因子共有同一个零点的重数处理。

</div>

<div data-mb-exercise="ch116-ex04">

直接用不变性证明 $\int\log|(p^{\circ m})'|d\mu=m\int\log|p'|d\mu$，并说明为什么不需要假定导数在整个 Julia 集不为零。

</div>

<div data-mb-exercise="ch116-ex05">

由 $\log^-|p'|\in L^1(\mu)$ 与 Borel–Cantelli 引理证明对任何 $\eta>0$，几乎所有轨迹只有有限次 $|p'(p^{\circ n}(z))|<e^{-\eta n}$。比较这一结论与几乎处处导数指数公式。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十六章)
