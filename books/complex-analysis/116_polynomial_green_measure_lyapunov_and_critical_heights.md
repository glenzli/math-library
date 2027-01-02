# 第一百一十六章 多项式 Green 平衡测度的 Lyapunov 指数及临界点逃逸高度

第110章在不要求填充 Julia 集连通的情形下建立了全局对数位势公式，第115章证明了 Green 平衡测度的混合性和遍历性。结合上述结果，可将几乎处处的导数增长率表示为次数项与临界点的逃逸高度之和。该公式不要求 Julia 集不含临界点，也不要求其具有一致膨胀性。本章进一步由对数奇性的可积性推导典型轨迹接近指定目标点的亚指数性质。

## 116.1 全局对数位势与 Lyapunov 指数积分公式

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

这即 Green 平衡测度的 Lyapunov 指数公式。由 $G\ge0$ 可知，指数至少为 $\log d>0$。等号成立当且仅当全部有限临界点均在填充 Julia 集内，即所有临界轨道均有界。由第98章的多项式填充 Julia 集连通性判据，上述条件等价于填充集连通。临界高度之和须按临界点的重数计算，而非仅对互异临界点求和。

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

上述结论在几乎处处的意义下成立，不要求每个 Julia 点均具有相同指数，也不蕴含导数的一致膨胀性。

例如 $p(z)=z^d$，唯一临界点为零（重数 $d-1$），$G(0)=0$，$J$ 为单位圆，任一圆周点的迭代导数模均为 $d^n$。又如 $p(z)=z^2-2$，临界点零的第一步迭代为 $-2$，第二步为不动点 $2$，故 $\chi_\mu=\log2$。然而在 $z=2$ 处，每次迭代的单步导数均为 $4$，该点的指数为 $\log4$。因此，即使填充集连通，点态指数也可能不同于平衡测度指数。

## 116.3 Lyapunov 指数的迭代及仿射共轭性质

对任意整数 $m\ge1$，多项式 $q=p^{\circ m}$ 与 $p$ 具有相同的填充集和 Green 函数，这可由 Green 函数定义中取指标为 $m$ 的倍数的子序列得到。两者的平衡测度也相同。由链式法则和不变性，

$$
\chi_\mu(q)=\sum_{j=0}^{m-1}\int\log|p'|\circ p^{\circ j}d\mu=m\chi_\mu(p).
$$

临界高度公式也可直接验证这一关系。由 $q'(z)=\prod_{j=0}^{m-1}p'(p^{\circ j}(z))$，对固定临界点 $c$（按重数计）及 $j$，方程 $p^{\circ j}(z)=c$ 具有 $d^j$ 个计重根，其高度均为 $d^{-j}G(c)$。因此该因子的临界高度之和为 $G(c)$，对全部 $j$ 和 $c$ 求和得到 $m\sum_cG(c)$，次数项为 $\log(d^m)=m\log d$。

对可逆仿射变换 $A(z)=az+b$（$a\ne0$），令 $q=A\circ p\circ A^{-1}$。由于 $\log^+|A(w)|-\log^+|w|$ 全局有界，逃逸 Green 函数满足 $G_q(Az)=G_p(z)$。分布 Laplace 或位势公式给 $\mu_q=A_\#\mu_p$。临界点映为 $A(c)$ 且重数保持，从而 $\chi_{\mu_q}(q)=\chi_{\mu_p}(p)$。直接微分 $q'(Az)=p'(z)$ 也给同一结论。

## 116.4 典型轨迹对固定目标点的亚指数接近性质

对于任意固定目标点 $c\in\mathbb C$（不要求它是 $p$ 的不动点），令 $H_c(z)=\max(0,-\log|z-c|)$。上述位势公式保证 $H_c\in L^1(\mu)$。给定 $\eta>0$，非增的分布尾满足

$$
\sum_{n=1}^\infty \mu(H_c>\eta n)\le
\frac1\eta\int_0^\infty\mu(H_c>t)\,dt=\frac1\eta\int H_c\,d\mu<\infty.
$$

由不变性可知，$\mu(H_c\circ p^{\circ n}>\eta n)$ 等于相应的尾概率。因此由第一 Borel–Cantelli 引理（无须独立性），对 $\mu$-几乎每点，$|p^{\circ n}(z)-c|<e^{-\eta n}$ 仅发生有限次。取 $\eta=1/j$ 对应满测集的可数交，得到

$$
\frac1n\log^-|p^{\circ n}(z)-c|\longrightarrow0,\qquad
\log^-s=\max(0,-\log s).
$$

该结论对每个固定的 $c$ 成立；特别地，可为有限个临界点选取公共满测集。它不排除轨迹无穷多次以较慢速率接近临界点，也不保证对不可数多个任意变化的目标点存在公共满测集。

## 116.5 习题

<div data-mb-exercise="ch116-ex01">

对非首一多项式 $p(z)=a z^d$（$a\ne0,d\ge2$），求填充 Julia 集的半径、Green 函数及平衡测度的 Lyapunov 指数，并验证指数公式与最高次系数 $a$ 无关。

</div>

<div data-mb-exercise="ch116-ex02">

对 $p(z)=z^2+c$ 且实数 $c\ge2$，证明临界点 $0$ 的轨道逃逸，并证明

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
