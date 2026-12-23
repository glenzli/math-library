# 第二十二章　旋转参数怎样约束移位上的全部自映射

一个滑动窗口规则可以根据附近字母改写无限纸带，似乎会给 Sturmian 移位带来许多自映射。上一章发现，纸带上有一条可连续恢复的相位，并且只有一条轨道的相位有两个原像。这两项对自映射形成约束：它必须先在圆周上转过一个固定的角度，还必须给目标的双点纤维留出足够的来源。本章把这个约束推到尽头，同时确定连续特征值、何时不同斜率共轭，以及为什么所有自映射最终只是把整条纸带平移若干位。

## 22.1　连续特征函数读不出同相位的差异

沿用[第二十一章](21_sturmian_rotation_factor_and_split_fibers.md)的 $X_\alpha$、$\sigma$ 与 $\pi_\alpha$。若非零连续 $f:X_\alpha\to\mathbb C$ 满足 $f(\sigma u)=\xi f(u)$，则称 $\xi\in\mathbb C$ 为连续特征值。

**定理 22.1（连续特征值与特征函数）。** 所有连续特征值恰为 $\exp(2\pi i k\alpha)$（$k\in\mathbb Z$）。对给定 $k$，相应连续特征函数都是 $u\mapsto\exp(2\pi i k\,\pi_\alpha(u))$ 的常数倍。

**证明。** 因 $\sigma$ 满射，$\xi=0$ 会迫使 $f=0$。在一个使 $f$ 非零的点上对所有正负整数迭代，再用紧空间上 $f$ 有界，可知 $|\xi|=1$。若 $\pi_\alpha(u)=\pi_\alpha(v)$，上章证明 $d_X(\sigma^n u,\sigma^n v)\to0$。一致连续性使
$$
|f(u)-f(v)|=|f(\sigma^n u)-f(\sigma^n v)|\longrightarrow0 .
$$
故 $f$ 在每个纤维上常值。由 $\pi_\alpha$ 是满的商映射，$f=g\circ\pi_\alpha$ 对某个连续圆周函数 $g$ 成立，并有 $g(\theta+\alpha)=\xi g(\theta)$。

取 Fourier 系数 $\widehat g(k)=\int_0^1 g(\theta)e^{-2\pi i k\theta}\,\mathrm d\theta$。在左侧作平移换元，得到
$$
\bigl(e^{2\pi i k\alpha}-\xi\bigr)\widehat g(k)=0 .
$$
因为三角多项式稠密，非零连续 $g$ 必有某个非零系数；因为 $\alpha$ 无理，至多一个 $k$ 能满足系数前的因子为零。这样 $g$ 就是对应的一项 Fourier 字符乘一个非零常数：减去此项后与所有三角多项式正交，所以平方积分为零，连续性再给处处为零。反过来将该圆周字符复合 $\pi_\alpha$，就直接得到特征函数。

## 22.2　斜率的共轭判据

**定理 22.2（两种斜率给出同一个拓扑系统的条件）。** 对两个 $0<\alpha,\beta<1$ 的无理数，$X_\alpha$ 与 $X_\beta$ 在各自的左移位下拓扑共轭，当且仅当 $\beta=\alpha$ 或 $\beta=1-\alpha$。

**证明。** 共轭前后，连续特征函数可以经共轭及其逆互相拉回，故连续特征值集合相等。由定理 22.1，
$$
\{e^{2\pi i k\alpha}:k\in\mathbb Z\}
=\{e^{2\pi i j\beta}:j\in\mathbb Z\}.
$$
这意味着存在整数 $m,n$，使 $\beta\equiv m\alpha$ 及 $\alpha\equiv n\beta$（模一）。代回得到 $(mn-1)\alpha\in\mathbb Z$。无理性迫使 $mn=1$，所以只能同时为 $1$ 或同时为 $-1$，结论随即成立。仅从两系统字块复杂度同为 $r+1$，读不出这个限制。

若 $\beta=\alpha$，恒等即为共轭。若 $\beta=1-\alpha$，考虑逐坐标翻转 $F(u)_j=1-u_j$。对 $\theta\notin\mathcal O_\alpha$，所有 $\theta+j\alpha$ 非整数；计算第 $j$ 位时可用 $\lfloor-y\rfloor=-\lfloor y\rfloor-1$，得到
$$
c_\beta(-\theta)_j
=\lfloor-\theta+(j+1)(1-\alpha)\rfloor-\lfloor-\theta+j(1-\alpha)\rfloor
=1-c_\alpha(\theta)_j .
$$
这些正常相位的编码在两边都稠密，$F$ 是全移位空间上连续且自逆的映射，因此限制给 $X_\alpha$ 到 $X_\beta$ 的共轭。在分界点处我们不直接套用那个地板恒等式，而是用两个移位的闭性与正常相位的稠密性延拓。于是斜率互补对应整套字母的互换，而不是修改若干偶然边界位。

## 22.3　连不可逆的自映射也没有藏住

称连续映射 $G:X_\alpha\to X_\alpha$ 满足 $G\sigma=\sigma G$ 为自同态，并不先要求它可逆或满射。

**定理 22.3（自同态刚性）。** 每个这样的 $G$ 都恰为 $\sigma^k$，其中 $k\in\mathbb Z$ 唯一。因此全部自同态都可逆，自同构群由移位生成并同构于 $\mathbb Z$。

**证明。** $G(X_\alpha)$ 是非空闭集，且
$$
\sigma G(X_\alpha)=G(\sigma X_\alpha)=G(X_\alpha).
$$
由第七章的极小性，像必为全空间，所以 $G$ 满射。这一步不是由连续性直接推出的。于是 $\pi_\alpha G$ 是到圆周旋转的一个连续因子。上一章的最大等度连续性质给连续满射 $h:\mathbb T\to\mathbb T$，使
$$
\pi_\alpha G=h\pi_\alpha,\qquad hR_\alpha=R_\alpha h .
\tag{22.1}
$$
令 $c=h(0)$。在稠密的 $0$ 轨道上，交换关系迫使 $h(j\alpha)=c+j\alpha$，所以由连续性对所有相位有 $h(\theta)=\theta+c$。这一步已经说明 $h$ 是平移，但尚未证明 $G$ 也是某个移位。

接下来用双点纤维。目标中相位 $0$ 有两条不同的序列；由于 $G$ 满射，每条都有一个原像，两个原像必不同。由 (22.1)，它们的相位都只能为 $-c$。因此 $-c$ 的纤维至少含两点，上一章的精确纤维定理迫使 $-c\in\mathcal O_\alpha$。于是 $c=k\alpha\bmod1$ 对某个整数 $k$ 成立。

现在在单点纤维上比较 $G$ 和 $\sigma^k$。如果 $\theta$ 不在异常轨道内，则 $\theta+k\alpha$ 也不在其中，而 $G(u)$ 与 $\sigma^k u$ 都落在该相位的同一条单点纤维里，因此相等。单点纤维中的点稠密，由连续性得到 $G=\sigma^k$ 对全空间成立。$k$ 唯一，因为不同的 $k$ 在圆周上由不同的平移表示（$\alpha$ 无理）。由此也排除了只在异常纤维上交换两条序列、而在其它地方恒等的连续做法。原结论可对照 [Jeanette Olli, *Endomorphisms of Sturmian systems and the discrete chair substitution tiling system*](https://www.aimsciences.org/article/doi/10.3934/dcds.2013.33.4173)；这里的证明只用本书中已经计算的圆周因子和那一条异常轨道。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 证明非平凡单位根都不是 $X_\alpha$ 的连续特征值。若 $f(\sigma u)=-f(u)$ 且 $f$ 连续，直接用这个结论判断 $f$。再说明 $\sigma^2$ 的非零连续不变函数只能是常数，提示：把 $f$ 分成在 $\sigma$ 下保持及变号的两部分。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 如果一个连续自同态固定任意一个序列，证明它是恒等。再证明没有一个自同态可以只交换某一异常纤维的两个点、并固定其它相位上的序列。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 称一个第零位的规则有窗口半径 $r$，若输出第零位只依赖输入窗口 $[-r,r]$。证明 $\sigma^k$ 在 $X_\alpha$ 上的最小可用半径恰为 $|k|$。若 $k$ 不在这个窗口，找出第 $k$ 位的哪一个切点没有进入窗口的分割网。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 取 $\alpha=\sqrt2-1$、$\beta=2(\sqrt2-1)$。说明两个移位都极小且复杂度为 $r+1$，却不拓扑共轭；再用 $\exp(2\pi i\alpha)$ 在两边的特征值身份给出一项具体区别。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 令 $J(u)_j=u_{-j}$。证明 $J$ 保持 $X_\alpha$ 且 $J\sigma J=\sigma^{-1}$：在正常相位上，找出反向编码对应的相位。进一步证明，任意连续满射 $K:X_\alpha\to X_\alpha$ 若满足 $K\sigma=\sigma^{-1}K$，就一定具有 $\sigma^kJ$ 的形式。

</div>
