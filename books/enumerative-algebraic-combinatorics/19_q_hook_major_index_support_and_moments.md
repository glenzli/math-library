# 第十九章　用钩长读出下降位置和的极值与方差

第十章的钩长公式给出一个形状有多少张标准表，却没有说下降靠前还是靠后。上一章把下降放进 Schur 特殊化的权里。将字母表放大，钩内容公式就能留下下降位置和的整个多项式；从它在零点、倒数变换和 $q=1$ 附近的行为，分别能读到支撑端点、对称中心与随机取表时的方差。

## 19.1 从有限到无穷，让字母上界消失

令 $\lambda'$ 为转置分拆、$N=|\lambda|\ge1$，记 $b(\lambda)=\sum_i(i-1)\lambda_i$。对格子 $u=(i,j)$，记钩长 $h(u)=\lambda_i-j+\lambda'_j-i+1$。设
$$
F_\lambda(q)=\sum_{T}q^{\operatorname{maj}(T)}.
$$

**定理 19.1（主指标的 $q$-钩长公式）。** 有
$$
F_\lambda(q)=q^{b(\lambda)}
\frac{\prod_{k=1}^{N}(1-q^k)}{\prod_{u\in\lambda}(1-q^{h(u)})}.
$$

**证明。** 先按形式幂级数逐系数取极限。在上一章的有限展开中，$P_{N,m-1-d}$ 在 $m\to\infty$ 后变成所有 $0\le b_1\le\cdots\le b_N$ 的生成函数。对任意次数 $K$，单项式次数不超过 $K$ 就迫使 $b_N\le K$，所以上界最终没有影响。以 $b_1$ 和 $b_i-b_{i-1}$ 为独立非负增量，$b_1+\cdots+b_N$ 中它们的权重是 $N,N-1,\ldots,1$，生成函数因而是 $\prod_{k=1}^N(1-q^k)^{-1}$。有限个标准表的求和得
$$
s_\lambda(1,q,q^2,\ldots)=
F_\lambda(q)\prod_{k=1}^N(1-q^k)^{-1}.
$$
另一方面，第十二章的有限钩内容公式为
$$
s_\lambda(1,q,\ldots,q^{m-1})
=q^{b(\lambda)}\prod_{(i,j)\in\lambda}\frac{1-q^{m+j-i}}{1-q^{h(i,j)}}\qquad (m\ge\ell(\lambda)).
$$
逐系数取极限，分子每项都趋于一，乘回 $\prod_{k=1}^N(1-q^k)$ 即得定理。这里不是靠猜测两个多项式的次数相同，而是比较了两个已经算出的同一特殊化。

## 19.2 极端位置和与对称性

**命题 19.2（端点与互反）。** 主指标的最小值为 $b(\lambda)$，最大值为 $\binom N2-b(\lambda')$，两端各只由一张表取得。多项式满足
$$
F_\lambda(q)=q^{\,\binom N2+b(\lambda)-b(\lambda')}\,F_\lambda(q^{-1}).
$$

**证明。** 公式右侧去掉 $q^{b(\lambda)}$ 后在 $q=0$ 的常数项为一，给出最小值及其计数。求和所有钩长时，每格先贡献一；向下的配对按列数给 $\sum_j\binom{\lambda'_j}{2}=b(\lambda)$，向右的配对按行数给 $b(\lambda')$。因此 $\sum_u h(u)=N+b(\lambda)+b(\lambda')$。在定理中用 $1-q^{-r}=-q^{-r}(1-q^r)$，分母分子的 $N$ 个负号全部相消，指数整理后给互反。它把最小端映到 $\binom N2-b(\lambda')$，系数仍为一。

互反说的是两端之间的系数成镜像，不保证中间每个整数都出现。例如矩形 $(2,2)$ 的两张表之间仍有一个位置和空缺。

## 19.3 从同一个乘积求随机表的矩

**命题 19.3（均值和方差）。** 若从固定形状 $\lambda$ 的全部标准表中等概率取 $T$，则
$$
\begin{aligned}
\mathbb E\,\operatorname{maj}(T)
&=\tfrac12\bigl(\tbinom N2+b(\lambda)-b(\lambda')\bigr),\\
\operatorname{Var}(\operatorname{maj}(T))
&=\frac1{12}\left(\sum_{k=1}^N k^2-\sum_{u\in\lambda}h(u)^2\right).
\end{aligned}
$$

**证明。** 矩母函数是 $F_\lambda(e^t)/F_\lambda(1)$，而第十章普通钩长公式给 $F_\lambda(1)=N!/\prod_u h(u)$。将每个 $1-e^{rt}$ 除以 $-rt$，这些线性因子在整式比例中约去，得到一批常数项为一的因子。对任意正整数 $r$，
$$
\log\frac{e^{rt}-1}{rt}=\frac{r}{2}t+\frac{r^2}{24}t^2+O(t^3),
$$
从指数的二、三阶项代入对数 Taylor 式即可。对数矩母函数的一阶系数是均值，二阶系数是方差的一半。乘积取对数后可分别求和，另有首因子 $b(\lambda)t$；用上面的钩长和化简一阶系数，即得两式。

## 习题

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 求 $\lambda=(2,2)$ 的主指标多项式与方差，说明互反并不填补所有中间指数。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 不用钩长公式，证明标准表转置会将下降集合换成其在 $\{1,\ldots,N-1\}$ 中的补集。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 对钩形 $\lambda=(N-k,1^k)$、$0\le k<N$，直接找出下降集合的所有可能值，再由钩长计算主指标方差。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 算 $\lambda=(3,2,1)$ 的主指标最小值、最大值、均值与方差。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 证明主指标方差为零恰在形状为单行或单列时。可以使用命题 19.2，不用逐个算钩长平方。

</div>

[本章习题解答](SOLUTIONS.md#第十九章)
