# 第十八章　链接的欧拉数，为什么能把面环的分子翻过来

第十一章用壳化读出了 $h$ 向量。同一个向量有时还具有明显的镜像对称，比如三角形边界的分子从左到右是 $1,1,1$。但这种对称并不只是取决于整个复形像不像球。证明它的关键是把面数生成函数作一次替换：每一项新系数会查遍包含某个固定面的所有面，恰好读到这个面的链接。

## 18.1 把空面也放进生成函数

设 $\Delta$ 为有限纯 $(d-1)$ 维单纯复形，$d\ge1$，包含空面。设 $|\sigma|$ 是面的顶点数，定义面多项式与 $h$ 多项式为
$$
F_\Delta(x)=\sum_{\sigma\in\Delta}x^{|\sigma|},\qquad
h_\Delta(t)=(1-t)^d F_\Delta\!\left(\frac{t}{1-t}\right).
$$
后一个式子正是本书第一章面环的 Hilbert 级数分子；其次数不超过 $d$。记 $\widetilde\chi(\Gamma)=\sum_{\tau\in\Gamma}(-1)^{|\tau|-1}$，所以等于通常的欧拉示性数减一。只有空面的复形 $\{\varnothing\}$ 取值 $-1$，这保证了最大面的链接也能纳入同一公式。

对 $\sigma\in\Delta$，链接 $\operatorname{lk}_\Delta\sigma$ 的面是与 $\sigma$ 不交且并回去仍为面的那些集合。称这里的 Euler 条件为：对**每个面，包括空面**，
$$
\widetilde\chi(\operatorname{lk}_\Delta\sigma)=(-1)^{d-|\sigma|-1}.
$$
右侧是在该链接维数上球面的约化欧拉数。它只规定欧拉数，不先认定链接的同胚类型。

## 18.2 一个求和换序给出对称性

**定理 18.1（Dehn–Sommerville 互反）。** 满足上述 Euler 条件的复形有
$$
F_\Delta(-1-x)=(-1)^dF_\Delta(x),\qquad
h_\Delta(t)=t^d h_\Delta(t^{-1}).
$$
因此若 $h_\Delta(t)=\sum_{j=0}^{d}h_jt^j$，就有 $h_j=h_{d-j}$。

**证明。** 对每个外层面 $\sigma$，展开 $(-1-x)^{|\sigma|}$ 时，每项可由所取的子面 $\tau\subseteq\sigma$ 标记。交换求和，得到
$$
F_\Delta(-1-x)=
\sum_{\tau\in\Delta}x^{|\tau|}
\sum_{\sigma\supseteq\tau}(-1)^{|\sigma|}.
$$
包含 $\tau$ 的面可唯一写为 $\tau\sqcup\eta$，其中 $\eta\in\operatorname{lk}_\Delta\tau$。故内层和为
$(-1)^{|\tau|}\sum_\eta(-1)^{|\eta|}
=-(-1)^{|\tau|}\widetilde\chi(\operatorname{lk}_\Delta\tau)$。
由假设，这恰等于 $(-1)^d$，对所有 $\tau$ 相同，于是得第一式。再令 $x=t/(1-t)$，有 $-1-x=1/(t-1)$，从而
$$
t^d h_\Delta(t^{-1})
=(t-1)^d F_\Delta(1/(t-1))
=(-1)^d(1-t)^d F_\Delta(-1-x)
=h_\Delta(t).
$$
此处可将代入看成有理函数恒等式；两边最后都是多项式。

例如 $d$ 维单纯形的边界有 $d+1$ 个顶点而不含全顶点面，所以 $F=(1+x)^{d+1}-x^{d+1}$，$h=1+t+\cdots+t^d$。其任意链接仍为单纯形边界，含最大面时是只含空面的情形。对称性在这个例子可由直接计数验证，而定理说明为什么许多不再像单纯形的复形也具有它。

反向不应仅从多项式对称推出每个链接正确。求和已经把各个同尺寸面的贡献加在一起，不同链接的偏差有可能抵消。

## 习题

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 一个 0 维复形有 $n\ge1$ 个点。什么时候所有链接符合本章的 Euler 条件？求 $h$ 多项式核对。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 对四面体边界，列出非空面数，算 $h(t)$；逐类检查空面、顶点、边和三角面链接的约化欧拉数。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 对不交顶点集上的复形 $\Delta,\Gamma$，证明连接的约化欧拉数为 $-\widetilde\chi(\Delta)\widetilde\chi(\Gamma)$。用连接描述 $d$ 维交叉多面体的边界，并求其 $h$ 多项式。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 将一个三角圈与一条只在一个端点相接的边并起来，只取这个图作为一维复形。求 $h$，说明它虽对称，却不满足定理的链接假设。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 证明 $h_0=1,\ h_1=f_0-d$，其中 $f_0$ 是顶点数。若复形满足本章的 Euler 条件且 $d\ge2$，再给出 $h_{d-1}$ 与 $h_d$。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
