# 第二十五章　双微分势与紧 Kähler 流形的形式性

一个恰当的二形式当然有一形式的原始势。若这个形式还具有固定复类型，Kähler 恒等式会把原始势进一步压成一个函数的双微分；从上同调角度看，消失不只是某一种微分的边界所致。这个更强的结论能做两件具体的事：写出实 $(1,1)$ 形式的规范化势，以及选一个既保留乘法、又能逐类与上同调比较的子代数。后者比单纯挑调和代表精细，因为调和形式的乘积一般没有保调和的理由。

## 25.1　显式的双微分原始势

沿用[第二十四章](24_kahler_identities_and_hodge_bidegrees.md)的紧 Kähler 流形与算子。用
$$
d^c=i(\bar\partial-\partial),\qquad
dd^c=2i\partial\bar\partial,\qquad d^c d=-dd^c .
\tag{25.1}
$$
共轭会同时交换 $\partial,\bar\partial$ 与 $i,-i$，故 $d^c$ 保持实形式。它是次数一的导子，平方为零。由上一章的混合反交换项为零，又有
$$
\Delta_{d^c}=\{d^c,(d^c)^*\}=\Delta_\partial+\Delta_{\bar\partial}=\Delta_d .
\tag{25.2}
$$

**定理 25.1（双微分引理）。** 设 $\alpha$ 是同时满足 $d\alpha=d^c\alpha=0$ 的光滑形式。以下条件等价：调和投影 $\Pi\alpha=0$；$\alpha$ 为 $d$-恰当；$\alpha$ 为 $d^c$-恰当；存在 $\beta$ 使 $\alpha=dd^c\beta$。最后一个条件可取
$$
\alpha=-dd^c\,\Lambda G\alpha.
\tag{25.3}
$$
若 $\alpha$ 为纯型 $(p,q)$，其双微分的原始形式为型 $(p-1,q-1)$；任一指标为零时，满足条件的 $\alpha$ 只能为零。

**证明。** $d/d^c$ 恰当形式都与调和形式正交：普通 Hodge 能量式与 (25.2) 给调和形式在两个伴随的核内。反之，$\Pi\alpha=0$ 时由 $\partial=(d+i d^c)/2$ 及对应的 $\bar\partial$ 公式有 $\partial\alpha=\bar\partial\alpha=0$，所以 $\partial G\alpha=\bar\partial G\alpha=0$。Green 方程和 Kähler 恒等式给
$$
\begin{aligned}
\alpha&=2\bar\partial\,\bar\partial^*G\alpha,\\
\bar\partial^*G\alpha&=-i[\Lambda,\partial]G\alpha
                       = i\partial\Lambda G\alpha.
\end{aligned}
$$
故 $\alpha=2i\bar\partial\partial\Lambda G\alpha=-dd^c\Lambda G\alpha$。而 $dd^c\beta$ 显然是两种微分的边界。最后，$G$ 保类型、$\Lambda$ 将两个指标各减一；若负指标出现，意味着相应子空间为零。$\square$

对于 $d$-闭的纯型形式，$\partial\alpha=0$ 与 $\bar\partial\alpha=0$ 分别成立，因为两项类型不同，故可以直接使用定理。如果这种形式是 $\partial$ 或 $\bar\partial$ 的边界，也与调和形式正交，所以同样适用。

**例 25.2（实 $(1,1)$ 势）。** 若 $\alpha$ 是恰当的实 $(1,1)$ 形式，则 $f=-\Lambda G\alpha$ 为实函数，$\alpha=dd^cf$。在任一连通分支上减去平均值不改右边。反过来在函数上，利用 $\Lambda\bar\partial f=0$ 和 (24.1)，
$$
\Delta_d f=2\bar\partial^*\bar\partial f=-2i\Lambda\partial\bar\partial f
=-\Lambda dd^c f .
$$
所以两个函数的双微分相等时，其差调和，故在每个连通分支常值。于是逐分支平均为零的势唯一。这里没有宣称任意闭的 $(1,1)$ 形式都有全局势；既已要求它恰当，才排除了调和障碍。

## 25.2　为什么选一个子代数，而不是投影到调和形式

设 $\Omega=(\Omega^\bullet(X;\mathbb R),d)$，是带楔积的分次交换微分代数。记 $B=\ker d^c\subseteq\Omega^\bullet(X;\mathbb R)$。因为 $d^c$ 为导子且与 $d$ 反交换，$B$ 是一个对楔积和 $d$ 都封闭的子代数。

**定理 25.3（实 de Rham 代数的形式性）。** 下面两箭头都是分次交换微分代数的拟同构（即在上同调上给同构）：
$$
(\Omega^\bullet(X;\mathbb R),d)
\ \longleftarrow\ (B,d)\
\longrightarrow\ (H^\bullet_{d^c}(X;\mathbb R),0).
\tag{25.4}
$$
因此可以用实上同调代数配零微分代替实 de Rham 代数，意义是由这样的拟同构之字形连接。

**证明。** 左边箭头是包含。每个 $d$-上同调类有调和代表，而调和形式由 (25.2) 也为 $d^c$-闭，所以诱导映射满。若 $b\in B$ 同时 $d$-闭且在 $\Omega$ 中为 $d$ 的边界，由定理 25.1 写 $b=dd^c\beta$；因为 $d^c\beta\in B$，它已在 $B$ 中为边界，故诱导映射单射。

右边箭头送 $b$ 到其 $d^c$ 类，保积是由 $d^c$ 的导子性质。对任一 $b\in B$，$db$ 同时被两种微分消去且 $d$-恰当，故也是 $d^c$-恰当；所以右箭头确与零微分相容。由 (25.2)，$d^c$ 与自己的 Laplace 算子交换，也同 $G$ 交换；如普通 Hodge 分解一样，任一 $d^c$-闭形式 $\gamma$ 满足 $\gamma-\Pi\gamma=d^c(d^c)^*G\gamma$，所以其 $d^c$ 类有共同的调和代表。于是右箭头在上同调上满。若一个 $d$-闭的 $b\in B$ 映到零，它是 $d^c$ 的边界，再由定理 25.1 可写成 $dd^c\beta$，因此在 $B$ 中就是 $d$ 边界，故单射。两箭头遂都是拟同构，且右端的代数通过这些同构与普通实 de Rham 上同调代数同构。$\square$

这一构造是 [Deligne、Griffiths、Morgan、Sullivan 的实同伦理论工作](https://publications.ias.edu/node/370) 中的基本机制。这里的结论是微分代数的形式性，不声称调和代表的映射保乘法，也不把形式性等同于任意空间的整上同调决定整同伦型。

## 习题

[查看本章题解](SOLUTIONS.md#第二十五章)

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** 在标准平直复环面 $\mathbb C/(\mathbb Z+i\mathbb Z)$ 上，求实二形式 $(\sin(2\pi x)+\cos(4\pi y))\,dx\wedge dy$ 的平均为零的 $dd^c$ 势。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** 证明紧 Kähler 流形上的全纯一形式不能非零而又 $d$-恰当。若改成 $d^c$-恰当，结论怎样？

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 若恰当的实二形式只含 $(2,0)$ 和 $(0,2)$ 两类分量，证明它必须为零。不能直接假定两类分量本身已经分别为 $d$ 的边界。

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** 证明任一在 $B^1$ 中、且在全部实形式复形中 $d$-恰当的一形式都必须为零，并解释这比仅说其在 $H^1(B,d)$ 里为零强在哪一步。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 设紧连通黎曼曲面带 Hermitian 度量，并给定一条不恒为零、但在一点有零的全纯一形式 $\eta$。证明 $\eta,\bar\eta$ 都调和，但 $\eta\wedge\bar\eta$ 不调和。这与定理 25.3 相冲突吗？

</div>
