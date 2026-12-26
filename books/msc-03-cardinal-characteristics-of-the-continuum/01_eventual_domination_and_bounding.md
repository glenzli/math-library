# 第一章　最终支配与两种无界性问题

给自然数函数 $f_0,f_1,\ldots$ 排成一列。要一次给所有函数取上界，在某个固定输入处，表里可能已经出现任意大的数。但如果每个函数可以从自己的一个阈值后再接受比较，就能沿表的对角线取最大值，从而为整列函数给出一个共同的最终上界。本章从这个构造出发，比较最小无界族与最小支配族的大小，再证明最小无界族的基数不能由少于它自身的低阶大小逼近。

## 1.1 在有限多个例外之后比较

本书在 ZFC 中讨论。取 $\omega=\{0,1,2,\ldots\}$，$\omega^\omega$ 为所有从 $\omega$ 到 $\omega$ 的函数。定义
$$
f\le^*g
\quad\Longleftrightarrow\quad
\exists N\in\omega\ \forall n\ge N,\ f(n)\le g(n).
\tag{1.1}
$$
这称为 $g$ **最终支配** $f$。不等式是非严格的。对不同的 $f,g$，可用的阈值 $N$ 可以不同。它等价于例外集 $\{n:f(n)>g(n)\}$ 有限。

$\le^*$ 自反且传递。传递性只需把两次比较的阈值取最大值。若两个函数只在有限多个位置不同，它们会彼此最终支配。因此 $\le^*$ 是预序。两个函数是否在每个位置都能比较，与它们是否能在有限个位置之后比较，可能给出不同结果。

**例 1.1（常数函数的共同界）。** 对每个 $k\in\omega$，设 $c_k(n)=k$。没有一个函数能在所有输入处逐点压住所有 $c_k$，因为仅看输入 $0$，$\{c_k(0):k\in\omega\}$ 已无界。取 $g(n)=n$，则对每个固定 $k$，在 $n\ge k$ 后有 $c_k(n)\le g(n)$。所以同一个 $g$ 是整族常数函数的最终上界。

**引理 1.2（可数族的对角上界）。** $\omega^\omega$ 中每个至多可数的函数族都有共同的最终上界。

**证明。** 空族以任意函数作界。对非空可数族，列为 $(f_i)_{i\in\omega}$。若族有限，可以重复列举。令
$$
g(n)=\max\{f_i(n):0\le i\le n\}.
\tag{1.2}
$$
固定 $i$ 后，一旦 $n\ge i$，取最大值的集合里就包含 $f_i(n)$，因而 $f_i(n)\le g(n)$。故 $f_i\le^*g$ 对每个 $i$ 成立。$\square$

## 1.2 无界数与支配数

**定义 1.3。** 族 $\mathcal B\subseteq\omega^\omega$ 若不存在 $g$ 使 $\forall f\in\mathcal B,\ f\le^*g$，称为**无界族**。族 $\mathcal D\subseteq\omega^\omega$ 若满足 $\forall f\in\omega^\omega\,\exists g\in\mathcal D,\ f\le^*g$，称为**支配族**。定义
$$
\mathfrak b=\min\{|\mathcal B|:\mathcal B\text{ 是无界族}\},\qquad
\mathfrak d=\min\{|\mathcal D|:\mathcal D\text{ 是支配族}\}.
\tag{1.3}
$$
$\omega^\omega$ 本身是支配族，也是无界族，因为相对于任何给定的 $g$，函数 $n\mapsto g(n)+1$ 都不被 $g$ 最终支配。所以两个最小基数都存在。

**定理 1.4。** 记连续统基数为 $\mathfrak c=2^{\aleph_0}$。有
$$
\aleph_1\le\mathfrak b\le\mathfrak d\le\mathfrak c.
\tag{1.4}
$$

**证明。** 引理 1.2 排除了可数无界族，故 $\aleph_1\le\mathfrak b$。任一支配族 $\mathcal D$ 都无界。若 $h$ 是 $\mathcal D$ 的最终上界，则任意 $f$ 先由 $\mathcal D$ 中某个 $g$ 最终支配，再由 $g\le^*h$ 和传递性得 $f\le^*h$。取 $f(n)=h(n)+1$ 即得矛盾，故 $\mathfrak b\le\mathfrak d$。最后，$\{0,1\}^\omega$ 包含在 $\omega^\omega$ 中，而每个 $\omega^\omega$ 的元素可单射地编码为可数集 $\omega\times\omega$ 的子集（取函数图）。由两个方向的基数不等式得 $|\omega^\omega|=\mathfrak c$，取全族作为支配族便知 $\mathfrak d\le\mathfrak c$。$\square$

式 (1.3) 指明了两种不同的找不到上界。无界族只要求给每个候选上界找到一个成员使不等式失败。支配族要求给每个待比较函数找到一个成员使不等式成立。第二章会分别用这两个量词方向比较无限子集的两种最小基数。

## 1.3 为什么无界数是正则基数

把无限基数 $\kappa$ 看作相应的初始序数。它的**共尾数** $\operatorname{cf}(\kappa)$ 是包含在 $\kappa$ 中的共尾子集的最小基数。共尾意为对于每个 $\beta<\kappa$，集合中存在一个不小于 $\beta$ 的序数。若 $\operatorname{cf}(\kappa)=\kappa$，就称 $\kappa$ **正则**。

**定理 1.5。** $\mathfrak b$ 是正则基数。

**证明。** 设 $\kappa=\mathfrak b$，并取无界族 $\mathcal B=\{f_\alpha:\alpha<\kappa\}$。反设有共尾子集 $C\subseteq\kappa$ 且 $|C|<\kappa$。对每个 $\gamma\in C$，族 $\{f_\alpha:\alpha\le\gamma\}$ 的基数小于 $\kappa$，故由 $\kappa$ 的最小性，它有一个最终上界 $g_\gamma$。$C$ 的基数小于 $\kappa$，所以 $\{g_\gamma:\gamma\in C\}$ 也有共同最终上界 $h$。给定任意 $\alpha<\kappa$，找 $\gamma\in C$ 使 $\alpha\le\gamma$，就有 $f_\alpha\le^*g_\gamma\le^*h$。这让 $h$ 成为整族 $\mathcal B$ 的最终上界，与 $\mathcal B$ 无界矛盾。因 $\operatorname{cf}(\kappa)\le\kappa$，只能有 $\operatorname{cf}(\kappa)=\kappa$。$\square$

最终支配关系与这两个基数的标准表述可对读 Blass 的综述。[Blass，《Combinatorial Cardinal Characteristics of the Continuum》](https://doi.org/10.1007/978-1-4020-5764-9_7)

## 习题

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 证明 $f\le^*g$ 且 $g\le^*f$ 当且仅当 $f,g$ 只在有限多个输入不同。说明用这个等价关系取商以后，$\le^*$ 怎样成为偏序。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 对 $f_i(n)=(i+1)n+i$，写出式 (1.2) 的 $g(n)$，验证它最终支配每个 $f_i$。问整族是否还有共同的逐点上界。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 证明在定义 $\mathfrak b,\mathfrak d$ 时，如果要求族中每个函数严格递增，得到的最小基数仍相同。提示是给每个函数取一个严格递增的逐点上界。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 设 $\lambda<\mathfrak b$，对每个 $\alpha<\lambda$ 给定一个最终有界的族 $\mathcal F_\alpha\subseteq\omega^\omega$。证明 $\bigcup_{\alpha<\lambda}\mathcal F_\alpha$ 仍最终有界。各个 $\mathcal F_\alpha$ 可以有任意大小。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 从一个大小为 $\mathfrak b$ 的无界族出发，构造一列 $(g_\alpha)_{\alpha<\mathfrak b}$，满足 $\beta<\alpha$ 时 $g_\beta(n)<g_\alpha(n)$ 在所有足够大的 $n$ 成立，且 $\{g_\alpha:\alpha<\mathfrak b\}$ 无界。

</div>
