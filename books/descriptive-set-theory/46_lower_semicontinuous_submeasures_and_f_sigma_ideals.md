# 第四十六章　怎样给一个小集合家族加上闭的费用刻度

有时我们想说自然数的某些子集很小，但小不必等于有限。例如幂次点在调和权重下总费用有限，虽然它们有无限多个。一个小集合家族的定义也可能只给出一列闭条件，每个成员通过其中某一层，而没有现成的数值可算。本章从费用的闭阈值进入，再反过来：只要理想在 Cantor 空间里是闭集的可数并，就能给它造一套兼容有限并的费用。

## 46.1 次测度只要求并不比费用之和更贵

用特征函数将 $\mathcal P(\mathbb N)$ 看作 Cantor 空间 $2^{\mathbb N}$，其中 $\mathbb N=\{0,1,2,\ldots\}$。写 $[0,m)=\{0,\ldots,m-1\}$。本章的理想包含全部有限集，在取子集和有限并下封闭；若它不包含 $\mathbb N$，称其为真理想。

次测度是映射 $\phi:\mathcal P(\mathbb N)\to[0,\infty]$，满足 $\phi(\varnothing)=0$，每个单点费用有限，$A\subseteq B$ 时 $\phi(A)\le\phi(B)$，以及
$$
\phi(A\cup B)\le\phi(A)+\phi(B).
$$
没有要求等号，即使两集合不交也一样。称 $\phi$ 下半连续，若对每个固定的集合 $A$，
$$
\phi(A)=\sup_{m\ge0}\phi(A\cap[0,m)).
$$
右侧只让截点 $m$ 变化，每个 $m$ 看到的是同一套坐标的前缀；并没有在前缀长度确定后另挑不同的集合 $A$。

这个条件等价于通常拓扑意义的下半连续性。若 $\phi(A)>r$，存在一个前缀使对应费用超过 $r$，因此同一前缀柱集中的每个集合费用也都超过 $r$。反之，前缀 $A\cap[0,m)$ 一点一点收敛到 $A$；若函数下半连续，$\phi(A)$ 至多为各前缀值的下极限，又由单调性不小于其中的任何一项。

## 46.2 有限费用的类总是闭集的可数并

定义
$$
\operatorname{Fin}(\phi)=\{A\subseteq\mathbb N:\phi(A)<\infty\}
=\bigcup_{r\ge1}\{A\subseteq\mathbb N:\phi(A)\le r\}.
$$
单点有限和次可加性保证有限集属于它；单调性保证对子集封闭，次可加性保证对有限并封闭。每个整数阈值的下水平集闭，因此 $\operatorname{Fin}(\phi)$ 是 $F_\sigma$。若 $\phi(\mathbb N)=\infty$，它是真理想；若 $\phi(\mathbb N)<\infty$，则它是整个幂集。

例如令 $w_n\ge0$ 为有限权重，$\phi(A)=\sum_{n\in A}w_n$ 以有限前缀和的上确界定义。若权重全为 $1$，有限费用恰是有限集。若 $w_n=1/(n+1)$，调和级数发散，而 $\{2^j:j\ge0\}$ 的费用不超过 $\sum_{j\ge0}2^{-j}$，所以这个理想还包含不少无限集。后者仍由闭的费用阈值描述。

## 46.3 从闭层取遗传闭包

设 $\mathcal I$ 为 $F_\sigma$ 理想，写成 $\mathcal I=\bigcup_{j\ge1}C_j$，各 $C_j$ 在 $2^{\mathbb N}$ 闭。理想本身对取子集封闭，但单个 $C_j$ 未必如此。将其换为
$$
K_j=\{\varnothing\}\cup\{B\subseteq\mathbb N:\text{存在 }A\in C_j\text{ 使 }B\subseteq A\}.
$$
集合条件 $B\subseteq A$ 在 $2^{\mathbb N}\times2^{\mathbb N}$ 是闭的：违反包含可以由某一个坐标的两位不同见证。因 $C_j$ 紧，带这个条件的配对集合是紧集；投影到 $B$ 的坐标仍紧，所以 $K_j$ 紧且闭。它在取子集下封闭，并因 $\mathcal I$ 的理想性质仍包含于 $\mathcal I$。所有 $K_j$ 的并依旧是 $\mathcal I$。

单纯取“第一次属于哪个 $K_j$”作为费用不一定次可加，因为 $K_j$ 之间还没有控制有限并。下一节给每一张闭层通行证一个价格，然后允许买有限张票。

## 46.4 把有限并按总预算组织起来

**定理 46.1（Mazur 的表示）。** 自然数上的理想是 $F_\sigma$ 当且仅当它是某个下半连续次测度的有限费用类。对 $F_\sigma$ 理想，可以选取只取非负整数和 $\infty$ 的次测度。

**证明。** 一向已证明。对反向，取 46.3 的闭层 $K_j$。令 $G_r$ 由下列有限并组成：选长度 $\ell\ge0$、正整数 $j_1,\ldots,j_\ell$ 与集合 $A_i\in K_{j_i}$（$1\le i\le\ell$），要求 $\sum_{i=1}^{\ell}j_i\le r$，输出 $\bigcup_{i=1}^{\ell}A_i$。预算 $r\in\mathbb N$ 固定后，长度与索引组合只有有限多种；空组合输出空集。因此 $G_0=\{\varnothing\}$。

对每一种索引组合，取并是有限个 Cantor 坐标函数给出的连续映射，故把紧乘积送到紧集。有限个这样的像再并，得到紧的 $G_r$。若一个集合从这些部分并成，任意子集可逐个截取各部分后再并，仍在同一预算内，所以 $G_r$ 遗传。预算增加只会扩充可选范围；两个预算分别受限的并可以合并它们的票单，因此
$$
A\in G_r,\ B\in G_s\quad\Longrightarrow\quad A\cup B\in G_{r+s}.
$$
定义 $\phi(A)$ 为含 $A$ 的最小预算，不存在时令 $\phi(A)=\infty$。这些性质给出零点、单调和次可加；每个单点在 $\mathcal I$ 中，属于某个 $K_j\subseteq G_j$，故费用有限。$\{\phi\le r\}=G_r$ 闭，整数值口径下这已保证对所有实阈值的下半连续性。最后，$\bigcup_rG_r\subseteq\mathcal I$ 因为每张票都在理想中、只作有限并；涵盖另一向是因为每个 $K_j$ 可用一张票。于是 $\operatorname{Fin}(\phi)=\mathcal I$。$\square$

[原始来源：K. Mazur，Fundamenta Mathematicae 138 (1991), 103–111](https://doi.org/10.4064/fm-138-2-103-111)。上面的论证把再编码步骤具体写成了整数预算。

## 46.5 练习

<div data-mb-exercise="ch46-ex01">

**46.1** 对 $\phi(A)=\sum_{n\in A}(n+1)^{-1}$，证明所有偶数构成的集合不在 $\operatorname{Fin}(\phi)$ 中，而 $\{2^j:j\ge0\}$ 在其中。两个集合都无限，给出可以区分它们的估计。

</div>

<div data-mb-exercise="ch46-ex02">

**46.2** 令 $\phi(A)=|A|$，无限集的费用为 $\infty$。对固定的非负整数 $r$，用有限坐标证据直接证明 $\{\phi\le r\}$ 闭。证明其中任一集合的前缀费用递增到正确值。

</div>

<div data-mb-exercise="ch46-ex03">

**46.3** 记 $\downarrow C$ 为某个 $C$ 中成员的任意子集所成的家族。不要求加进空集。比较 $\downarrow(C\cap D)$ 和 $\downarrow C\cap\downarrow D$，给出严格包含的例子并解释出现差别的原因。

</div>

<div data-mb-exercise="ch46-ex04">

**46.4** 以有限集理想为例，取 $K_1=K_2=\{\varnothing,\{0\},\{1\},\{2\}\}$，而 $K_j=\mathcal P([0,j))$ 对 $j\ge3$。证明直接取第一次落入的层号不满足次可加性，并算出用预算构造重新得到的 $\phi(\{0,1\})$。

</div>

<div data-mb-exercise="ch46-ex05">

**46.5** 分割 $\mathbb N$ 为互不相交的有限块 $I_j$，其中 $|I_j|=j+1$（$j\ge0$）。令 $\phi(A)=\sup_{j\ge0}|A\cap I_j|$。验证这是下半连续次测度，给出一个无限但费用为一的集合，并说明整个 $\mathbb N$ 的费用。

</div>
