# 第一百三十章　紧支连续函数、无穷远消失与真函数

局部紧空间中不能总用一张覆盖全空间且范围有界的图来研究连续函数，但可以找到只在指定紧邻域中活动的连续函数，并通过这样的函数逼近那些在无穷远处趋近零的函数。本章使用一点紧化和 Urysohn 函数建立紧支截断，证明紧支连续函数在无穷远消失函数空间中一致稠密。最后利用上一章的紧穷竭，让这些局部截断组合成一个连续真函数，从而以实值函数的子水平集重新刻画局部紧空间的 $\sigma$ 紧性。

## 130.1 紧支截断函数

设 $X$ 局部紧 Hausdorff，$f:X\to\mathbb R$ 连续。定义其支集
$$
\operatorname{supp}f=\overline{\{x:f(x)\ne0\}}
$$
为非零集合在 $X$ 中的闭包。若此闭包紧，称 $f$ 具有紧支集。令 $C_c(X)$ 为所有这样的实值连续函数。这里支集要求的是非零集合的闭包而非非零集合本身紧。

**定理130.1。** 若 $C\subseteq X$ 紧且 $U\subseteq X$ 开并包含 $C$，则存在连续函数 $u:X\to[0,1]$，满足
$$
u|_C=1,\qquad \operatorname{supp}u\subseteq U,
\qquad \operatorname{supp}u\text{ 紧}.
\tag{130.1}
$$

**证明。** 由命题129.2，选紧集 $K$ 使 $C\subseteq W=\operatorname{int}_X K\subseteq K\subseteq U$。把 $X$ 看成一点紧化 $X^+$ 的开子空间，则 $W$ 在 $X^+$ 中开，$C$ 仍紧，并在紧 Hausdorff 空间 $X^+$ 中闭。另一个闭集 $X^+\setminus W$ 与 $C$ 不交。紧 Hausdorff 空间正规，利用第10章的 Urysohn 引理，取得连续 $v:X^+\to[0,1]$，使 $v|_C=1$，在 $X^+\setminus W$ 上取零。取 $u=v|_X$。非零集合包含于 $W\subseteq K$；紧集 $K$ 在 Hausdorff 空间 $X$ 中闭，因此其闭包也包含于 $K$。支集作为 $K$ 的闭子集紧，且包含于 $U$。$\square$

这个结论不要求 $X$ 本身正规；我们使用的是它的一点紧化作为紧 Hausdorff 空间的正规性，而后将函数限制回原空间。

## 130.2 在无穷远处消失的连续函数

称连续函数 $f:X\to\mathbb R$ 在无穷远处消失，若对每个 $\varepsilon>0$，集合
$$
K_\varepsilon(f)=\{x\in X:|f(x)|\ge\varepsilon\}
$$
是紧集。所有这样的函数组成 $C_0(X)$。这些函数必有界：取 $\varepsilon=1$，在 $K_1(f)$ 上连续函数有界，而在补集上绝对值小于一。若 $K_1(f)=\varnothing$，整体界一立即成立。因而可使用一致范数
$$
\|f\|_\infty=\sup_{x\in X}|f(x)|.
$$
在空空间上的唯一函数约定范数为零。

**命题130.2。** 对连续函数 $f$，在 $X^+$ 上按
$$
\widetilde f|_X=f,\qquad \widetilde f(\infty)=0
$$
定义的函数连续，当且仅当 $f\in C_0(X)$。

**证明。** 原空间是 $X^+$ 的开子空间，所以 $\widetilde f$ 在原有点处连续。若 $f\in C_0(X)$，则对任意 $\varepsilon>0$，集合 $X^+\setminus K_\varepsilon(f)$ 为无穷远点的开邻域，在其中 $|\widetilde f|<\varepsilon$。故 $\widetilde f$ 在无穷远点也连续。

反过来若 $\widetilde f$ 连续，则集合 $\{z\in X^+:|\widetilde f(z)|\ge\varepsilon\}$ 是紧空间中的闭集，因此紧。由于 $\varepsilon>0$ 且 $\widetilde f(\infty)=0$，此集合不含 $\infty$，在原空间中的相对拓扑没有改变，恰为 $K_\varepsilon(f)$。于是 $f\in C_0(X)$。$\square$

将 $f$ 延拓为 $\widetilde f$ 给出 $C_0(X)$ 与 $C(X^+)$ 中在 $\infty$ 处取零的函数子空间之间保一致范数的线性对应。它也表明 $C_0(X)$ 对一致极限封闭：若 $f_n\in C_0(X)$ 一致收敛于 $f$，其零延拓在 $X^+$ 上一致收敛于 $f$ 的零延拓，连续函数的一致极限仍连续。由命题130.2 得 $f\in C_0(X)$。

## 130.3 紧支函数的一致逼近

**定理130.3。** $C_c(X)$ 包含于 $C_0(X)$，并且在一致范数下稠密于 $C_0(X)$。

**证明。** 首先若 $f\in C_c(X)$，则每个 $K_\varepsilon(f)$ 为原空间闭集，且包含于紧支集，因此是紧集。故 $C_c(X)\subseteq C_0(X)$。

给定任意 $f\in C_0(X)$ 和 $\varepsilon>0$，集合 $C=K_{\varepsilon/2}(f)$ 紧。由定理130.1（取开集 $U=X$），可选紧支函数 $u:X\to[0,1]$ 在 $C$ 上为一。令 $g=uf$。它连续，且 $\{g\ne0\}\subseteq\{u\ne0\}$，从而支集 $\operatorname{supp}g\subseteq\operatorname{supp}u$；前者闭、后者紧，所以 $g\in C_c(X)$。在 $C$ 上 $u=1$，故 $f-g=0$。在补集上 $|f|<\varepsilon/2$、$0\le u\le1$，因此
$$
|f-g|=|1-u|\,|f|<\varepsilon/2.
$$
综合得到 $\|f-g\|_\infty\le\varepsilon/2<\varepsilon$。这就是一致稠密性。$\square$

该逼近只需要紧集上能取截断，不需要先假设 $X$ 是 $\sigma$ 紧。因此任何局部紧 Hausdorff 空间都有这一逼近性质，即便它可能没有全空间的一列紧穷竭。

## 130.4 真函数与 σ 紧性的刻画

第9章称连续映射为真映射，若任意目标紧集的原像均紧。对非负实值连续函数 $F:X\to[0,\infty)$，它是如此定义的真映射，当且仅当每个子水平集 $\{F\le a\}$（$a\ge0$）紧：必要性由 $[0,a]$ 紧得到；充分性是任意目标紧集 $B$ 有界且闭，因此 $F^{-1}(B)$ 是某个紧子水平集的闭子集，仍紧。

**定理130.4。** 局部紧 Hausdorff 空间 $X$ 是 $\sigma$ 紧，当且仅当存在一个非负连续真函数 $F:X\to[0,\infty)$。

**证明。** 若这样的真函数存在，定义 $C_n=F^{-1}([0,n])$（$n\ge1$）。真性保证它们紧，且每点有有限的非负函数值，故被某个 $C_n$ 包含。因此 $X$ 是紧子集的可数并。

反向若 $X$ 是 $\sigma$ 紧，则由定理129.3 取紧穷竭 $K_n\subseteq\operatorname{int}K_{n+1}$。由定理130.1，选择连续函数 $u_n:X\to[0,1]$，在 $K_n$ 上为一且支集包含于 $\operatorname{int}K_{n+1}$。定义
$$
F(x)=\sum_{n\ge1}(1-u_n(x)).
\tag{130.2}
$$
每个 $x\in X$ 属于某个 $\operatorname{int}K_N$。在整个该开邻域上，对于 $n\ge N$，因 $K_N\subseteq K_n$，有 $u_n=1$。所以在这一邻域中 (130.2) 只需取前 $N-1$ 项，是有限连续函数之和，因而 $F$ 定义良好、非负、连续。

若 $x\notin K_{N+1}$，则对于 $1\le n\le N$，有 $\operatorname{supp}u_n\subseteq K_{n+1}\subseteq K_{N+1}$，故 $u_n(x)=0$。于是 $F(x)\ge N$。给定任意 $a\ge0$，选整数 $N>a$，便得到 $\{F\le a\}\subseteq K_{N+1}$。子水平集因连续性闭，而 $K_{N+1}$ 紧，因此它紧。这表明 $F$ 是真函数。$\square$

这一结论并不要求每个 $K_n$ 本身是某个连续函数的子水平集；构造得到了一套新的子水平集合，且它们能控制原穷竭所描述的无穷远行为。若 $X$ 原本紧，这样的真函数甚至可取常值零。

## 习题

<div data-mb-exercise="ch130-ex01">

**130.1** 在通常实线上构造连续函数 $u:\mathbb R\to[0,1]$，使其在 $[-1,1]$ 上为一且支集包含于 $(-3,3)$，明确写出公式和支集。

</div>

<div data-mb-exercise="ch130-ex02">

**130.2** 对实线上的 $f(x)=1/(1+x^2)$，证明它在无穷远处消失，但没有紧支集，分别核对水平集紧性和非零集合的闭包。

</div>

<div data-mb-exercise="ch130-ex03">

**130.3** 在可数离散空间 $\mathbb N$ 上，证明一个函数属于 $C_0(\mathbb N)$ 当且仅当其数值序列趋于零，并说明紧支函数在这里是什么。

</div>

<div data-mb-exercise="ch130-ex04">

**130.4** 在实线取 $K_n=[-n,n]$，定义 $u_n(x)=\min(1,\max(0,n+1-|x|))$。计算 (130.2) 得到的 $F(x)$，并直接验证它是真函数。

</div>

<div data-mb-exercise="ch130-ex05">

**130.5** 令 $D$ 为不可数离散空间，证明不存在非负连续真函数 $D\to[0,\infty)$，但仍可为任意有限集合构造一个取值一、具有紧支集的截断函数。

</div>
