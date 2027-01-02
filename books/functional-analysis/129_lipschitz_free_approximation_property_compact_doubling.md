# 第一百二十九章 Lipschitz 自由空间的逼近性质与紧倍增度量

上一章给树度量的自由空间建立了具体的 $L^1$ 表示，本章研究一般度量空间自由空间的有界逼近性质，即能否用范数一致有界的有限秩算子在紧集上一致逼近恒等算子。本章将这一 Banach 空间逼近问题转化为原度量空间上的 Lipschitz 有限维值域映射。在紧倍增空间中，利用局部权函数的统一重叠界，可证明具有显式逼近常数的定理。

## 129.1 有界逼近性质及其有限集合版本

设 $X$ 为实 Banach 空间，$\Lambda\ge1$。称 $X$ 具有 $\Lambda$-有界逼近性质（$\Lambda$-BAP），若对任意紧集 $K\subset X$ 和任意 $\eta>0$，存在有界线性有限秩算子 $S:X\to X$，满足

$$
\|S\|\le\Lambda,\qquad \sup_{x\in K}\|Sx-x\|\le\eta.
$$

若 $\Lambda=1$，称为度量逼近性质（MAP）。有界逼近性质要求存在某个固定 $\Lambda$，该界须独立于所选紧集及逼近精度。

以下给出等价的有限集合刻画：对任意有限集合 $F\subset X$ 和任意 $\eta>0$，存在相同统一范数界的有限秩算子逼近 $F$ 中各点。因为有限集紧，紧集刻画蕴含有限集合刻画。反之，取紧集 $K$ 的有限 $\delta$-网 $F$，其中网点属于 $K$，若 $S$ 在这些网点的误差不超过 $\eta/2$，则任意 $x\in K$ 和相应网点 $y\in F$ 有

$$
\|Sx-x\|\le(\Lambda+1)\delta+\eta/2.
$$

选择 $\delta\le\eta/[2(\Lambda+1)]$ 即得紧集上的一致逼近。

同理，如果一族范数至多 $\Lambda$ 的算子在稠密线性子空间中的每个点上趋向恒等，则可先逼近任意给定有限点，再以这一统一范数界控制近似点之间的误差，得到整个空间上的逐点收敛及紧集一致收敛。这条延拓论证的关键是统一算子范数，而不是仅仅稠密性。

## 129.2 自由空间上的有限秩线性化判据

由第126章的线性化定理：对带基点度量空间 $M$，任意保基点的 Lipschitz 映射 $u:M\to X$ 均有唯一的有界线性延拓 $\widehat u:\mathcal F(M)\to X$，且其算子范数等于 Lipschitz 常数。

**命题（自由空间逼近的度量判据）。** 若对任意有限点集 $A\subset M$ 和任意 $\eta>0$，存在保基点映射 $u:M\to\mathcal F(M)$，其像张成有限维子空间，且

$$
\operatorname{Lip}(u)\le\Lambda,\qquad
\|u(x)-\delta_x\|\le\eta\quad(x\in A),
$$

则 $\mathcal F(M)$ 具有 $\Lambda$-BAP。反向也成立。

**证明。** 线性化给出有限秩算子 $\widehat u$（像包含于给定的有限维闭子空间），范数不超过 $\Lambda$。对于任何有限分子 $\gamma=\sum_i t_i\delta_{x_i}$，

$$
\|\widehat u\gamma-\gamma\|
\le\sum_i|t_i|\|u(x_i)-\delta_{x_i}\|.
$$

给定有限个分子，取其所有支撑点之并，再选取充分小的 $\eta$，即可同时逼近它们。有限分子空间在自由空间中稠密，应用第129.1节的统一范数界延拓，即得 BAP。反之，若 $S$ 是在有限个 $\delta_x$ 上逼近恒等的有限秩算子，令 $u(x)=S\delta_x$，则 $u(o)=0$ 且 $\operatorname{Lip}(u)\le\|S\|$，像也张成有限维，满足其余条件。

该命题并不要求 $u(x)$ 为单个点评价泛函，也不要求该映射具有有限值域。值域的线性张成有限维即可；特别地，在连通度量空间上的有限值连续映射必为常值映射。

## 129.3 紧倍增空间上的标度网

称度量空间 $(M,d)$ 具有倍增常数 $D\ge1$，若每个半径 $r>0$ 的闭球可由至多 $D$ 个半径 $r/2$ 的闭球覆盖。取紧的倍增度量空间 $M$，选基点 $o$。对 $\epsilon>0$，取一个有限的极大 $\epsilon$-分离点集 $\{x_i\}_{i=1}^m$，即不同点的距离至少为 $\epsilon$，并且不能再添加点保持这一性质。紧性保证所有 $\epsilon$-分离点集的基数有统一上界：可由有限多个半径小于 $\epsilon/2$ 的球覆盖空间，每个球至多包含其中一点。因而可逐次添加分离点，经过有限步得到极大点集。

极大性保证任意 $x\in M$ 存在 $i$ 使 $d(x,x_i)<\epsilon$（当其为网点时距离为零）。进一步，任意 $x$ 的半径 $3\epsilon$ 闭球中最多含有 $D^3$ 个网点：三次应用倍增性质可得至多 $D^3$ 个半径 $3\epsilon/8$ 的闭球，各球的直径小于 $\epsilon$，故每个至多含一网点。令 $M_0=D^3$，该常数给出局部重叠的一致上界，不依赖网的总体点数。

定义非负帽形函数和权重

$$
w_i(x)=(2\epsilon-d(x,x_i))_+,\qquad
W(x)=\sum_iw_i(x),\qquad
\alpha_i(x)=\frac{w_i(x)}{W(x)}.
$$

由网覆盖，$W(x)\ge\epsilon$，所以权函数定义无歧义，非负且和为1。每个 $w_i$ 为 $1$-Lipschitz，$\alpha_i(x)>0$ 仅当 $d(x,x_i)<2\epsilon$。定义

$$
u_0(x)=\sum_i\alpha_i(x)\delta_{x_i}.
$$

其值域包含于由点评价泛函张成的有限维子空间。由 $\sum_i\alpha_i(x)=1$ 及自由空间的点评价等距性，

$$
\|u_0(x)-\delta_x\|
\le\sum_i\alpha_i(x)d(x_i,x)\le2\epsilon.
$$

该估计对所有点一致成立。下一节将证明 $u_0$ 的 Lipschitz 常数具有与网点总数无关的统一上界。

## 129.4 局部重叠给统一 Lipschitz 常数

取任意 $x,y$。若 $d(x,y)\ge\epsilon$，由上一节值近似及 $\|\delta_x-\delta_y\|=d(x,y)$，

$$
\|u_0(x)-u_0(y)\|\le d(x,y)+4\epsilon\le5d(x,y).
$$

若 $d(x,y)<\epsilon$，令 $J$ 为在 $x$ 或 $y$ 至少一处具有 $w_i>0$ 的指标集合。其网点均包含于 $x$ 的 $3\epsilon$ 球内，所以 $|J|\le M_0$。并且

$$
\sum_i|w_i(x)-w_i(y)|\le M_0d(x,y),\qquad
|W(x)-W(y)|\le M_0d(x,y).
$$

对归一化权重的差求和，得：

$$
\begin{aligned}
\sum_i|\alpha_i(x)-\alpha_i(y)|
&\le\frac{\sum_i|w_i(x)-w_i(y)|}{W(x)}
+\sum_iw_i(y)\left|\frac1{W(x)}-\frac1{W(y)}\right|\\
&=\frac{\sum_i|w_i(x)-w_i(y)|+|W(x)-W(y)|}{W(x)}\\
&\le2M_0 d(x,y)/\epsilon.
\end{aligned}
$$

两点的归一化权函数求和均为1，故差的系数和为零。将各点评价减去共同的 $\delta_x$ 可改用局部距离估计，而不必控制 $\|\delta_{x_i}\|$：

$$
\begin{aligned}
\|u_0(x)-u_0(y)\|
&=\left\|\sum_{i\in J}(\alpha_i(x)-\alpha_i(y))(\delta_{x_i}-\delta_x)\right\|\\
&\le3\epsilon\sum_i|\alpha_i(x)-\alpha_i(y)|
\le6M_0d(x,y).
\end{aligned}
$$

因此 $u_0$ 的 Lipschitz 常数不超过 $\Lambda=\max(5,6D^3)$。令 $u(x)=u_0(x)-u_0(o)$，则 $u(o)=0$，且其值仍属于同一有限维子空间；由 $\|\delta_o\|=0$ 和上节近似，

$$
\sup_{x\in M}\|u(x)-\delta_x\|\le4\epsilon.
$$

利用第129.2节判据，得到

**定理（紧倍增度量自由空间的有界逼近）。** 若 $M$ 紧且倍增常数为 $D$，则 $\mathcal F(M)$ 具有 $\max(5,6D^3)$-BAP。

上述常数未必最优，但随 $\epsilon\to0$ 保持不变。有限度量空间具有 MAP（恒等算子本身有限秩），因此该定理对无限紧倍增度量空间给出了实质性的逼近性质。

## 129.5 Lipschitz 收缩、补子空间与逼近常数

若 $A\subset M$ 含基点，存在 $L$-Lipschitz 收缩映射 $r:M\to A$，即 $r(a)=a$ 对 $a\in A$，则第126章泛性质给 $\widehat r:\mathcal F(M)\to\mathcal F(A)$、范数至多 $L$。由第127章自然等距嵌入 $J:\mathcal F(A)\to\mathcal F(M)$，在稠密分子上有 $\widehat rJ=I$，于是 $J\widehat r$ 是投影到 $J(\mathcal F(A))$ 的有界线性算子。

若 $\mathcal F(M)$ 具有 $\Lambda$-BAP，则 $\mathcal F(A)$ 具有 $\Lambda L$-BAP：对 $\mathcal F(A)$ 的有限点集，先用 $J$ 嵌入，选择范数不超过 $\Lambda$ 的有限秩近似算子 $S$，再组合 $\widehat r S J$。近似误差最多扩大 $L$ 倍，范数不超过 $\Lambda L$，且线性值域有限维。

该推论也适用于一般 Banach 空间之间有界线性嵌入和左逆：逼近常数最多乘这两个算子的范数。它不适用于任意没有 Lipschitz 收缩的子度量空间；等距嵌入本身不保证存在相应有限秩压回算子。

## 习题

<div data-mb-exercise="ch129-ex01">

证明 $\Lambda$-BAP 的有限集合等价刻画，以及统一范数界下在稠密集合逐点逼近可推广至紧集一致逼近。

</div>
<div data-mb-exercise="ch129-ex02">

严格证明第129.2节的自由空间度量逼近判据，并说明为何只要求值域张成有限维而不要求映射本身只有有限多个值。

</div>
<div data-mb-exercise="ch129-ex03">

验证极大 $\epsilon$-分离网的有限性和覆盖性，并证明半径 $3\epsilon$ 球中的网点数不超过 $D^3$。

</div>
<div data-mb-exercise="ch129-ex04">

完整推导归一化权重的 $\ell^1$ 增量估计及 $u_0$ 的统一 Lipschitz 常数，说明减去共同的 $\delta_x$ 的作用。

</div>
<div data-mb-exercise="ch129-ex05">

设 $A$ 是 $M$ 的 $L$-Lipschitz 收缩像。证明相应自由空间存在有界线性投影并转移逼近常数；当 $L=1$ 且 $\mathcal F(M)$ 有 MAP 时有什么结论？

</div>

[本章习题解答](SOLUTIONS.md#第一百二十九章)
