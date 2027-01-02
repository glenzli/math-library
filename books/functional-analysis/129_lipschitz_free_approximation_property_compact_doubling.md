# 第一百二十九章 紧倍增度量空间的 Lipschitz 自由空间与有界逼近性质

上一章给树度量的自由空间建立了具体的 $L^1$ 表示，本章研究一般度量空间自由空间的有界逼近性质，即能否用范数一致有界的有限秩算子在紧集上一致逼近恒等算子。本章将这一 Banach 空间逼近问题转化为原度量空间上的 Lipschitz 有限维值域映射。在紧倍增空间中，利用局部权函数的统一重叠界，可证明具有显式逼近常数的定理。

## 129.1 有界逼近性质的有限集合刻画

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

同理，如果同一算子序列或网的各项范数至多 $\Lambda$，且在稠密线性子空间中的每个点上趋向恒等，则可先逼近任意给定有限点，再以这一统一范数界控制近似点之间的误差，得到整个空间上的逐点收敛及紧集一致收敛。这条延拓论证的关键是统一算子范数，而不是仅仅稠密性。

## 129.2 自由空间上的有限秩线性化判据

由第126章的线性化定理，对任意带基点的度量空间 $(M,d,o)$ 及实 Banach 空间 $X$，若 Lipschitz 映射 $u:M\to X$ 满足 $u(o)=0$，则存在唯一有界线性算子 $\widehat u:\mathcal F(M)\to X$，使 $\widehat u\delta_x=u(x)$，且 $\|\widehat u\|=\operatorname{Lip}(u)$。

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

给定有限多个分子 $\gamma_j=\sum_i t_{ji}\delta_{x_{ji}}$，令 $A$ 为所涉点的有限并，$B=\max_j\sum_i|t_{ji}|$。若 $B=0$，各分子均为零；否则取充分小的点评价逼近误差 $\eta$，由上式同时控制各分子的误差至多 $B\eta$。现给定任意有限集合 $F\subset\mathcal F(M)$ 和精度 $\varepsilon>0$，由分子空间稠密为每个 $\xi\in F$ 选分子 $\gamma_\xi$ 使 $\|\xi-\gamma_\xi\|<\varepsilon/[2(\Lambda+1)]$，再对这些分子构造同一个 $\widehat u$，使其误差不超过 $\varepsilon/2$。因 $\|\widehat u\|\le\Lambda$，得 $\|\widehat u\xi-\xi\|\le(\Lambda+1)\|\xi-\gamma_\xi\|+\varepsilon/2<\varepsilon$。由129.1节即得 BAP。反之，由 $\Lambda$-BAP 对有限个 $\delta_x$ 选有限秩 $S$，令 $u(x)=S\delta_x$；有 $u(o)=0$、$\|u(x)-u(y)\|\le\|S\|d(x,y)$，且值域包含于有限维 $S(\mathcal F(M))$，故满足条件。

该命题并不要求 $u(x)$ 为单个点评价泛函，也不要求该映射具有有限值域。值域的线性张成有限维即可；特别地，在连通度量空间上的有限值连续映射必为常值映射。

## 129.3 紧倍增空间的分离网及重叠估计

称度量空间 $(M,d)$ 具有倍增常数 $D\ge1$，若每个半径 $r>0$ 的闭球可由至多 $D$ 个半径 $r/2$ 的闭球覆盖。取紧的倍增度量空间 $M$，选基点 $o$。对 $\epsilon>0$，取一个有限的极大 $\epsilon$-分离点集 $\{x_i\}_{i=1}^m$，即不同点的距离至少为 $\epsilon$，并且不能再添加点保持这一性质。紧性保证所有 $\epsilon$-分离点集的基数有统一上界：可由有限多个半径小于 $\epsilon/2$ 的球覆盖空间，每个球至多包含其中一点。因而可逐次添加分离点，经过有限步得到极大点集。

极大性保证每个 $x\in M$ 至少有一个 $i$ 满足 $d(x,x_i)<\epsilon$：若 $x$ 已在网中则距离为零，否则若各距离均不小于 $\epsilon$，该点可以加入而与极大性矛盾。对于任意 $x$ 的半径 $3\epsilon$ 闭球，三次迭代倍增条件后，由至多 $D^3$ 个半径 $3\epsilon/8$ 的闭球覆盖；各球直径至多 $3\epsilon/4<\epsilon$，故各自至多包含一个网点。因此该闭球内网点数不超过 $M_0=D^3$。

定义非负帽形函数和权重

$$
w_i(x)=(2\epsilon-d(x,x_i))_+,\qquad
W(x)=\sum_iw_i(x),\qquad
\alpha_i(x)=\frac{w_i(x)}{W(x)}.
$$

由网覆盖，每个 $x$ 存在某 $i$ 使 $w_i(x)>\epsilon$，因而 $W(x)\ge\epsilon>0$。各 $\alpha_i(x)\ge0$ 且 $\sum_i\alpha_i(x)=1$。由反三角不等式及函数 $s\mapsto s_+$ 的 $1$-Lipschitz 性，每个 $w_i$ 为 $1$-Lipschitz；且 $\alpha_i(x)>0$ 当且仅当 $d(x,x_i)<2\epsilon$。定义

$$
u_0(x)=\sum_i\alpha_i(x)\delta_{x_i}.
$$

其值域包含于由点评价泛函张成的有限维子空间。由 $\sum_i\alpha_i(x)=1$ 及自由空间的点评价等距性，

$$
\|u_0(x)-\delta_x\|
\le\sum_i\alpha_i(x)d(x_i,x)\le2\epsilon.
$$

该估计对所有点一致成立。下一节将证明 $u_0$ 的 Lipschitz 常数具有与网点总数无关的统一上界。

## 129.4 加权点评价映射的 Lipschitz 估计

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

近点与远点两种估计给 $\operatorname{Lip}(u_0)\le\Lambda=\max(5,6D^3)$。令 $u(x)=u_0(x)-u_0(o)$，则 $u(o)=0$、$\operatorname{Lip}(u)=\operatorname{Lip}(u_0)$，值域仍包含于有限维的 $\operatorname{span}\{\delta_{x_i}:1\le i\le m\}$。由 $\delta_o=0$ 及上节估计 $\|u_0(o)\|\le2\epsilon$，故对任意 $x$，$\|u(x)-\delta_x\|\le\|u_0(x)-\delta_x\|+\|u_0(o)\|\le4\epsilon$。因此

$$
\sup_{x\in M}\|u(x)-\delta_x\|\le4\epsilon.
$$

利用第129.2节判据，得到

**定理（紧倍增度量自由空间的有界逼近）。** 若 $M$ 紧且倍增常数为 $D$，则 $\mathcal F(M)$ 具有 $\max(5,6D^3)$-BAP。

上述常数未必最优，但随 $\epsilon\to0$ 保持不变。有限度量空间具有 MAP（恒等算子本身有限秩），因此该定理对无限紧倍增度量空间给出了实质性的逼近性质。

## 129.5 Lipschitz 回缩、互补子空间与逼近性质

若 $A\subset M$ 含基点，存在 $L$-Lipschitz 回缩（retraction）$r:M\to A$，即 $r(a)=a$ 对 $a\in A$，则第126章泛性质给 $\widehat r:\mathcal F(M)\to\mathcal F(A)$、范数至多 $L$。由第127章自然等距嵌入 $J:\mathcal F(A)\to\mathcal F(M)$，在稠密分子上有 $\widehat rJ=I$，于是 $J\widehat r$ 是投影到 $J(\mathcal F(A))$ 的有界线性算子。

若 $\mathcal F(M)$ 具有 $\Lambda$-BAP，则 $\mathcal F(A)$ 具有 $\max(1,\Lambda L)$-BAP。若 $A$ 不仅含一个基点，由 $r|_A=I$ 知 $L\ge1$，此时常数即 $\Lambda L$；单点时 $\mathcal F(A)=\{0\}$，MAP 平凡成立。对于非单点情形：对 $\mathcal F(A)$ 的有限点集，先用 $J$ 嵌入，选择范数不超过 $\Lambda$ 的有限秩近似算子 $S$，再组合 $\widehat r S J$。近似误差最多扩大 $L$ 倍，范数不超过 $\Lambda L$，且线性值域有限维。

该推论也适用于一般 Banach 空间之间有界线性嵌入和左逆：非零被嵌入空间的逼近常数最多乘这两个算子的范数（零空间有 MAP）。它不适用于任意没有 Lipschitz 回缩的子度量空间；等距嵌入本身不保证存在相应有限秩压回算子。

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

设 $A\subset M$ 含基点，且存在 $M$ 到 $A$ 的 $L$-Lipschitz 回缩。证明相应自由空间存在有界线性投影并转移逼近常数；当 $L=1$ 且 $\mathcal F(M)$ 有 MAP 时有什么结论？

</div>

[本章习题解答](SOLUTIONS.md#第一百二十九章)
