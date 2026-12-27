# 第四十七章　把两条环路先后走完，为什么奇偶维球面得到不同的杯积环

上一章计算出球面基点环路空间在每个相隔 $n-1$ 的度数上有一个整数同调生成元，但这些群本身还不能说明乘法的形状。两条基点环路可以先后拼接，这给同调上的 Pontryagin 乘法；把一条环路同时视作两个副本则给余乘法。两种操作相容，使得一个最低正次数生成元的奇偶性决定整个余代数，进而决定杯积。本章把路径纤维化的微分与环路拼接联系起来，直接推导整系数乘法系数，不通过有理化来猜测整数结构。

## 47.1 纤维方向上的拼接与转移

以下固定 $n\ge2$，记 $X=\Omega_p S^n$、$d=n-1$。按参数区间先走第一条环路再走第二条环路的拼接 $\mu:X\times X\to X$ 连续。拼接在固定参数长度的模型中不严格结合，但两种三环路拼接由连续重参数化同伦，常值环路也是同伦单位。故奇异同调上得到有单位的结合乘积

$$
a*b=\mu_*(a\times b),\qquad a\in H_i(X;\mathbb Z),\ b\in H_j(X;\mathbb Z).
$$

这称为 Pontryagin 乘积；不预先假定它满足分次交换律。一般的基点环路空间没有这样的交换律。

在路径纤维化中还有一个覆盖底空间恒等映射的左作用

$$
X\times P_p S^n\longrightarrow P_p S^n,\qquad
(\alpha,\gamma)\longmapsto\alpha*\gamma .
\tag{47.1}
$$

它保持路径的末点，在末点为 $p$ 的纤维上就是 $\mu$。因而路径纤维化中的传递微分不能随意选择，它与所有纤维同调的左乘法相容。

这里使用 Serre 同调谱序列的标准外积自然性：对乘积纤维化，链外积诱导谱序列外积，微分满足总次数的 Leibniz 规则；纤维化映射与这些微分交换。在本例把 $X$ 看作以一点为底的纤维化，它的谱序列只有第零列，全部微分零。将其与路径纤维化外积后再施加 (47.1)，得到在每一页上由 $H_*(X;\mathbb Z)$ 作用的乘法。特别在第二页，作用由同调外积和纤维上的拼接诱导；当把底空间方向移到前面时可能出现 Koszul 符号。这里整系数各群已知自由，外积的识别不含 Tor 项。上述兼容性也可从底空间骨架过滤理解：环路因子不改变末点，故外积链仍属于原底空间过滤级；微分的符号仅来自链外积的边界公式。

令 $u\in E^n_{n,0}$ 对应定向球面的基本类和纤维的零次单位类。由上一章 $d_n:E^n_{n,0}\to E^n_{0,d}$ 是同构，记

$$
v=d_n u\in H_d(X;\mathbb Z).
$$

对任意齐次 $a\in H_j(X;\mathbb Z)$，元素 $a\cdot u$ 在第二页对应 $[S^n]\otimes a$ 至多差一个 Koszul 符号，而这里从第二至第 $n$ 页无非零微分。因此

$$
d_n(a\cdot u)=(-1)^j a*v .
\tag{47.2}
$$

由前章的 $d_n$ 同构可知，右乘 $v$ 在任意非负度数均给出同构 $H_j(X;\mathbb Z)\to H_{j+d}(X;\mathbb Z)$。

**定理 47.1。** 球面基点环路的 Pontryagin 同调环为单生成元的自由结合整代数

$$
H_*(\Omega_p S^n;\mathbb Z)=\mathbb Z\langle v\rangle,\qquad |v|=d.
\tag{47.3}
$$

**证明。** 从零次单位类出发，反复使用右乘 $v$ 的同构，得到 $v^k$ 是 $H_{kd}(X;\mathbb Z)$ 的整数生成元。其他度数同调为零。结合性给 $v^iv^j=v^{i+j}$，所以映射从自由结合代数到同调环在每个度数上为同构。单生成元下可写成通常的多项式符号 $\mathbb Z[v]$，但当 $d$ 为奇数时不能误加分次交换关系 $v^2=-v^2$，因为此时 $v^2$ 仍为非零的自由生成元。$\square$

## 47.2 对角映射与交叉项的符号

对角映射 $\delta:X\to X\times X$ 及整数 Künneth 同构给

$$
\Delta a=\delta_*a\in H_*(X;\mathbb Z)\otimes H_*(X;\mathbb Z).
$$

由于对角映射与拼接相容（分别在两副本中拼接），$\Delta$ 是代数同态，然而目标的张量代数乘积有符号：

$$
(a\otimes b)(c\otimes e)=(-1)^{|b||c|}(a*c)\otimes(b*e).
\tag{47.4}
$$

最低正度数 $d$ 与道路连通性使 $\Delta v$ 只能有 $v\otimes1$ 和 $1\otimes v$ 两项。两侧投影与对角复合均为恒等，确定两项系数为一。故

$$
\Delta v=v\otimes1+1\otimes v.
\tag{47.5}
$$

这样的元素称为本原元。记 $A=v\otimes1$、$B=1\otimes v$，则 $BA=(-1)^{d^2}AB$。当 $d$ 为偶数时它们交换，故普通二项式展开

$$
\Delta(v^k)=\sum_{i=0}^k\binom{k}{i}v^i\otimes v^{k-i}.
\tag{47.6}
$$

当 $d$ 为奇数时，$AB+BA=0$，所以 $\Delta(v^2)=v^2\otimes1+1\otimes v^2$；两个平方项均为偶次，彼此交换，且与 $A,B$ 交换。因此

$$
\begin{aligned}
\Delta(v^{2k})&=\sum_{i=0}^k \binom{k}{i}v^{2i}\otimes v^{2(k-i)},\\
\Delta(v^{2k+1})&=\sum_{i=0}^k\binom{k}{i}
\bigl(v^{2i+1}\otimes v^{2(k-i)}
+v^{2i}\otimes v^{2(k-i)+1}\bigr).
\end{aligned}
\tag{47.7}
$$

这些等式在整数群上成立，奇次交叉项消去并不需要把二除掉。特别当 $d$ 为奇数时，$v$ 和 $v^2$ 都是本原元，但 $v^3$ 不是，因为其展开含两个不同的非零混合项。

## 47.3 对偶环：除幂代数不是普通多项式代数

定理 47.1 给出 $H_m(X;\mathbb Z)$ 的整数基：当 $m=kd$ 时基为 $v^k$，其他度数的群为零。设 $R$ 为有单位的交换环，约定 $H_{-1}(X;\mathbb Z)=0$。上同调普遍系数定理给出短正合列（Hatcher, *Algebraic Topology*, §3.1, 定理 3.2）

$$
0\to\operatorname{Ext}^1_{\mathbb Z}(H_{m-1}(X;\mathbb Z),R)\to H^m(X;R)
\to\operatorname{Hom}_{\mathbb Z}(H_m(X;\mathbb Z),R)\to0,
\qquad m\ge0.
$$

因为 $H_{m-1}(X;\mathbb Z)$ 自由，左端的 $\operatorname{Ext}^1$ 群为零，故 Kronecker 配对把上同调群同构地映到同调群的 $R$ 值对偶。取 $R=\mathbb Z$，记 $\xi_k\in H^{kd}(X;\mathbb Z)$ 为 $v^k$ 的对偶，即 $\langle\xi_k,v^k\rangle=1$。单位为 $\xi_0$。取通常外积配对与对角的杯积约定，则杯积系数由 $\Delta$ 的对应项读出；若使用带 Koszul 符号的对偶张量约定，下面非零项至少有一个偶次因子，配对符号仍为正。

**定理 47.2（整系数杯积环）。** 若 $n$ 为奇数，即 $d$ 为偶数，

$$
\xi_i\smile\xi_j=\binom{i+j}{i}\xi_{i+j},\qquad
H^*(X;\mathbb Z)\cong\Gamma_{\mathbb Z}(x),\quad |x|=d.
\tag{47.8}
$$

此处除幂代数 $\Gamma_{\mathbb Z}(x)$ 定义为具有自由整数基 $\{x^{[k]}:k\ge0\}$、单位 $x^{[0]}$，且 $x^{[i]}x^{[j]}=\binom{i+j}{i}x^{[i+j]}$ 的分次代数，$|x^{[k]}|=kd$。若 $n$ 为偶数，即 $d$ 为奇数，

$$
H^*(X;\mathbb Z)
\cong\Lambda_{\mathbb Z}(e)\otimes\Gamma_{\mathbb Z}(y),
\qquad |e|=d,\quad |y|=2d.
\tag{47.9}
$$

其明确对应为 $e=\xi_1$、$y^{[k]}=\xi_{2k}$、$e\,y^{[k]}=\xi_{2k+1}$。

**证明。** 将 $\xi_i\smile\xi_j$ 与 $v^{i+j}$ 配对，杯积的定义正给对角余乘法上相应的系数。偶数 $d$ 时用 (47.6)，得到 (47.8)。奇数 $d$ 时用 (47.7)，任意两个奇下标的积为零，两个偶下标的积由普通二项系数控制，奇偶下标混合时由同样二项系数控制。具体若 $r,s\ge0$，有

$$
\begin{aligned}
\xi_{2r}\xi_{2s}&=\binom{r+s}{r}\xi_{2r+2s},\\
\xi_{2r+1}\xi_{2s}&=\binom{r+s}{r}\xi_{2r+2s+1},\\
\xi_{2r+1}\xi_{2s+1}&=0 .
\end{aligned}
\tag{47.10}
$$

偶次与奇次杯积可交换，故这些关系恰是 (47.9) 的两个因子及其张量环的关系；所给对应逐度双射自由整数基，证明环同构。$\square$

整系数下，$d$ 为偶数时有 $\xi_1^k=k!\xi_k$。例如 $\xi_1^2=2\xi_2$，所以 $\xi_1$ 的整系数多项式在次数 $2d$ 只能给出 $\xi_2$ 的偶数倍。$d$ 为奇数时，偶次因子同样有除幂关系 $y^k=k!\,y^{[k]}$。特别是 $y^2=2y^{[2]}$，而 $e^2=0$，所以由 $e,y$ 生成的整系数子代数在次数 $4d$ 只有 $y^{[2]}$ 的偶数倍。

系数映射 $\mathbb Z\to R$ 诱导分次环同态 $H^*(X;\mathbb Z)\otimes_{\mathbb Z}R\to H^*(X;R)$。由 Kronecker 配对对系数的自然性，$\xi_k\otimes 1$ 对应取值 $v^k\mapsto 1_R$ 的同态，故在次数 $kd$ 给出自由秩一 $R$-模的同构。其余度数两边都为零，因此这是分次环同构。

在 $\mathbb Q$ 中，每个 $k!$ 都可逆，因而每个除幂基元都可写成一次除幂的普通幂除以 $k!$。有理杯积环在 $d$ 为偶数时是 $\mathbb Q[x]$，在 $d$ 为奇数时是 $\Lambda_{\mathbb Q}(e)\otimes_{\mathbb Q}\mathbb Q[y]$，其中 $|y|=2d$。

## 47.4 模素数的除幂结构

在上一节的系数变换同构中取 $R=\mathbb F_{p_0}$，便得到模素数的杯积环。整系数除幂关系的二项系数可直接模 $p_0$ 约化。这里以 $p_0$ 表示素数，球面基点仍记作 $p$。

**命题 47.3。** 若 $x$ 是偶数正度数的除幂生成元，则

$$
\Gamma_{\mathbb F_{p_0}}(x)\cong
\bigotimes_{r=0}^{\infty}\mathbb F_{p_0}[z_r]/(z_r^{p_0}),
\qquad z_r=x^{[p_0^r]},\quad |z_r|=p_0^r|x|.
\tag{47.11}
$$

无限张量积指每个单项式只涉及有限多个因子。

**证明。** 在整数除幂环中 $(x^{[h]})^a=((ah)!/(h!)^a)x^{[ah]}$。取 $h=p_0^r,a=p_0$，由阶乘的素因子计数公式

$$
\nu_{p_0}(m!)=\sum_{k\ge1}\left\lfloor m/p_0^k\right\rfloor
=\frac{m-s_{p_0}(m)}{p_0-1}
$$

（$s_{p_0}(m)$ 为数字和），得到该系数的 $p_0$ 进指数为一，故 $z_r^{p_0}=0$。对任意整数 $k\ge0$，写成唯一的 $p_0$ 进制展开 $k=\sum_r a_rp_0^r$，其中 $0\le a_r<p_0$。整数除幂乘积规则给

$$
\prod_r z_r^{a_r}=
\frac{k!}{\prod_r (p_0^r!)^{a_r}} x^{[k]} .
$$

利用 $s_{p_0}(k)=\sum_r a_r$，该系数的 $p_0$ 进指数为零，因此在模素数域上非零。这些截断单项式分别对应各个 $k$ 的一维基，给出逐度双射。$\square$

例如 $\Omega S^3$ 的最低正度数是二，模二杯积环有次数 $2,4,8,\ldots$ 的独立平方零生成元；而 $\Omega S^2$ 另有一次外生成元，除幂部分同样从次数二起。即使两种空间各自的同调群都无挠，整数乘法信息依旧对模素数的杯积有不可忽略的影响。

## 习题

<div data-mb-exercise="ch47-ex01">

**习题 47.1。** 当 $n=3$，计算 $\Delta(v^4)$，并求 $\xi_1^4$ 和 $\xi_2^2$。

</div>

<div data-mb-exercise="ch47-ex02">

**习题 47.2。** 当 $n=4$，计算 $\Delta(v^5)$ 及 $\xi_3\xi_2$、$\xi_3\xi_1$。

</div>

<div data-mb-exercise="ch47-ex03">

**习题 47.3。** 证明任意 $n\ge2$ 时，整系数杯积环不是有限生成的整代数。

</div>

<div data-mb-exercise="ch47-ex04">

**习题 47.4。** 对 $\Omega S^3$ 的模三杯积环，用 (47.11) 写出次数十的生成元，并确定 $(x^{[3]})^3$。

</div>

<div data-mb-exercise="ch47-ex05">

**习题 47.5。** 证明在有理同调代数中，正次数本原元在 $d$ 为偶数时仅由 $v$ 张成，在 $d$ 为奇数时由 $v,v^2$ 张成。这里允许元素不是齐次的。

</div>

[查看本章题解](SOLUTIONS.md#第四十七章)
