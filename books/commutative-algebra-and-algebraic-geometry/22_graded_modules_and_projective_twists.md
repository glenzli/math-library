# 第二十二章　如何把一份齐次式看成射影空间上的截面

在射影平面上，$T_0T_1$ 不是一个不依赖坐标缩放的数值函数；但在 $T_i\ne0$ 的图中，可以用 $T_i^2$ 作单位，把它写成二次比例。换图时比例变了，描述的截面不变。这种「每张图有不同单位」的规则不仅适用于多项式，也能把任意分次模变成射影空间上的层。

## 22.1　局部化以后取零次

沿用[上一章](21_projective_spaces_and_universal_closedness.md)的 $P=A[T_0,\ldots,T_r]$、$X=\mathbf P_A^r$ 及图 $U_i$；各变量次数为一。对分次 $P$-模 $M=\bigoplus_{e\in\mathbb Z}M_e$，记 $M_{T_i}$ 为关于 $T_i$ 的局部化，用 $\deg(m/T_i^a)=\deg(m)-a$ 赋给它分次。将 $M$ 变成 $X$ 上的拟凝聚层 $\widetilde M$ 的办法是：在 $U_i$ 上，取由 $\bigl(M_{T_i}\bigr)_0$ 确定的仿射模层。这种仿射模层在主开集上的截面，就是把对应的模再局部化（《层论与层上同调》第十章）。

**命题 22.1（分次模的层化）。** 上述仿射模层能自然粘合。它们构成从分次模、次数零同态到拟凝聚层的正合函子。

**证明。** $U_i\cap U_j$ 是 $U_i$ 上的主开，其中 $T_j/T_i$ 可逆。在该开上继续对零次元局部化，得到自然同构
$$
\bigl((M_{T_i})_0\bigr)_{T_j/T_i}
\cong (M_{T_iT_j})_0.
\tag{22.1}
$$
右边的齐次零次分式可写作 $m/(T_i^aT_j^b)$，其中 $\deg(m)=a+b$，等于左边的 $(m/T_i^{a+b})(T_j/T_i)^{-b}$。反向映射由同一分式代换给出，并尊重等价关系：通分时多乘 $T_i,T_j$ 正是两边都允许的局部化。混合非齐次元素按次数取零次即可。由 (22.1)，三重交的两种过渡都把分式送入同一个混合局部化，满足粘合条件。分次同态尊重这些映射。局部化保持正合，分次模的短正合列对每个次数也正合，故在每张图上保持正合；层的正合可在茎上检查，得到结论。

**例 22.2（哪些模会消失）。** 若 $P_+=(T_0,\ldots,T_r)$，则 $P/P_+$ 即使非零，其层化也为零，因为每张图上都把一个本来作用为零的 $T_i$ 变成了单位。对比 $P/(T_0)$：除了在 $U_0$ 上消失，它在其余图还可以非零，记录的是射影超平面 $T_0=0$ 上的结构层。若换成 $P/(T_0^2)$，非空图上亦保留平方为零的一阶法向坐标。可见层化抛弃的是所有标准图都看不见的信息，不是一律抛弃幂零数据。

## 22.2　扭层如何换单位

**定义 22.3。** 令 $M(d)_e=M_{d+e}$，称为分次平移。定义 $\mathcal O_X(d)=\widetilde{P(d)}$。此处 $d$ 是扭数，$e$ 只表示模的分次。于 $U_i$，将 $\bigl(P(d)_{T_i}\bigr)_0$ 写成 $\bigl(P_{T_i}\bigr)_d$；它以 $w_i=T_i^d$ 为自由生成元。即使 $d<0$，$T_i$ 在本图也可逆。重叠上
$$
w_j=(T_j/T_i)^d\,w_i.
\tag{22.2}
$$
故 $\mathcal O_X(d)$ 是线丛。局部框架相乘给出 $\mathcal O_X(d)\otimes\mathcal O_X(e)\cong\mathcal O_X(d+e)$，且 $\mathcal O_X(0)=\mathcal O_X$。

**命题 22.4（全局截面）。** 若 $r\ge1$，自然映射 $P_d\to H^0(X,\mathcal O_X(d))$ 是同构，约定 $P_d=0$ 对 $d<0$。

**证明。** 将每张图的局部截面嵌入全 Laurent 多项式环 $A[T_0^{\pm1},\ldots,T_r^{\pm1}]$ 的第 $d$ 层。各嵌入保持单项式基，即使 $A$ 有零因子也成立。局部式在两图重叠相同，当且仅当在这个共同的 Laurent 环中相同，因为重叠的环及其齐次片也注入其中。故全局截面正是这些局部空间的交。对每个 $T_j$，可取 $i\ne j$；在 $U_i$ 的表达中只有 $T_i$ 可以带负指数，所以 $T_j$ 在每项的指数都必须非负。于是交集恰为总次数 $d$ 的普通多项式。反过来，任意这样的多项式在每张图都给出局部式，当然相容。

例如 $\mathbf P_A^2$ 上 $T_0T_1$ 是 $\mathcal O(2)$ 的一个截面。在 $U_0$ 用 $T_0^2$ 作单位，它的系数是 $T_1/T_0$；在 $U_1$ 用 $T_1^2$ 作单位，系数是 $T_0/T_1$。两套系数不是同一个函数，配上 (22.2) 的两个单位后，才给同一截面。

## 22.3　看见坐标微分：Euler 正合列

**定理 22.5。** 设 $r\ge1$。把相对 Kähler 微分 $\Omega^1_{X/A}$ 理解为各仿射图上[微分模](14_kahler_differentials.md)的粘合，有正合列
$$
0\longrightarrow\Omega^1_{X/A}\longrightarrow
\mathcal O_X(-1)^{\oplus(r+1)}
\xrightarrow{\ (T_0,\ldots,T_r)\ }\mathcal O_X
\longrightarrow0.
\tag{22.3}
$$

**证明。** 中间映射由分次模同态 $P(-1)^{r+1}\to P$ 的各分量乘 $T_\ell$ 给出。其余核是 $P/P_+$，按例 22.2 层化为零，故层态射满射。固定 $U_i$，设 $u_\ell=T_\ell/T_i$ 并令 $u_i=1$。以 $v_\ell^{(i)}$ 表示中间项第 $\ell$ 个副本的单位 $T_i^{-1}$，于是 $v_\ell^{(i)}$ 映到 $u_\ell$。因为 $v_i^{(i)}$ 映到一，核在本图上的自由基为
$$
k_\ell^{(i)}=v_\ell^{(i)}-u_\ell v_i^{(i)}\qquad(\ell\ne i).
$$
令 $k_i^{(i)}=0$ 只用于简写。微分模在此图也自由，以 $du_\ell$（$\ell\ne i$）为基；拟将 $du_\ell$ 送至 $k_\ell^{(i)}$。

在 $U_i\cap U_j$ 上，新坐标是 $u_\ell/u_j$，且 $v_\ell^{(j)}=u_j^{-1}v_\ell^{(i)}$。从而
$$
k_\ell^{(j)}
=u_j^{-1} k_\ell^{(i)}-u_\ell u_j^{-2}k_j^{(i)}.
$$
这正是 $d(u_\ell/u_j)=u_j^{-1}du_\ell-u_\ell u_j^{-2}du_j$ 的换图公式，也包括 $\ell=i$ 时 $du_i=0$ 的情形。因此各图上的核与微分模的同构粘合，给出 (22.3)。与[下一章](23_cohomology_of_projective_twists.md)的计算结合，可以看到齐次式的次数与相对维数怎样同时进入上同调。

对照资料：[The Stacks Project：Quasi-coherent sheaves on Proj](https://stacks.math.columbia.edu/tag/01MJ)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 在 $X=\mathbf P_A^2$ 上对 $P(-2)\xrightarrow{T_0T_1}P$ 层化。证明箭头仍单射，写出余核在 $U_0,U_1,U_2$ 上的环，并解释得到的是哪两个闭集的并。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 在 $\mathbf P_A^1$ 中取分次模 $M=P/(T_0,T_1)$。当 $A\ne0$ 时，证明 $M_0\to H^0(X,\widetilde M)$ 不是同构；为什么这和命题 22.4 不矛盾？

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 求 $\mathbf P_{\mathbb Z}^2$ 上 $\mathcal O(2)$ 的全局截面基，并在 $U_1$ 以 $T_1^2$ 作单位，写出对应六个系数。另求 $\mathcal O(-1)$ 的全局截面。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 在 $\mathbf P_A^1$ 的两个图上直接用坐标 $t=T_1/T_0$、$u=T_0/T_1$ 计算微分换图，说明 $\Omega^1_{X/A}\cong\mathcal O_X(-2)$。说明哪里要选一个负号。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 对 (22.3) 取行列式线丛，证明 $\bigwedge^r\Omega^1_{X/A}\cong\mathcal O_X(-r-1)$；说明为什么可以用每张仿射图上的分裂计算，又不需要全局分裂。

</div>
