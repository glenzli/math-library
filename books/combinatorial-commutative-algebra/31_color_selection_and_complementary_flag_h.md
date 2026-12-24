# 第三十一章　选色子复形与互补旗标数

在一个三色复形里保留两色，剩下的只是一个图。这个图连不连通，是整体的 Cohen–Macaulay 条件会控制的事情；它有多少个独立的圈，又恰好是一个旗标系数。若整个复形是球面，还能从删掉图后剩下的区域反读这个数。关键是“删色”不是一般的删顶点：留下的是一整组独立的颜色次数。

## 31.1　只选一部分颜色，怎样保留正则性

沿用[第三十章](30_balanced_face_rings_and_colored_parameters.md)的 $d$、$K$、$\kappa$、$R$ 和 $\theta_i$。给 $S\subseteq[d]$，置
$$
\Delta_S=\{F\in\Delta:\kappa(F)\subseteq S\}.
$$
任何 $F\in\Delta_S$ 都可在 $\Delta$ 内扩张到含每色一个顶点的极大面，再在该面里只保留所选颜色，所以 $\Delta_S$ 仍纯，维数为 $|S|-1$。若颜色来自偏序集的秩，这一操作叫作**秩选择**。$S$ 为空时约定 $\Delta_S=\{\varnothing\}$，面环就是 $K$。

**定理 31.1（选色保持 Cohen–Macaulay）。** 若 $K[\Delta]$ 是 Cohen–Macaulay，则每个 $K[\Delta_S]$ 也是 Cohen–Macaulay。$\Delta_S$ 的旗标系数正是原 $h_T$ 中 $T\subseteq S$ 的那些。对于非空 $S$，
$$
h_S=\dim_K\widetilde H_{|S|-1}(\Delta_S;K).
\tag{31.1}
$$

**证明。** 由面单项式基可知，$K[\Delta_S]$ 可以认作 $R$ 的子代数，即所有颜色次数在 $S$ 外为零的分量之和。第三十章给 $R$ 一个按颜色齐次的自由 $K[\theta_1,\ldots,\theta_d]$ 基。因为次数只有非负坐标，能在 $S$ 外为零的分量，只能由次数在 $S$ 外为零的基元，配以 $\theta_i$（$i\in S$）的单项式产生；二者任何一边使用外部颜色都无法消去它的次数。于是限制后的确是 $K[\Delta_S]$ 在 $K[\theta_i:i\in S]$ 上的一组自由基。故逐个模掉所选色和后，尚未模掉的色和乘法仍单射，得到长度 $|S|$ 的正则序列。由面环维数 $|S|$，它就是 Cohen–Macaulay。

若 $T\subseteq S$，颜色集合恰为 $T$ 的面一个也没有变，故式（30.1）的每项不变。对非空 $S$，将 $\Delta_S$ 的各维面数加上空面的贡献作交替和，得到
$$
h_S=(-1)^{|S|-1}\widetilde\chi(\Delta_S).
$$
由[第十章的 Reisner 判据](10_cech_local_cohomology_and_reisner.md)用空面的链接，所有低于 $|S|-1$ 的约化同调为零；高次也超出维数。把唯一可能非零的顶次代入 Euler–Poincaré 等式，得到（31.1）。

例如，对两色 $S=\{i,j\}$，若原面环 Cohen–Macaulay，则选色图必连通，且 $h_S$ 等于边数减顶点数再加一。与直接数边不同，这个数已经去掉沿生成树能相互替换的边。

## 31.2　每个链接都有球面 Euler 数时，颜色可以取补

令 $C=[d]$。设对每个面 $G$（包括空面），其链接满足
$$
\widetilde\chi(\operatorname{lk}_\Delta G)=(-1)^{d-|G|-1}.
\tag{31.2}
$$
组合球面符合此条件；这里对极大面的链接 $\{\varnothing\}$ 用 $\widetilde\chi=-1$。这一节只需（31.2），不额外假定面环 Cohen–Macaulay。

**定理 31.2（旗标的互补对称）。** 若（31.2）成立，则 $h_S=h_{C\setminus S}$ 对所有 $S\subseteq C$ 成立。

**证明。** 设 $F(\mathbf x)=\sum_{G\in\Delta}\prod_{i\in\kappa(G)}x_i$。它在每个变量上次数至多一。考察 $F(-\mathbf1-\mathbf x)$ 的 $x_S$ 系数：每个颜色包含 $S$ 的面 $E$ 给 $(-1)^{|E|}$，而它有唯一颜色恰为 $S$ 的子面 $G$。固定 $G$ 后，余下的 $E\setminus G$ 走遍其链接；于是内层和为
$$
\sum_{E\supseteq G}(-1)^{|E|}
=(-1)^{|G|}\sum_{H\in\operatorname{lk}_\Delta G}(-1)^{|H|}
=(-1)^d ,
$$
最后一步是（31.2）。逐系数比较得 $F(-\mathbf1-\mathbf x)=(-1)^dF(\mathbf x)$。由（30.2），旗标分子 $H(\mathbf t)$ 是 $\prod_i(1-t_i)$ 乘 $F$ 在 $x_i=t_i/(1-t_i)$ 的值。注意 $1/(t_i-1)=-1-t_i/(1-t_i)$，所以
$$
t_C H(t_1^{-1},\ldots,t_d^{-1})
=(-1)^d\prod_i(1-t_i)\,
F\left(\frac1{t_1-1},\ldots,\frac1{t_d-1}\right)=H(\mathbf t).
$$
左式把一项 $t_S$ 改为 $t_{C\setminus S}$，即得结论。这个逐色恒等式比只把同次数系数加在一起更精细。

## 31.3　球面里的几何互补

**命题 31.3（补色诱导子复形就是补集的收缩核）。** 令 $T=C\setminus S$。若 $T$ 非空，$|\Delta|\setminus|\Delta_S|$ 强变形收缩到 $|\Delta_T|$。

**证明。** 在一个点所属单纯形内写出其全局重心坐标 $b_v$，无关顶点置零。在补集内，$T$ 色顶点的坐标和 $u=\sum_{\kappa(v)\in T}b_v$ 为正。把 $S$ 色坐标清零，再将 $T$ 色坐标除以 $u$，得到同一单纯形内的一个 $\Delta_T$ 点。这个公式在共享面上一致且连续；从旧坐标直线插值到新坐标，$T$ 色总权始终为正。若原点已在 $\Delta_T$，所有坐标完全不变。这给强变形收缩。

若 $|\Delta|\cong S^{d-1}$，两组颜色均非空时再用 [Alexander 对偶](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)（推论 3.45 的域系数版本）可得 $\widetilde H_i(\Delta_T;K)\cong\widetilde H^{d-i-2}(\Delta_S;K)$。子复形是紧且局部可缩的真子集，正好满足对偶的条件。如果面环也 Cohen–Macaulay，在 $i=|T|-1$ 时两侧读出 $h_T,h_S$。这解释了球面情形中先删掉一组颜色，再在另一组颜色上复读同一个秩的原因。

## 习题

<div data-mb-exercise="ch31-ex01">

将正八面体的三对对顶顶点分别分给三种颜色。求全部 $h_S$，并指出取两色的图及其唯一独立循环。

</div>

<div data-mb-exercise="ch31-ex02">

两个三角形共用一条边，共用端点为第一、第二色，两个第三顶点都为第三色。求旗标 Hilbert 分子和第一、第三色子图，说明为何这里虽是球盘却不具备旗标互补对称。

</div>

<div data-mb-exercise="ch31-ex03">

在四面体边界的重心细分中，用原面的大小作颜色。取 $S=\{1,3\}$，用面包含关系直接数选色图的顶点和边，证明它连通并求 $h_S$。再用补色单独核对。

</div>

<div data-mb-exercise="ch31-ex04">

从四环出发，在一、二色各取一个原顶点，各加一条只在该顶点接入的悬边，新叶用另一颜色。证明所得平衡图的旗标系数仍满足补色对称，却不满足（31.2）。

</div>

<div data-mb-exercise="ch31-ex05">

用两个互不相交的 $K_{2,2}$ 说明全部旗标系数非负不能倒推出 Cohen–Macaulay。计算其顶次约化同调并与旗标顶系数比较。

</div>
