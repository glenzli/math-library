# 第三十三章　一个最小特征值，怎样给独立集和强积同时设限

上一章对五边形选出了三维向量，困难在于猜一组恰好正交的方向。如果只想先做出一份上界证书，可以反过来问：图的邻接矩阵离正半定有多远？将它平移到正半定边界时，非邻接位置仍保留零；而规则性会让所有向量在同一条轴上的投影相同。我们先把另一个常用的矩阵上界写清楚，然后看这一个最小特征值如何同时控制图本身的独立集和反复强积后的增长。

## 33.1　可以用哪些矩阵松弛独立集

本章只讨论非空有限简单图 $G$，顶点数为 $n$。对实对称矩阵，用 $X\succeq0$ 表示其二次型非负，矩阵内积记作 $\langle Z,X\rangle_F=\sum_{i,j}Z_{ij}X_{ij}$。记 $J=\mathbf 1\mathbf 1^\mathsf T$ 为全一矩阵。定义 Lovász 的矩阵参数
$$
 \vartheta(G)=\max\{\langle J,X\rangle_F:\ X\succeq0,\
 \operatorname{tr}X=1,\ X_{ij}=0\ \ (ij\in E(G))\}.
\tag{33.1}
$$
用 $\operatorname{tr}X=1$ 将规模固定，否则可以把一个矩阵任意放大。可行域非空（取 $I/n$），且 $X_{ii}\ge0$、$\sum_iX_{ii}=1$，二阶主子式又给 $|X_{ij}|^2\le X_{ii}X_{jj}$。这些条件表明可行域闭且有界，故最大值存在。

若 $S$ 是非空独立集，取 $X=\mathbf 1_S\mathbf 1_S^\mathsf T/|S|$，就是一份可行矩阵，目标值为 $|S|$。这证明 $\alpha(G)\le\vartheta(G)$。注意一般的可行矩阵不必像这个例子一样秩一；放松的正是「来自同一个顶点子集」的要求。

**命题 33.1（分数团覆盖给矩阵上界）。** 有 $\vartheta(G)\le\chi_f(\overline G)$。

**证明。** 把任一可行 $X$ 写成向量 $u_i$ 的 Gram 矩阵，即 $X_{ij}=\langle u_i,u_j\rangle$。迹约束是 $\sum_i\|u_i\|^2=1$，目标值是 $\|\sum_i u_i\|^2$。若总和为零，断言立即成立。否则令单位轴 $c$ 沿总和方向。对 $u_i\ne0$ 记 $\widehat u_i=u_i/\|u_i\|$、$y_i=|\langle c,\widehat u_i\rangle|^2$；对零向量令 $y_i=0$。在任一团内，所有非零向量两两正交，因为边位置的矩阵项为零。故该团的总价格不超过一，$y_i$ 是补图的可行顶点价格。由 Cauchy–Schwarz，
$$
 \left\|\sum_i u_i\right\|^2
 =\left(\sum_i\langle c,u_i\rangle\right)^2
 \le \left(\sum_i\|u_i\|^2\right)\left(\sum_i y_i\right)
 =\sum_i y_i.
$$
这个价和由分数着色的弱对偶不超过 $\chi_f(\overline G)$。对所有可行矩阵取最大值即可。$\square$

这里用边位置的零，是为了让**团内**的向量互相正交；下一节用于强积的 Gram 矩阵则在**非边位置**取零。两个矩阵承担不同任务，不应互换。矩阵参数的多种等价形式及相关夹逼可参见 Knuth 的原始讲义 [The Sandwich Theorem](https://arxiv.org/abs/math/9312214)。本章只用 (33.1) 和显式上界，不以一般等价定理代替下面的计算。

## 33.2　上界也可以用一张矩阵证书

**引理 33.2（边支撑证书）。** 设实对称矩阵 $Z$ 的非零项只出现在（非对角的）边位置。若实数 $t$ 使 $tI+Z-J\succeq0$，则 $\vartheta(G)\le t$。

**证明。** 对任一可行 $X$，$\langle Z,X\rangle_F=0$。两个正半定矩阵的内积非负，因为可将其中一个写成外积和，逐项变成另一个矩阵的非负二次型。故 $0\le\langle tI+Z-J,X\rangle_F=t-\langle J,X\rangle_F$。取最大即得结论。$\square$

令 $A$ 为邻接矩阵，假设 $G$ 为 $d$-规则图且 $d>0$，不要求连通。令 $-s$ 为其最小特征值；因 $\operatorname{tr}A=0$ 且 $d$ 是正特征值，$s>0$。取
$$
 t=\frac{ns}{d+s},\qquad Z=\frac{n}{d+s}A .
\tag{33.2}
$$
在 $\mathbf1$ 上有 $A\mathbf1=d\mathbf1$，因此 $tI+Z-J$ 给零；在其正交补上 $J$ 给零，每个邻接特征方向的对应值是 $n(s+\lambda)/(d+s)\ge0$。所以 (33.2) 是证书，得到**规则图的比率界**
$$
 \alpha(G)\le\vartheta(G)\le \frac{ns}{d+s}.
\tag{33.3}
$$
也得到普通色数下界 $\chi(G)\ge 1+d/s$：任一颜色类不超过 $\alpha(G)$ 个点，而全部顶点至少需要 $n/\alpha(G)$ 个颜色。

## 33.3　同一个数怎样上升到任意强积

矩阵 $B=I+A/s$ 也是正半定的，且对角为一。将它写成单位向量 $v_i$ 的 Gram 矩阵，两个不同且不相邻的顶点在这里恰有零内积。又因 $B\mathbf1=(1+d/s)\mathbf1$，向量总和的平方长度为 $n(1+d/s)$。于是单位轴
$$
 c=\frac{\sum_i v_i}{\sqrt{n(1+d/s)}}
$$
与每个 $v_i$ 的平方投影都是 $(1+d/s)/n$。代入[上一章的张量正交上界](32_strong_graph_products_and_pentagon_capacity.md)便得 $\Theta(G)\le ns/(d+s)$。这个证书与 (33.2) 恰好给同一个上界，但分别控制的是容量和 (33.1)；这里只使用规则图的两个直接构造，没有从一个结果未经证明地推出另一个。

例如若图为非空的 $d$-规则二部图，两侧顶点数相等（各侧度数之和都等于边数）。在两侧赋相反符号的向量给出特征值 $-d$。任一实向量 $x$ 都满足 $|x^\mathsf T A x|\le d\|x\|^2$，因每条边上的 $2|x_i x_j|$ 可用 $x_i^2+x_j^2$ 控制；故 $s=d$。二部图的一侧正好是大小 $n/2$ 的独立集，(33.3) 和容量上界都取等。

## 习题

<div data-mb-exercise="ch33-ex01">

直接从 (33.1) 求 $\vartheta(K_n)$ 与 $\vartheta(\overline{K_n})$。在无边图的情形给出一份达到上界的矩阵。

</div>

<div data-mb-exercise="ch33-ex02">

设 $G$ 是 $r$ 个 $K_m$ 的不交并，其中 $m\ge2$。求邻接矩阵的最大和最小特征值，再由规则图证书求 $\vartheta(G)$ 与 $\Theta(G)$ 的精确值。

</div>

<div data-mb-exercise="ch33-ex03">

对 $d$-规则二部图，逐手核对 (33.2) 给矩阵上界的 $t$、$Z$ 和 (33.3) 后的单位轴平方投影。解释为什么得到容量取等不需要先算强积的谱。

</div>

<div data-mb-exercise="ch33-ex04">

三点路 $P_3$ 不是规则图。取 $Z=A$，验证 $2I+Z-J\succeq0$，再给出一份矩阵下界，从而得到 $\vartheta(P_3)=2$。

</div>

<div data-mb-exercise="ch33-ex05">

设 $X$ 是 (33.1) 的可行矩阵，且 $X_{ii}=0$。证明整条第 $i$ 行和第 $i$ 列都为零；若在 (33.1) 中强制该对角元为零，该问题等价于对删去顶点 $i$ 后的非空图求矩阵参数。

</div>

[本章习题解答](SOLUTIONS.md#第三十三章)
