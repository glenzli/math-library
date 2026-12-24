# 第三十章　顶点还没有走出第一步，怎样进入 K 群

在无限路径空间里，从一个顶点出发总能去某条首边。在有限路径空间里却还多出一种可能：停在起点、根本没走。这一点留下的投影虽只有秩一，却给出图代数 K 群的全部整数关系。我们先把有限路径中的缺陷逐顶点展开，再用六项正合列解释为什么是邻接矩阵的转置。算出两个群后，还会保留单位元在余核中的位置，避免把同群的两张图误认为给出同一个带单位代数。

## 30.1　有限路径上的紧算子来自各自的零步

沿用[上一章](29_finite_graph_cstar_algebras_and_gauge_core.md)的有限无汇图与邻接矩阵 $A$。令 $E^*$ 包含所有有限路径及长度零的顶点。有限路径空间 $\ell^2(E^*)$ 上令 $P_v$ 选出起于 $v$ 的路径，$T_e$ 在允许时加首边 $e$；记 $\mathcal T_E=C^*(P_v,T_e)$。对相同起点的路径按第一条边分割，这次留下
$$
Q_v=P_v-\sum_{s(e)=v}T_eT_e^*=|\delta_v\rangle\langle\delta_v|,
\tag{30.1}
$$
即顶点真空向量的秩一投影。令 $H_v$ 由所有**终止于** $v$ 的有限路径张成。尽管 $P_v$ 检查起点，所有生成算子都保持终点，故每个 $H_v$ 是约化子空间。若 $\mu,\nu$ 都止于 $v$，则
$$
T_\mu Q_v T_\nu^*=|\delta_\mu\rangle\langle\delta_\nu|.
\tag{30.2}
$$
因为去掉 $\nu$ 前缀后，$Q_v$ 只让恰好剩下长度零路径的输入通过。这些算子在 $H_v$ 上就是全套矩阵单位。按终点的紧算子直和 $I_E=\bigoplus_v\mathcal K(H_v)$ 已含在 $\mathcal T_E$ 中，又因终点分块而是理想。由 (30.2)，它正是由全部 $Q_v$ 生成的闭理想。

模去 $I_E$ 后，像满足 (29.1)。各 $P_v$ 的像不为零：无汇保证有从 $v$ 出发、任意长度的路径，所以 $P_v$ 不是紧算子。而 $\delta_\mu\mapsto z^{|\mu|}\delta_\mu$ 实现的圆周作用保此理想，故商代数具有规范作用。上一章的唯一性定理遂给恰当的短正合列
$$
0\longrightarrow I_E\longrightarrow\mathcal T_E
\longrightarrow C^*(E)\longrightarrow0 .
\tag{30.3}
$$
这里没有把不同终点的紧算子混为整个 Hilbert 空间上的一块；那些跨终点的矩阵单位不在这份扩张的核里。

## 30.2　把一列整数关系送进六项列

**外引输入。** 对一个 $C^*$-对应 $X$，系数代数嵌入其 Fock–Toeplitz 代数诱导 $K_0,K_1$ 上的同构；见 [Katsura 的原论文命题 6.5、8.2](https://arxiv.org/pdf/math/0309088#page=17)。前一命题确认 Fock 表示给普遍 Toeplitz 代数，后一命题给 K 群同构。本节只把该结论用于下面这份有限图的系数代数，使用的是不要求右模充满的 Katsura 形式，因此不另假定每个顶点都有入边。

在本例中，系数代数是 $\mathbb C^V$。用边向量 $\xi_e$ 作对应 $X$ 的复基，系数从左边依 $s(e)$ 作用、从右边依 $r(e)$ 作用，并给内积 $\langle \xi_e,\xi_f\rangle=\delta_{e,f}\mathbf e_{r(e)}$，其中 $\mathbf e_v$ 是顶点坐标投影。这是一个右 Hilbert 模，左作用在该基中为可取伴随的对角算子；张量积上的平衡关系只保留终点接得上下一边起点的串。因此其 Fock 模由各长度的路径组成；取 $\mathbb C^V$ 在 $\ell^2(V)$ 上的忠实坐标表示，再张量到 Hilbert 空间，正是上面的 $\ell^2(E^*)$。这个表示在原模算子上也忠实：每个 $v$ 的右坐标子模分别被保留为 $H_v$，非零算子必在至少一个块上非零。系数中的 $\mathbf e_v$ 对应 $P_v$，造路算子就是 $T_e$。

故 $K_0(\mathcal T_E)\cong\mathbb Z^V$，基取 $[P_v]$，且 $K_1(\mathcal T_E)=0$。对紧算子理想，$K_0(I_E)\cong\mathbb Z^V$，各块的秩一基可取 $[Q_v]$，且 $K_1(I_E)=0$；有限维的块同样成立。在包含映射下，(30.1) 中的正交分解和偏等距等价 $T_eT_e^*\sim T_e^*T_e=P_{r(e)}$ 给
$$
[Q_v]\longmapsto[P_v]-\sum_{s(e)=v}[P_{r(e)}].
\tag{30.4}
$$
所以第 $v$ **列**是从 $v$ 发出的边按终点统计的负数再加上顶点本身，映射矩阵为 $I-A^{\mathsf T}$。

**定理 30.1（有限无汇图的 K 群）。** 有
$$
K_0(C^*(E))\cong\operatorname{coker}(I-A^{\mathsf T}),\qquad
K_1(C^*(E))\cong\ker(I-A^{\mathsf T}).
\tag{30.5}
$$
在余核中，$[1]$ 对应所有顶点坐标基向量之和。

**证明。** 将 (30.3) 代入[第二十七章的六项正合列](27_six_term_k_theory_and_toeplitz_defect_index.md)。两组 $K_1$ 已知为零，故剩下
$$
0\longrightarrow K_1(C^*(E))\longrightarrow\mathbb Z^V
 \xrightarrow{\ I-A^{\mathsf T}\ }\mathbb Z^V
 \longrightarrow K_0(C^*(E))\longrightarrow0 .
$$
正合性分别识别核与余核。商映射将 $[P_v]$ 送到 $[p_v]$，而 $1=\sum_v p_v$，故单位元类恰为所述向量。$\square$

例如 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$ 时，$I-A^{\mathsf T}$ 两列均为 $(-1,-1)^{\mathsf T}$。其整数核由 $(1,-1)^{\mathsf T}$ 生成，余核由第一顶点生成且第二顶点等于其负元。因此两群都同构于 $\mathbb Z$，却有 $[1]=0$；这不意味着算子代数的单位元是零。

## 30.3　交换两个矩阵因子会保留什么

设两个非负整数方阵分别为 $A=RS$、$B=SR$，其中 $R,S$ 可为矩形，两图均无汇。则 $R^{\mathsf T}$ 与 $S^{\mathsf T}$ 分别给 (30.5) 中两图间的核、余核映射，且互逆。的确，
$$
R^{\mathsf T}(I-A^{\mathsf T})=(I-B^{\mathsf T})R^{\mathsf T},
\qquad
S^{\mathsf T}(I-B^{\mathsf T})=(I-A^{\mathsf T})S^{\mathsf T}.
$$
因此先用一个再用另一个，其复合分别为 $A^{\mathsf T}$ 或 $B^{\mathsf T}$。它们在对应的核上等于恒等；在余核上与恒等相差原关系矩阵的一个像，也等于恒等。这是纯整数群上的结论，不保证得到保单位的代数同构：顶点单位向量经 $R^{\mathsf T}$ 后未必是另一图的全一向量。练习 30.5 将这种区别做成一项两顶点计算。

## 习题

[查看本章题解](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 一个顶点有 $d\ge1$ 条自环。计算两组 K 群及单位类，分别指出 $d=1$、$d=2$ 和 $d>2$ 的区别。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 对 $A=\begin{pmatrix}3&1\\2&3\end{pmatrix}$，写出转置关系矩阵并计算 $K_0,K_1$ 与单位类。逐项解释哪列来自第一顶点。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 对 $A=\begin{pmatrix}5&2\\2&5\end{pmatrix}$，作显式整数行列变换，求两组 K 群。另求 $[1]$ 的阶，勿把经过行变换后的单位向量误认为原来的全一向量。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 对有一条 $v\to w$ 边、一个 $w$ 自环的图计算两组 K 群及单位类。再用矩阵值连续函数模型，在 $M_2(C(\mathbb T))$ 中给出边和顶点，验证结果。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 取 $R=(1,2)$、$S=(1,1)^{\mathsf T}$。计算 $A=RS$、$B=SR$ 的两组 K 群，写出单位类在两图间的比较，并据此判断两带单位代数能否同构。

</div>
