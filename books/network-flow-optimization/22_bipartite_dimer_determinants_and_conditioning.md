# 第二十二章　二部匹配的行列式，怎样随已知的一条边而更新

若图的顶点分成左右两组，每条边只跨组，上一章同时取两端点的逆矩阵块可以缩成一张更小的行列式。缩小不只是节省计算：用每条边作一个索引，就能将“这几条边都出现”的概率统一成主子式。实际观察时常常已经知道一条边出现，或知道它没有出现；重新计数之前，可以先在这张表里消掉相应的一行一列。这两种观察的修正符号不同，都是由同一条概率恒等式决定的。

## 22.1 让加权的边各有一个索引

仍假设存在完全匹配、所有边权正，且平面定向的匹配项同号。二部图的一次完全匹配覆盖左右各同样数目的顶点，故两边各有 $n$ 点。按左、右两侧分别排列成
$$
K=\begin{pmatrix}0&A\\-A^\top&0\end{pmatrix}.
$$
$A$ 的行属于左点、列属于右点。这个交替矩阵的 Pfaffian 等于 $(-1)^{n(n-1)/2}\det A$：每个项按左点顺序写成相邻的左、右点对，先把右点统一挪到第二半，需要 $n(n-1)/2$ 次交换；之后剩下的符号就是右点配对排列的符号。因此 $|\det A|=Z>0$。在以下概率公式里，使用的是带符号的 $A$，不能把各元素先取绝对值。

取一组互不相同的边 $e_i=(\ell_i,r_i)$，按约定左端在前、右端在后。它们可以共享端点。用边索引定义
$$
\mathcal L_{ij}=A_{\ell_i r_i}(A^{-1})_{r_i\ell_j}
\tag{22.1}
$$
（同一公式也给全部边上的一张矩阵）。矩阵 $\mathcal L$ 不要求自伴，也不要求单个非对角元是概率。

**定理 22.1（边集的行列式生成式）。** 若 $X_i=\mathbf 1_{\{e_i\in M\}}$，则对任意有限的候选边表，
$$
\mathbb E\prod_i(1+t_iX_i)
=\det\big(\mathrm{Id}+\operatorname{diag}(t_i)\mathcal L\big).
\tag{22.2}
$$
特别地，给定一组边索引 $S$，有 $\mathbb P(X_i=1\ \text{对所有}\ i\in S)=\det\mathcal L_{SS}$。

**证明。** 在 $A$ 中将第 $i$ 条候选边的带符号条目乘 $1+t_i$。由于行列式展开的匹配项同号，它的行列式和 $\det A$ 的比就等于（22.2）左边。这是关于 $t_i$ 的多项式恒等式，不需要假设更新后的矩阵可逆。写新矩阵为 $A+UV$，其中 $U$ 的第 $i$ 列是在左点 $\ell_i$ 处取一的标准列，$V$ 的第 $i$ 行是在右点 $r_i$ 处取 $t_iA_{\ell_i r_i}$ 的行。便有
$$
\frac{\det(A+UV)}{\det A}=\det(\mathrm{Id}+A^{-1}UV)
=\det(\mathrm{Id}+VA^{-1}U).
$$
最后一步可将 $\begin{pmatrix}\mathrm{Id}&A^{-1}U\\-V&\mathrm{Id}\end{pmatrix}$ 分别按两个单位对角块消元，读出同一个行列式。按定义 $VA^{-1}U=\operatorname{diag}(t_i)\mathcal L$，给出（22.2）。对行作多线性展开，选择 $S$ 中的行来自第二项，其余行取单位行，得到 $t_S=\prod_{i\in S}t_i$ 的系数恰为 $\det\mathcal L_{SS}$。

如果两条边共享左端，相应两列相同；如果它们共享右端，相应两行成比例。所以这些边的联合主子式为零，与匹配约束一致。共轭或转置归一化常有别的写法，比较时应先确定是给哪一端作行、哪一端作列。这一有限图相关公式可对读 [Kenyon 的二聚体讲义](https://arxiv.org/abs/0910.3129)。

## 22.2 已知出现：取主块的 Schur 补

令 $F$ 为一组已知出现的边，其事件概率严格为正。记 $U_0$ 为仍关心的一个边索引集合，与 $F$ 不交。如果用新矩阵
$$
\mathcal L^{+}_{U_0 U_0}=\mathcal L_{U_0 U_0}
 -\mathcal L_{U_0 F}\mathcal L_{FF}^{-1}\mathcal L_{F U_0},
\tag{22.3}
$$
其中的任意 $J\subseteq U_0$ 的主子式就等于 $\mathbb P(X_j=1\ \forall j\in J\mid X_i=1\ \forall i\in F)$。这是把由（22.2）给出的联合概率除以已知事件的概率：
$$
\frac{\det\mathcal L_{F\cup J,F\cup J}}{\det\mathcal L_{FF}}
=\det\big(\mathcal L_{JJ}-\mathcal L_{JF}\mathcal L_{FF}^{-1}\mathcal L_{FJ}\big).
$$
分母正，所以 $\mathcal L_{FF}$ 可逆。后一等式来自先把 $F$ 排在前面，再用它的块消去左下角。右边随 $J$ 的缩小只是对（22.3）取相应主子式，不必每次重新逆矩阵。

## 22.3 已知不出现：修正项换成加号

**命题 22.2（排除单边后的核）。** 若 $\mathcal L_{ee}<1$，则在已知 $X_e=0$ 时，其余边的联合出现概率是下列矩阵的相应主子式：
$$
\mathcal L^{-}_{U_0 U_0}=
\mathcal L_{U_0 U_0}
+\frac{\mathcal L_{U_0 e}\mathcal L_{e U_0}}{1-\mathcal L_{ee}},
\qquad e\notin U_0 .
\tag{22.4}
$$

**证明。** 对任意 $J\subseteq U_0$，条件概率的分子是
$$
\det\mathcal L_{JJ}-\det\mathcal L_{\{e\}\cup J,\{e\}\cup J}.
$$
把 $e$ 放在前面，由第一行的线性性，这个差等于
$$
\det\begin{pmatrix}
1-\mathcal L_{ee}&-\mathcal L_{eJ}\\
\mathcal L_{Je}&\mathcal L_{JJ}
\end{pmatrix}.
$$
对左上角做消元，再除以 $1-\mathcal L_{ee}$，得到（22.4）的 $J$ 主子式。这无需 $\mathcal L_{JJ}$ 可逆。若 $\mathcal L_{ee}=1$，排除事件概率为零，此公式没有条件概率可描述。

因此单边观察出现时，修正项是减去 $\mathcal L_{U_0e}\mathcal L_{eU_0}/\mathcal L_{ee}$；观察不出现时，则加上（22.4）中的项。符号不同并不意味着所有边缘概率沿同一方向变：矩阵里的交叉乘积可以正也可以负。这个区别在方形上就可看见，固定一条边会提高其对边的概率而让相邻边概率归零。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 方形按左侧 $(1,3)$、右侧 $(2,4)$ 排列时，若 $A=\begin{pmatrix}a&d\\-b&c\end{pmatrix}$ 且权 $a,b,c,d>0$，用（22.1）求边 $12,34$ 的二阶主块及其行列式。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 沿用上一题，以 $e=12,f=34$，分别用（22.3）和（22.4）求 $\mathbb P(X_f=1\mid X_e=1)$ 与 $\mathbb P(X_f=1\mid X_e=0)$。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 按（22.2）证明，如果两条不同的边共享一个端点，它们的协方差为两个单边概率乘积的负数。矩阵的交叉乘积等于什么？

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 若两条不同的边 $e,f$ 同时出现的概率正，先按已知 $e$ 出现更新、再按已知 $f$ 出现更新，证明所得任意其余边表的联合概率和直接按 $\{e,f\}$ 同时更新完全相同。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 用可逆对角矩阵 $D_{\mathrm L},D_{\mathrm R}$ 把 $A$ 换成 $D_{\mathrm L}AD_{\mathrm R}$。证明相应的边矩阵与原 $\mathcal L$ 对角相似，哪一侧的因子会留下来？

</div>
