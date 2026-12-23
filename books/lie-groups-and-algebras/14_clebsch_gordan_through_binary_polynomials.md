# 第十四章　两组二元多项式如何合成：Clebsch–Gordan 分解

将两个旋转表示放在一起转动，张量积一般不再不可约。最小的例子是两个二维表示：其中有一块随旋转改变，另一块恰好由一个不变行列式张成。本章让这个行列式出现任意次，直接写出张量积中每块的起点和完整的权链。这样不只知道每块有多大，也能在原张量积里找到它。

## 14.1　行列式为什么提供不被抬高的因子

记 $V_p=\operatorname{Sym}^p(\mathbb C^2)$，$p\ge0$，用二元齐次多项式表示对称张量：$u,v$ 当作标准表示的两个基向量，群在它们的线性包上按标准矩阵作用，再乘法延拓。不是在这一节对函数的自变量作逆变换。对非负整数 $p,q$，将 $V_p\otimes V_q$ 写为两组变量 $(u_1,v_1),(u_2,v_2)$ 中分别为 $p,q$ 次的多项式。两组同时受同一个 $\operatorname{SU}(2)$ 矩阵作用，故
$$
D=u_1v_2-v_1u_2
$$
在作用下仅乘矩阵的行列式，也就是不动。

$\mathfrak{su}(2)$ 的复化为 $\mathfrak{sl}_2(\mathbb C)$：在标准的矩阵三元组 $E,F,H$ 中，$iH,E-F,i(E+F)$ 是 $\mathfrak{su}(2)$ 的实基。对双齐次多项式，这三个复方向的微分为
$$
E=\sum_{a=1}^2 u_a\partial_{v_a},\qquad
F=\sum_{a=1}^2 v_a\partial_{u_a},\qquad
H=\sum_{a=1}^2(u_a\partial_{u_a}-v_a\partial_{v_a}).
$$
在生成变量上检查导子的交换子，即得 $[E,F]=H$、$[H,E]=2E$、$[H,F]=-2F$；尤其 $E$ 把 $H$ 权抬高二格，$F$ 把它降低二格。行列式 $D$ 简单代入可见 $ED=FD=HD=0$，所以一条权链乘 $D$，受三个导子的方式未变，却占用了每组各一次的次数。

## 14.2　写下每块的最高权向量

**定理 14.1（Clebsch–Gordan 分解）。** 对非负整数 $p,q$，
$$
V_p\otimes V_q\simeq\bigoplus_{j=0}^{\min(p,q)}V_{p+q-2j}.
\tag{14.1}
$$
在多项式实现中，第 $j$ 块的最高权向量可取 $h_j=D^j u_1^{p-j}u_2^{q-j}$；若 $m_j=p+q-2j$，其一组权基为 $F^r h_j$，$0\le r\le m_j$。

**证明。** 从导子公式得 $E h_j=0$、$H h_j=m_j h_j$。因 $F$ 杀掉 $D$，只需在余下单项式上反复求导。施加 $m_j$ 次时，最终只有把两组 $u$ 都完全替成 $v$ 的项保留：
$$
F^{m_j} h_j=m_j!\,D^jv_1^{p-j}v_2^{q-j}\ne0,\qquad F^{m_j+1}h_j=0.
$$
所以较早的各次都不可能先为零。由 $[H,F]=-2F$，这些向量的权各为 $m_j-2r$，互不相同。进一步用 $EF=FE+H$ 对 $r$ 归纳，得
$$
E F^r h_j=r(m_j-r+1)F^{r-1}h_j\qquad(1\le r\le m_j).
\tag{14.2}
$$
确实，从 $r$ 到 $r+1$ 时，系数增加 $m_j-2r$，从而化为 $(r+1)(m_j-r)$。故这些向量的张成空间 $W_j$ 对 $E,F,H$ 稳定，也对三条实方向稳定。指数化给小邻域内的群元素稳定；因为群连通，[第六章](06_lie_group_homomorphisms_and_kernels.md)说明这样的邻域生成整个群。

若 $W_j$ 有非零群不变子空间，对群作用求导后该子空间也受 $H$ 稳定。用 $H$ 的插值多项式从任意非零向量中投出一个非零权向量，再用 (14.2) 抬到最高权，最后用 $F$ 得回所有权向量。故 $W_j$ 不可约，按[第十一章](11_su2_class_integration_and_characters.md)的分类，它是维数 $m_j+1$ 的 $V_{m_j}$。现在给整个张量积配群不变内积，向某个 $W_j$ 的正交投影与群作用交换。它在其他 $W_i$ 上必须是零，否则给出不同维数不可约表示间的非零同态，违反 Schur 引理。因此这些块相互正交。设 $p\le q$（交换两因子即可），则
$$
\sum_{j=0}^p(p+q-2j+1)=(p+1)(q+1)
$$
恰等于整个空间维数，没有遗漏的块。有关同一张量积公式的自旋记法，可对照 [UC Davis 的 $\operatorname{SU}(2)$ 讲义](https://www.math.ucdavis.edu/~bxn/introduction_to_qss-lecture4-su2.pdf#page=6)。

## 14.3　交换因子把分量分到对称和反对称两边

当 $p=q$ 时，交换两组变量使 $D$ 变号，而 $u_1^{p-j}u_2^{p-j}$ 不变。交换还与 $F$ 对易，所以它在整块 $W_j$ 上为标量 $(-1)^j$。因此 $\operatorname{Sym}^2 V_p$ 由偶数 $j$ 的分量组成，$\bigwedge^2V_p$ 由奇数 $j$ 的分量组成。这里说的是交换两个完整的张量因子，不是把每个二元多项式中的 $u,v$ 对调。

用 $U_a$ 记 $V_{2a}$ 沿第七章双覆盖下降到 $\operatorname{SO}(3)$ 的表示，$a\ge0$。把 (14.1) 的两个指标取偶数，便有
$$
U_a\otimes U_b\simeq\bigoplus_{c=|a-b|}^{a+b}U_c .
\tag{14.3}
$$
例如 $U_1$ 是通常三维旋转表示的复化（转角 $\theta$ 处的特征标为 $1+2\cos\theta$）。$U_1\otimes U_1$ 在矩阵坐标里是 $X\mapsto gXg^{\mathsf T}$；按迹、反对称部分和对称无迹部分分成 $1,3,5$ 维，分别为 $U_0,U_1,U_2$。其中反对称部分就是交换为负的一块；对称部分保留了标量迹和五维无迹块。[下一章](15_spherical_harmonics_and_the_rotation_representation.md)会把五维部分写成球面上的二次函数。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 在 $V_1\otimes V_2$ 中写出两个最高权向量，分别求每条权链的最末一个非零向量，并核对总维数。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 在 $V_1\otimes V_1$ 中直接求 $F(u_1u_2)$、$F^2(u_1u_2)$。给出对称部分与反对称部分的基，并说明哪部分群作用平凡。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 将 $\operatorname{Sym}^2V_3$ 和 $\bigwedge^2V_3$ 分解为不可约表示，列出维数，并用四维空间的两种平方维数公式核对。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 求 $U_2\otimes U_1$ 中的所有旋转分量。判定其是否含有不变向量，并用维数核对分解。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 给定 $p,q,r\ge0$，判定 $V_p\otimes V_q\otimes V_r$ 的不变向量空间何时为一维、何时为零。非零时用三组二元变量分别配对得到的行列式写出一个生成元。

</div>
