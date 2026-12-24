# 第二十一章　只算一次逆矩阵，怎样读出几条指定边的联动

上一章让每一份完全匹配在 Pfaffian 里同号，因而可以用矩阵计数。现在把完全匹配按权抽样，问题从有多少份变成：某条边多常被选中，两条边会互相排斥还是一起出现？若为每组指定边重新删除顶点再数一遍，数字虽然准，却没有利用已经算出的矩阵。这里先证明一个互补恒等式，把删除顶点得到的大块 Pfaffian 改写为原逆矩阵的一个小块。仅看边权乘上几项逆矩阵，就能解释为什么共享端点的边排斥，相隔的边却不一定排斥。

## 21.1 固定几条边后，哪一个 Pfaffian 留下来

设 $G$ 为上一章的有限平面图，存在完全匹配，各边权 $w_e>0$。取一组使匹配项同号的定向，得到交替矩阵 $K$。随机完全匹配 $M$ 的分布为
$$
\mathbb P(M)=\frac{\prod_{e\in M}w_e}{Z},\qquad
Z=\sum_{M}\prod_{e\in M}w_e=|\operatorname{pf}K|>0.
$$
由 $\det K=(\operatorname{pf}K)^2$，$K$ 可逆，记 $R=K^{-1}$。$R^\top=-R$ 由 $K^\top=-K$ 立刻得到。

取一组端点互不相交的边 $e_i=\{a_i,b_i\}$（$1\le i\le k$）。每条边任意选一个端点顺序，并记 $c_i=K_{a_i b_i}$，这是带符号的权。以 $(a_1,b_1,\ldots,a_k,b_k)$ 的顺序记端点表 $I$，其余顶点以固定顺序记为 $J$。若将矩阵重排成 $I,J$，下面证明中的 $K$ 就是重排后的矩阵。给每条指定边的权乘 $1+t_i$，新的 Pfaffian 除以旧 Pfaffian 等于
$$
\mathbb E\prod_{i=1}^k (1+t_i\,\mathbf 1_{\{e_i\in M\}}).
\tag{21.1}
$$
因为每一份匹配都乘上由它所含指定边决定的因子，而原有公共符号在比值中消去；重排矩阵也对分子分母同乘同一置换符号。

取 $t_1\cdots t_k$ 的系数，就只剩含有全部指定边的项。重排后指定边按顶点次序相邻，先写下这 $k$ 对再写其余配对，不另出一个排列符号；它们将边因子 $\prod_i c_i$ 从 Pfaffian 中提出，余下只是 $K_{JJ}$ 的 Pfaffian。因此
$$
\mathbb P(e_1,\ldots,e_k\in M)
=\left(\prod_i c_i\right)\frac{\operatorname{pf}(K_{JJ})}{\operatorname{pf}K}.
\tag{21.2}
$$
若指定边共享端点，概率为零，不套需要互异端点的这个式子。即使有互异端点，强制这些边后也不一定还有完全匹配；此时分子仍可以为零。

## 21.2 互补块和逆矩阵之间的符号

**引理 21.1（Pfaffian 互补恒等式）。** 在上述 $I,J$ 的重排顺序中，$|I|=2k$。只要 $K$ 可逆，就有
$$
\frac{\operatorname{pf}(K_{JJ})}{\operatorname{pf}K}
=(-1)^k\operatorname{pf}(R_{II}).
\tag{21.3}
$$
这里空矩阵的 Pfaffian 约定为一。

**证明。** 先记 $K=\begin{pmatrix}A&B\\-B^\top&D\end{pmatrix}$，并假设 $D$ 可逆。取 $L=\begin{pmatrix}\mathrm{Id}&-BD^{-1}\\0&\mathrm{Id}\end{pmatrix}$。直接乘法得
$$
LKL^\top=\operatorname{diag}(S,D),\qquad S=A+BD^{-1}B^\top .
$$
$\det L=1$；第十九章的合同公式给 $\operatorname{pf}K=\operatorname{pf}S\,\operatorname{pf}D$。从 $K^{-1}=L^\top\operatorname{diag}(S^{-1},D^{-1})L$ 可读出 $R_{II}=S^{-1}$。再用 $S^{-1}S(S^{-1})^\top=-S^{-1}$ 和 Pfaffian 合同公式，得到
$$
(-1)^k\operatorname{pf}(S^{-1})
=\det(S^{-1})\operatorname{pf}S
=\frac1{\operatorname{pf}S}.
$$
两条等式合并即得（21.3）。若 $D$ 非空且不可逆，选同大小的一个可逆交替矩阵 $D_0$，把 $D$ 替换成 $D+\epsilon D_0$。其行列式是首项系数非零的多项式，因此有趋于零的一列小参数使它可逆，同时原大矩阵在足够小参数处仍可逆。由逆矩阵与 Pfaffian 的连续性取极限，得到所求。$J$ 为空时直接对 $K$ 用上面求 $\operatorname{pf}(S^{-1})$ 的计算即可。

所以给定边的概率可以写成只含小块的式子
$$
\mathbb P(e_1,\ldots,e_k\in M)=\left(\prod_i K_{a_i b_i}\right)\operatorname{pf}(-R_{II}).
\tag{21.4}
$$
换一条边的端点顺序时，其权因子变号，Pfaffian 也随相应交换变号，结果不变。交换两条完整的边对则是交换两块各两个位置，排列为偶，也不改变结果。

## 21.3 是排斥，还是一起出现

写 $X_e=\mathbf 1_{\{e\in M\}}$。当 $e=\{a,b\}$ 时，（21.4）给
$$
\mathbb E X_e=K_{ab}R_{ba}.
\tag{21.5}
$$
对无共同端点的 $e=\{a,b\}$、$f=\{c,d\}$，按 $(a,b,c,d)$ 顺序展开四阶 Pfaffian，并减去两个单边概率的乘积，得到
$$
\operatorname{Cov}(X_e,X_f)
=K_{ab}K_{cd}(R_{ad}R_{bc}-R_{ac}R_{bd}).
\tag{21.6}
$$
若两边共享端点且不同，它们不可能同时出现，协方差就是 $-\mathbb E X_e\,\mathbb E X_f$。其他情形不能只凭“同样是匹配”来猜符号。

例如方形边按环序为 $12,23,34,41$，权为 $a,b,c,d$。两份完全匹配的权分别为 $ac$、$bd$，设 $\eta=ac/(ac+bd)$。对边 $12,34$ 总是一起出现，故协方差是 $\eta(1-\eta)>0$；而边 $12,23$ 因不能同选，协方差是 $-\eta(1-\eta)<0$。即使所有权都为一，正负两种情形也在同一张图上出现。

同一个统计量还可从配分函数复核。把 $w_e=e^{s_e}$，有限和逐项求导给 $\partial_{s_e}\log Z=\mathbb E X_e$，再求 $\partial_{s_f}$ 得 $\operatorname{Cov}(X_e,X_f)$。它解释了为什么升高某条指定边的权，对另一条边概率的影响不必总是降低。本章的逆矩阵法让这些导数无需为每组边另做一次计数。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 在（21.4）中单独颠倒一条指定边的端点顺序，和交换任意两条完整边对，对公式各部分有什么影响？

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 取四点路径 $1-2-3-4$，三条边权皆正。用（21.2）分别求端边 $12$ 和中边 $23$ 的出现概率。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 在方形例子取权 $(a,b,c,d)=(1,2,3,4)$，求 $12$、$34$、$23$ 的边缘概率，及 $12$ 与后两者的协方差。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 给每个顶点 $v$ 选 $d_v>0$，把边 $uv$ 的权乘以 $d_ud_v$。分别从匹配权及（21.5）的矩阵形式证明边缘概率不变。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 固定一顶点 $v$，用 $KR=\mathrm{Id}$ 验证所有关联边的边缘概率之和为一。然后求这些边的协方差沿该关联边集求和时得到什么（对任意固定的另一边，包括它本身是关联边的情形）。

</div>
