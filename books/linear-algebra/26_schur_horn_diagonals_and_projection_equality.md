# 第二十六章　Schur–Horn 定理与投影迹

实对称矩阵在正交相似变换下保持特征值，但对角线可以改变。Schur–Horn 定理刻画给定特征值的实对称矩阵的可能对角线：必要性由双随机矩阵的优序性质得到，而充分性通过逐次构造标准正交基及压缩算子证明。本章还考察投影迹极值的等号条件及正交投影对角线与 Parseval 框架之间的关系。

## 26.1 Schur–Horn 定理的必要性

**定理 26.1（实对称 Schur–Horn 定理）。** 设 $\lambda,d\in\mathbb R^n$。有实对称矩阵以 $\lambda$ 为按重数计的特征值、以 $d$ 为对角线，当且仅当 $d\preceq_{\mathrm{maj}}\lambda$。对一个固定的实对称算子，换遍正交基所得的全部对角线也是这同一个集合。

**证明（必要性）。** 由实谱定理得 $A=Q\operatorname{diag}(\lambda)Q^{\mathsf T}$，其中 $Q$ 正交，所以
$$
 d_i=\sum_j Q_{ij}^{\,2}\lambda_j .
$$
$Q$ 每行、每列的平方和都为一，因此 $(Q_{ij}^2)$ 双随机。由上一章得 $d\preceq_{\mathrm{maj}}\lambda$。

上述必要性不意味着每个双随机矩阵均为某个实正交矩阵的逐元平方。例如三阶矩阵各项全为 $1/3$，却不可能是某个实正交矩阵逐项的平方；那样任意两行的内积必为三个 $\pm1/3$ 之和，不会为零。下面仅构造实现指定对角线的实对称矩阵，不要求实现给定双随机矩阵的全部条目。

## 26.2 Schur–Horn 定理的充分性

**证明（定理 26.1 的充分性）。** 先将 $\lambda,d$ 作非增重排。对维数归纳；一维结论由总和相等即得。在待换基的算子中由实谱定理先取一组标准正交特征向量 $e_1,\ldots,e_n$。若 $d_1=\lambda_1$，取 $v=e_1$，余下问题直接用归纳。否则，上一章归纳构造中的相邻特征值满足 $\lambda_k\ge d_1\ge\lambda_{k+1}$，且
$$
(d_2,\ldots,d_n)\preceq_{\mathrm{maj}}
(\lambda_1,\ldots,\lambda_{k-1},\,\lambda_k+\lambda_{k+1}-d_1,\,\lambda_{k+2},\ldots,\lambda_n).
$$
若两相邻特征值不等，令 $t=(d_1-\lambda_{k+1})/(\lambda_k-\lambda_{k+1})$ 并取
$$
 v=\sqrt t\,e_k+\sqrt{1-t}\,e_{k+1},\qquad
 w=-\sqrt{1-t}\,e_k+\sqrt t\,e_{k+1}.
$$
若两值相同，取 $v=e_k,w=e_{k+1}$，下列结论仍成立。两向量标准正交，且 $\langle v,Av\rangle=d_1$、$\langle w,Aw\rangle=\lambda_k+\lambda_{k+1}-d_1$。

考虑 $v^\perp$ 上的压缩算子 $B=P_{v^\perp}A|_{v^\perp}$。该算子仍自伴，因为在 $v^\perp$ 内计算相应内积时，正交投影不改变该内积。其余 $e_j$ 仍是其特征向量；而 $Aw$ 在 $v,w$ 的平面内，压缩消去 $v$ 分量后，$w$ 亦为特征向量，特征值为 $\langle w,Aw\rangle$。所以 $B$ 的谱即上述优序不等式右侧的特征值列表。由归纳假设可在 $v^\perp$ 选取一组标准正交基，使 $B$ 的对角线为 $d_2,\ldots,d_n$。对这些基向量，$B,A$ 的二次型相同，补入 $v$ 后即得所需对角线；必要时按原指定次序重排基向量。该构造只要求实现指定对角线，$v$ 与正交补之间允许有非零的非对角项。

由第 25 章的双随机分解，可能对角线的集合亦为 $\lambda$ 所有坐标排列的凸包。当存在重特征值时，某些坐标重排所得向量相同，但结论不变。充分性的经典结果参见 [Horn，Doubly Stochastic Matrices and the Diagonal of a Rotation Matrix](https://doi.org/10.2307/2372705)；本节采用压缩算子构造的直接证明。

## 26.3 投影迹极值及等号条件

上述优序条件可用于任一指定的 $k$ 个对角位置，而非只用于排序后的前 $k$ 项。相应基向量张成一个子空间，该子空间所对应的对角和等于压缩算子的迹。以下给出全部使迹达到最大值的子空间。

**命题 26.2（投影迹的极值及等号）。** 设 $\lambda_1\ge\cdots\ge\lambda_n$ 是实对称 $A$ 的特征值。对任意秩 $k$ 的正交投影 $P$（$1\le k\le n$），
$$
\operatorname{tr}(AP)\le\sum_{j=1}^k\lambda_j.
$$
令 $t=\lambda_k$，以 $E_{>t}$、$E_{=t}$ 表示相应的特征空间直和。等号当且仅当 $\operatorname{ran}P$ 包含 $E_{>t}$ 且包含于 $E_{>t}\oplus E_{=t}$。因此若 $k<n$ 且 $\lambda_k>\lambda_{k+1}$，极大子空间唯一。

**证明。** 在标准正交特征基 $e_j$ 中令 $a_j=\lVert P e_j\rVert^2$。这些系数属于 $[0,1]$ 且总和为 $k$，并且 $\operatorname{tr}(AP)=\sum_j\lambda_j a_j$。依照引理 25.1 按阈值 $t$ 分组，精确差值为
$$
\sum_{j=1}^k\lambda_j-\operatorname{tr}(AP)
=\sum_{\lambda_j>t}(\lambda_j-t)(1-a_j)
+\sum_{\lambda_j<t}(t-\lambda_j)a_j.
$$
所以等号成立当且仅当对应严格大于阈值的特征值的每个 $a_j=1$，对应严格小于阈值的特征值的每个 $a_j=0$。投影是正交的，这分别等价于 $e_j$ 在值域内和垂直于值域，即命题中的包含关系；反过来这些条件使各项均为零。若有严格间隔，$E_{>t}\oplus E_{=t}$ 本身就是 $k$ 维，故投影的值域唯一确定。若阈值为重特征值，则仅可在相应特征空间中选择所需的剩余维数，不可包含更低特征值对应的方向。

## 26.4 正交投影的对角线与 Parseval 框架

**推论 26.3（投影的可能对角线）。** 向量 $d\in\mathbb R^n$ 是某个秩 $k$ 的实正交投影的对角线，当且仅当
$$
0\le d_i\le1,\qquad \sum_i d_i=k
$$
（允许 $k=0,n$）。若 $1\le k\le n$，这也等价于存在 $v_1,\ldots,v_n\in\mathbb R^k$，满足 $\lVert v_i\rVert^2=d_i$ 且 $\sum_i v_i v_i^{\mathsf T}=I_k$，即一组指定每项长度的 Parseval 框架，允许零向量。

**证明。** 对投影有 $d_i=\lVert Pe_i\rVert^2\in[0,1]$，其迹为秩。反过来，所需特征值为 $k$ 个 $1$ 和 $n-k$ 个 $0$，其前 $m$ 项的和为 $\min(m,k)$；$d$ 的前 $m$ 大项和既不超过 $m$ 也不超过总和 $k$，故满足 Schur–Horn。所得实对称矩阵具有这一谱，满足幂等性，正是投影。再在其值域中选取标准正交基，将这些基向量作列组成 $n\times k$ 的矩阵 $U$，则 $P=UU^{\mathsf T}$、$U^{\mathsf T}U=I_k$。取 $U$ 各行转置为 $v_i$ 即得到框架；反过来将给定的 $v_i^{\mathsf T}$ 作行组成 $U$，由框架恒等式得 $U^{\mathsf T}U=I_k$，所以 $UU^{\mathsf T}$ 就是所需投影。

## 习题

<div data-mb-exercise="ch26-ex01">

若实对称二阶矩阵的特征值是 $5,1$，第一个对角项可取哪些值？当对角线为 $(3,3)$ 时，两个可能的非对角项值是什么？

</div>

<div data-mb-exercise="ch26-ex02">

用定理的压缩构造，给出一张特征值为 $(4,1,-1)$、对角线为 $(2,1,1)$ 的具体实对称矩阵。写出所用的第一基向量与余空间的旋转。

</div>

<div data-mb-exercise="ch26-ex03">

设候选谱为 $(4,1,1,0)$。候选对角线 $(3,3,0,0)$ 的每一项都在最小、最大特征值之间，而且总和也正确。证明它仍不可能，并指出第几个部分和揭示了问题。

</div>

<div data-mb-exercise="ch26-ex04">

对 $A=\operatorname{diag}(4,2,2,0)$，描述全部使 $\operatorname{tr}(AP)$ 最大的二秩正交投影，给一个不由坐标轴挑出的例子。再比较秩一时有没有同样的自由。

</div>

<div data-mb-exercise="ch26-ex05">

在 $\mathbb R^2$ 中构造三个等长的 Parseval 框架向量，三者的长度平方均为 $2/3$。直接验证框架恒等式，再写出对应三阶投影的一组条目公式。

</div>

[本章习题解答](SOLUTIONS.md#第二十六章)
