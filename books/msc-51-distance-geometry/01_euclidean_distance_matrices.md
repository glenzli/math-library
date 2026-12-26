# 第一章　有限距离表什么时候来自欧氏空间

在四个地点之间铺一圈长为一的步道，走到隔一个地点最短要走二。六段步行距离满足三角不等式。若想在地图上画四个点，使六条直线距离都等于步行距离，就会遇到一个额外条件。把两组对顶点各看成一个点对时，这个条件能用一个四维向量检验，而且失败以后，增加地图的维数也无济于事。

## 1.1 平移消去以后，距离可以读出内积

固定标签数 $n\ge1$。一个**平方距离表**是实对称矩阵 $\Delta=(\delta_{ij})\in\mathbb R^{n\times n}$，对角元全为零。开始检验时允许非对角元是任意实数。称它在 $\mathbb R^d$ 中有**欧氏实现**，若存在点 $p_1,\ldots,p_n\in\mathbb R^d$，使

$$
\delta_{ij}=\|p_i-p_j\|^2\qquad (1\le i,j\le n).
$$

允许 $d=0$，此时 $\mathbb R^0$ 只有一个点，所实现的表全为零。标签不同的两个点可以重合，所以实现条件允许 $\delta_{ij}=0$。原始记录若给的是距离 $d_{ij}\ge0$，输入判据的是 $\delta_{ij}=d_{ij}^2$。

令 $\mathbf1\in\mathbb R^n$ 为全一列向量，定义正交投影

$$
J=I-\frac1n\mathbf1\mathbf1^{\mathsf T}.
$$

由 $J^2=J=J^{\mathsf T}$、$J\mathbf1=0$ 和 $Jz=z$（$\mathbf1^{\mathsf T}z=0$）可知，$J$ 的像是坐标和为零的子空间。将实现中的点各减去质心 $\bar p=n^{-1}\sum_i p_i$，得到 $q_i$。它们的 Gram 矩阵 $B$ 定义为 $B_{ij}=q_i\cdot q_j$。平方距离展开为

$$
\delta_{ij}=B_{ii}+B_{jj}-2B_{ij}.
$$

记 $u=(B_{11},\ldots,B_{nn})^{\mathsf T}$，则 $\Delta=u\mathbf1^{\mathsf T}+\mathbf1u^{\mathsf T}-2B$。由于 $\sum_iq_i=0$，有 $B\mathbf1=0$，从而

$$
B=-\frac12J\Delta J.
$$

在纸上计算时无需求矩阵乘积。设 $m_i=n^{-1}\sum_j\delta_{ij}$，$\mu=n^{-1}\sum_i m_i$，直接展开可得

$$
B_{ij}=-\frac12(\delta_{ij}-m_i-m_j+\mu).
$$

左右各乘一次 $J$，是在点对表的两个指标上分别去掉平均值。两个只依赖单一标签的平方范数项因此同时消掉。

## 1.2 判据、最小维数与实现的唯一性

上式从点位推出了 Gram 矩阵。反过来，若从一张表算出的 $B$ 具有 Gram 矩阵应有的性质，就能从 $B$ 构造点。这里要同时检查表中每一个条目是否被原样取回。

**定理 1.1（有限欧氏实现判据）。** 对任意实对称零对角矩阵 $\Delta$ 和整数 $d\ge0$，令 $B=-J\Delta J/2$。下列条件等价。

1. $\Delta$ 在 $\mathbb R^d$ 中有欧氏实现。
2. $B$ 半正定且 $\operatorname{rank} B\le d$。半正定指对所有 $z\in\mathbb R^n$ 有 $z^{\mathsf T}Bz\ge0$。

在存在实现时，最小维数是 $\operatorname{rank}B$。任意两个实现的仿射张成空间之间存在唯一将每个标签送到对应标签的仿射等距。若环境同为 $\mathbb R^d$，这份等距可延伸为整个 $\mathbb R^d$ 上的刚体运动。

**证明。** 由实现得到的 $B$ 是质心化点向量的 Gram 矩阵，已经在 1.1 推出其公式。对任意 $z$，$z^{\mathsf T}Bz=\|\sum_i z_iq_i\|^2$，且 $B$ 的秩等于这些向量张成空间的维数。秩的等式来自线性映射 $Q\colon\mathbb R^n\to\mathbb R^d$，$Qz=\sum_i z_iq_i$，满足 $B=Q^{\mathsf T}Q$，而 $Qz=0$ 与 $Bz=0$ 等价。

现假设 $B$ 半正定。若 $z^{\mathsf T}Bz=0$，对每个 $w\in\mathbb R^n$，二次多项式

$$
(z+t w)^{\mathsf T}B(z+t w)=2t\, w^{\mathsf T}Bz+t^2 w^{\mathsf T}Bw
$$

对所有实数 $t$ 非负。若一次项系数非零，取充分小且符号相反的 $t$ 会使它为负。因此 $w^{\mathsf T}Bz=0$ 对所有 $w$ 成立，故 $Bz=0$。反向由代入即得。于是商向量空间 $E=\mathbb R^n/\ker B$ 可用 $\langle[z],[w]\rangle=z^{\mathsf T}Bw$ 定义内积。代表元的改变落在核中，内积良定义，而刚才的论证给出正定性。取标准基 $e_i$ 的类 $q_i=[e_i]$。由 $B\mathbf1=0$ 知这些点的质心是零。从 $J(e_i-e_j)=e_i-e_j$ 和 $\Delta_{ii}=\Delta_{jj}=0$ 得

$$
\|q_i-q_j\|^2=(e_i-e_j)^{\mathsf T}B(e_i-e_j)
=-\tfrac12(e_i-e_j)^{\mathsf T}\Delta(e_i-e_j)
=\delta_{ij}.
$$

$E$ 的维数是 $\operatorname{rank}B$，选正交基即可将其等距嵌入 $\mathbb R^d$。零秩时商是零空间，同样适用。

最后，设另一组质心化向量是 $q'_i$。两组的 Gram 矩阵相同。线性关系 $\sum_i z_iq_i=0$ 由 $z^{\mathsf T}Bz=0$ 判断，故两组满足完全相同的关系。于是 $\sum_i z_iq_i\mapsto\sum_i z_iq'_i$ 是一个良定义且保持内积的线性同构。加回质心给出所求仿射等距。标签的仿射张成性保证唯一性。环境相同时，将两组张成空间的正交基各补为环境的正交基，再用相同方式对应补出的基向量，得到延伸。

**推论 1.2（零和检验）。** 对定理 1.1 中的 $\Delta$，它在某个有限维欧氏空间中可以实现，当且仅当每个满足 $\sum_i z_i=0$ 的实向量 $z$ 都有 $z^{\mathsf T}\Delta z\le0$。

**证明。** 对零和向量 $z$，有 $2z^{\mathsf T}Bz=-z^{\mathsf T}\Delta z$。对任意向量 $w$，$2w^{\mathsf T}Bw=-(Jw)^{\mathsf T}\Delta(Jw)$，而 $Jw$ 的坐标和为零。两式说明这个条件等价于 $B$ 半正定。其秩有限，定理 1.1 给出实现。

## 1.3 正方形的两张距离表

将正方形四个顶点依次编号，边长取一。若走直线，两条对角线的平方长度为二，平方距离表的首行是 $(0,1,2,1)$，以后各行依循环移位排列。行均值都等于一，1.1 的公式给出

$$
B=\frac12
\begin{pmatrix}
1&0&-1&0\\
0&1&0&-1\\
-1&0&1&0\\
0&-1&0&1
\end{pmatrix}.
$$

其二次型为 $\big((z_1-z_3)^2+(z_2-z_4)^2\big)/2$，零空间由 $z_1=z_3,\ z_2=z_4$ 给出，因此最小实现维数为二。在坐标中可取质心化点 $(1/\sqrt2,0),(0,1/\sqrt2),(-1/\sqrt2,0),(0,-1/\sqrt2)$。

沿步道测量时，平方距离表的首行变成 $(0,1,4,1)$。任意三点的距离为 $1,1,2$，满足三角不等式。取 $z=(1,-1,1,-1)^{\mathsf T}$，其坐标和为零。四条边给 $z^{\mathsf T}\Delta z$ 的贡献为 $-8$，两条对角线的贡献为 $16$，总值为 $8$。零和检验失败，这张步行距离表在任何有限维欧氏空间中均无法实现。

当数据确实来自欧氏点时，秩给出了所需维数。若只测了新点到若干已知位置的距离，平方差仍能定位一部分坐标。[第二章](02_simplex_volumes_and_anchor_reconstruction.md)从固定一个参考点开始，算出余下自由度以及单形体积。

## 习题

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 对 $n\ge2$，令 $\delta_{ii}=0$ 且 $\delta_{ij}=1$（$i\ne j$）。求 $B$、最小实现维数，以及任一顶点到质心的距离。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 给定 $\delta_{12}=0,\ \delta_{13}=\delta_{23}=4$。求一组质心化的一维坐标和相应 Gram 矩阵。再证明在任意实现中，标签 1 与标签 2 必须重合。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 对称零对角表的三个非对角数据为 $\delta_{12}=1,\ \delta_{23}=1,\ \delta_{13}=9$。用一个零和向量判定能否实现，不把矩阵交给求特征值的程序。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 若 $\Delta$ 有欧氏实现且 $B=-J\Delta J/2$，证明 $\sum_{i<j}\delta_{ij}=n\operatorname{tr}B$。若将所有平方距离同时乘 $s\ge0$，说明实现坐标、最小实现维数和这条恒等式如何变化。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 三个标签满足 $\delta_{12}=\delta_{23}=1$ 与 $\delta_{13}=t$。对所有实数 $t$，用零和子空间上的二次型求可实现范围并逐一给出最小维数。给出范围内统一的一组实现坐标。

</div>

[解答](SOLUTIONS.md#第一章)
