# 第一章　把列联表的行轮廓画到同一个空间

一张表记录三个车间各类返修原因的件数。一个大车间可能在每个原因列里的件数都更多，但各原因所占的比例可以与小车间完全相同。要比较这种构成，先把每行变成比例，再用每个原因在总表中的占比决定距离的尺度。这样得到的距离能保留在一个欧氏空间中，坐标轴则来自整张表偏离独立结构的方向。

## 1.1　行列质量与标准化残差

设 $N$ 为 $I$ 行 $J$ 列的非负表。它可以由计数组成，也可以由非负权重组成。总量 $n=\sum_{ij}N_{ij}$ 须为正，否则本书的轮廓与惯量没有定义。置 $P=N/n$，行质量向量 $r=P\mathbf1_J$，列质量向量 $c=P^{\mathsf T}\mathbf1_I$，其中 $\mathbf1_d$ 为 $d$ 维全一向量。若有零质量行或列，先删去对应行列，保留其余单格里的实际零值。在以下公式中，以 $I,J$ 记删去后留下的行列数，所以 $r_i,c_j$ 都严格为正。$D_r,D_c$ 分别是以这些质量为对角的对角矩阵。

第 $i$ 行的**轮廓**是概率向量 $f_i=(P_{ij}/r_i)_{j=1}^J$。以行质量加权的轮廓均值是 $c$，因为 $\sum_i r_i f_{ij}=\sum_i P_{ij}=c_j$。独立性表是 $rc^{\mathsf T}$，它保留 $P$ 的两组边际，且其全部行轮廓等于 $c$。对两个行轮廓 $f,g$，定义 **$\chi^2$ 距离的平方**

$$
d_c^2(f,g)=\sum_{j=1}^J\frac{(f_j-g_j)^2}{c_j}.
$$

这正是把第 $j$ 个坐标除以 $\sqrt{c_j}$ 后的欧氏距离平方。两行在低质量列上有相同大小的比例差时，该列贡献更大的平方距离。

行轮廓围绕重心的加权平方距离，称作总惯量 $\mathcal I$。代入轮廓与重心的定义即得

$$
\mathcal I=\sum_i r_i d_c^2(f_i,c)
=\sum_{i,j}\frac{(P_{ij}-r_i c_j)^2}{r_i c_j}
=\|S\|_{\mathrm F}^2,\qquad
S=D_r^{-1/2}(P-rc^{\mathsf T})D_c^{-1/2}.
$$

这里 $\|S\|_{\mathrm F}^2$ 是矩阵元素平方的总和。$S$ 是按两边质量缩放的标准化残差矩阵。若从列轮廓 $P_{ij}/c_j$ 出发，用行质量定距离，再对列质量求加权和，也得到中间的同一个和式。对计数表，独立模型的拟合格数为 $nr_i c_j$，所以 Pearson $\chi^2$ 统计量恰等于 $n\mathcal I$。这个等式比较的是计算值。

## 1.2　怎样取轴而保持全部轮廓距离

设 $q=\operatorname{rank}(S)$。因为 $P\mathbf1_J=r$ 且 $P^{\mathsf T}\mathbf1_I=c$，有

$$
S\sqrt c=0,\qquad S^{\mathsf T}\sqrt r=0,\qquad
q\le\min(I-1,J-1),
$$

其中 $\sqrt r,\sqrt c$ 表示逐项开方。若 $q=0$，则 $S=0$，对应独立表，所有轮廓距离在各自一侧都为零，坐标可以取零维空间。

当 $q>0$，作只包含正奇异值的分解 $S=U\Sigma V^{\mathsf T}$。这里 $U\in\mathbb R^{I\times q}$、$V\in\mathbb R^{J\times q}$ 的列分别正交归一，$\Sigma=\operatorname{diag}(\sigma_1,\ldots,\sigma_q)$ 且 $\sigma_1\ge\cdots\ge\sigma_q>0$。这一分解可由有限维实对称谱定理得到。取 $S^{\mathsf T}S$ 正特征值 $\sigma_\ell^2$ 的一组正交单位特征向量为 $V$ 的列，令 $U=SV\Sigma^{-1}$。直接相乘给出 $U^{\mathsf T}U=I_q$，而 $S^{\mathsf T}S$ 的零空间与 $S$ 的零空间相同，所以恰有 $S=U\Sigma V^{\mathsf T}$。

定义行、列的**主坐标**矩阵

$$
F=D_r^{-1/2}U\Sigma,\qquad G=D_c^{-1/2}V\Sigma.
$$

**定理（轮廓距离与惯量的坐标形式）。** 对任意两行 $i,i'$，$d_c^2(f_i,f_{i'})=\|F_{i\cdot}-F_{i'\cdot}\|_2^2$。列轮廓用 $G$ 有对应结论。两组坐标的加权重心为零，且

$$
F^{\mathsf T}D_r F=G^{\mathsf T}D_c G=\Sigma^2,\qquad
\mathcal I=\sum_{\ell=1}^q\sigma_\ell^2.
$$

**证明。** $D_r^{-1/2}S$ 的第 $i$ 行正是 $(f_i-c^{\mathsf T})D_c^{-1/2}$。由分解 $D_r^{-1/2}S=FV^{\mathsf T}$，行向量的差被写成主坐标差乘 $V^{\mathsf T}$。这个映射保持欧氏范数，因为 $V^{\mathsf T}V=I_q$。列侧对 $S^{\mathsf T}$ 应用同一论证。由 $S^{\mathsf T}\sqrt r=0$ 与 $S\sqrt c=0$，加权重心分别为零。再用 $U,V$ 的列正交归一即得两个二次矩恒等式。对行的二次矩求迹，等于其加权平方范数和，也就是 $\mathcal I$。$\square$

例如 $N$ 的两行是 $(3,1),(1,3)$。行列质量都是 $(1/2,1/2)$，标准化残差是

$$
S=\frac14\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$

它只有一个正奇异值 $1/2$，行和列的主坐标均可取 $(1/2,-1/2)^{\mathsf T}$。两行距离为 $1$。总惯量 $1/4$ 乘总量 $8$ 给出 Pearson 统计量 $2$。同时，将这一轴的行列坐标一同取反会产生同样的距离。第二章会进一步说明怎样从一组点的相对位置读出原表中的关联。

## 习题

<div data-mb-exercise="corr-ch01-ex01">

**习题 1.1（比例相同、件数不同）**　设 $N$ 的两行为 $(4,2),(2,1)$。求行列质量、行轮廓及总惯量，说明标准化残差的秩与主坐标的维数。

</div>

<div data-mb-exercise="corr-ch01-ex02">

**习题 1.2（两个轮廓的总变动）**　对仅有两行、行质量为 $r_1,r_2$ 的表，证明 $\mathcal I=r_1r_2 d_c^2(f_1,f_2)$。对 $N$ 的两行 $(2,0,0),(0,2,2)$，计算两行距离的平方、总惯量与 Pearson 统计量。

</div>

<div data-mb-exercise="corr-ch01-ex03">

**习题 1.3（零边际与单个零格）**　设 $N$ 的三行为 $(0,0,0),(2,0,0),(0,3,0)$。指出应删去的行列，并在保留子表上求标准化残差的正奇异值与惯量。若把保留部分的两个零格也一并删除，说明原来的矩阵公式为什么无法沿用。

</div>

<div data-mb-exercise="corr-ch01-ex04">

**习题 1.4（接近零的质量）**　对 $0<\varepsilon<1$，取 $P_\varepsilon=\operatorname{diag}(\varepsilon,1-\varepsilon)$。求两行轮廓距离的平方、总惯量以及 $P_\varepsilon-r c^{\mathsf T}$ 的四项绝对值之和，比较三者在 $\varepsilon\downarrow0$ 时的变化。

</div>

<div data-mb-exercise="corr-ch01-ex05">

**习题 1.5（两个等长的轴）**　取 $3\times3$ 表 $N$，对角线全为 $2$，其余全为 $1$。求 $S$ 的正奇异值、总惯量与任意两行之间的 $\chi^2$ 距离平方。解释为何这一例的完整平面有意义，而单独指定其中某一个轴仍有选择自由。

</div>
