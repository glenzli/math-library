# 第三十三章　正矩阵的 Perron 定理与 Collatz–Wielandt 公式

本章讨论逐元素严格为正的实矩阵，其正性不同于实对称矩阵二次型的正定性。我们证明 Perron 特征值及正的左右特征向量的存在性、正特征方向的唯一性及严格谱间隔，建立 Collatz–Wielandt 变分公式，并据此分析归一化矩阵幂的收敛行为。

## 33.1 正左右 Perron 特征向量的存在性

设 $A=(a_{ij})\in\mathbb R^{n\times n}$。记 $A>0$ 表示全部 $a_{ij}>0$，$A\ge0$ 表示每个元素非负。不等式 $x>0$、$x\ge0$ 对向量也逐分量理解。即使 $A>0$，该矩阵也不一定对称或具有正定二次型。例如 $\begin{pmatrix}1&2\\2&1\end{pmatrix}$ 有负特征值。

对 $x>0$ 定义
$$
 m(x)=\min_i\frac{(Ax)_i}{x_i},\qquad
 M(x)=\max_i\frac{(Ax)_i}{x_i}.
 \tag{33.1}
$$
这两个函数在对 $x$ 乘正标量时不变。以下不预设任何特征值信息。

**定理 33.1（正右、左特征向量的存在）。** 若 $A>0$，则存在 $\rho>0$、$v>0$、$w>0$ 满足
$$
 Av=\rho v,\qquad w^\mathsf T A=\rho w^\mathsf T .
 \tag{33.2}
$$

**证明。** 先在开单纯形 $\sum_i x_i=1,\ x>0$ 内最小化 $M(x)$。设 $\alpha=\min_{i,j}a_{ij}>0$，则对任一归一化的非负向量有 $(Ax)_i\ge\alpha$。固定一个严格正的试向量 $x_0$，记 $B=M(x_0)>0$。若 $M(x)\le B$，则 $\alpha\le(Ax)_i\le Bx_i$，所以每个 $x_i\ge\alpha/B>0$。因此这个非空次水平集包含于闭单纯形中与其边界有正距离的区域，且由连续性知该次水平集为闭集，故为紧集。$M$ 在该集合上取得最小值 $\rho$，亦即在整个开单纯形上取最小值。记取得最小值的向量为 $v$，则 $\rho>0$、$Av\le\rho v$。

如果有一个不等式严格，差向量 $e=\rho v-Av$ 是非负非零向量。由于 $A>0$，乘以 $A$ 后每个分量 $(Ae)_i>0$，所以 $A^2v<\rho Av$ 在各分量上均严格成立。令 $y=Av$，它严格为正且 $M(y)<\rho$。将 $y$ 按坐标和归一化并不改变 $M$，与最小性矛盾。因此所有分量必须取等号，得到 $Av=\rho v$。

同理对转置 $A^\mathsf T$ 作上述构造，得 $A^\mathsf T w=\rho' w$、$w>0$。结合左右两式，有 $w^\mathsf T Av=\rho w^\mathsf T v=\rho' w^\mathsf T v$；而 $w^\mathsf T v>0$，故 $\rho'=\rho$，得结论。上述证明借助逐元素严格正性使最小值在单纯形内部达到，并排除分量不等式严格成立的情形，无需不动点定理。

## 33.2 对角相似变换与 Perron 谱性质

令 $D=\operatorname{diag}(v_1,\ldots,v_n)$，则
$$
 P=\rho^{-1}D^{-1}AD
 \tag{33.3}
$$
的元素严格为正，且 $P\mathbf1=\mathbf1$，即每一行和为一。这里 $\mathbf1$ 为全部坐标等于一的向量。矩阵 $P$ 相似于 $\rho^{-1}A$，故二者具有同一特征多项式，也具有相同的 Jordan 块形状。

**定理 33.2（Perron 谱结论）。** 在 $A>0$ 时，定理 33.1 的 $\rho$ 等于谱半径 $\max_{\lambda\in\sigma(A)}|\lambda|$，是一个代数单重特征值，而且其他所有特征值都满足 $|\lambda|<\rho$。

**证明。** 因 $P$ 逐元素非负且行和一，对于任一复向量 $z$，逐行应用三角不等式得到
$$
 \|Pz\|_\infty\le\|z\|_\infty .
$$
故 $P$ 的全部特征值绝对值至多一，同时一为其特征值。因此 $\rho$ 确实等于 $A$ 的谱半径。

若 $Pz=\lambda z$、$z\ne0$ 且 $|\lambda|=1$，选 $i$ 使 $|z_i|=\|z\|_\infty$，则
$$
 |z_i|=|\lambda z_i|
  =\left|\sum_j p_{ij}z_j\right|
  \le\sum_jp_{ij}|z_j|
  \le\|z\|_\infty .
$$
首尾相等，故两处不等式均取等。后一不等式涉及严格正权重的平均，且每个 $p_{ij}>0$，故所有 $|z_j|$ 相同且非零。三角不等式的等号条件要求全部非零 $z_j$ 有相同复相位，所以 $z$ 是常向量。此时 $Pz=z$，由特征方程得 $\lambda=1$。因此单位圆上仅特征值一，且其特征空间是一维的常向量空间。

若特征值一有非平凡 Jordan 块，就存在向量 $u,z$ 满足 $(P-I)u=z\ne0$、$(P-I)z=0$，于是 $P^k u=u+kz$。但每个 $k$ 都有 $\|P^k u\|_\infty\le\|u\|_\infty$，故不可能随 $k$ 线性无界增长。因此特征值一不仅几何单重，也代数单重。由相似关系 (33.3) 得 $A$ 的全部断言。

逐元素严格正性保证主特征空间为一维，并不要求矩阵可对角化。通常称 $\rho$ 为 Perron 特征值，$v,w$ 为正右、左 Perron 特征向量。结合 (33.2) 及代数单重性，任何正右 Perron 向量均是 $v$ 的正标量倍，左 Perron 特征向量同理。

## 33.3 Collatz–Wielandt 变分公式

**定理 33.3（Collatz–Wielandt 公式）。** 对任意 $A>0$，
$$
 \rho=\max_{x>0}m(x)=\min_{x>0}M(x).
 \tag{33.4}
$$
对于任一正试向量 $x$，有 $m(x)\le\rho\le M(x)$；任一边取等时，$x$ 本身就是正 Perron 向量。

**证明。** 由比值定义，$m(x)x\le Ax\le M(x)x$。用定理 33.1 中的正左特征向量转置左乘上述不等式，得
$$
 m(x)w^\mathsf T x\le w^\mathsf T Ax
  =\rho w^\mathsf T x\le M(x)w^\mathsf T x .
$$
由于 $w^\mathsf T x>0$，除以该正数即得双侧界。取 $x=v$，每个比例都等于 $\rho$，故两端的最优值均可达到且均等于谱半径。若一侧取等，则相应的非负差向量与严格正向量 $w$ 的内积为零，迫使差向量本身为零，所以 $Ax=\rho x$。反之，正 Perron 特征向量使两侧同时取等。

该公式无需计算特征多项式即提供谱半径的上下界：若给定正试向量的各分量比值均属于某一区间，则谱半径亦属于该区间。特别取 $x=\mathbf1$，即得最小行和至最大行和的界。对严格正矩阵，若行和并非全部相等，则两个端点均为严格界，因为一端取等会迫使各行和都相等。

## 33.4 归一化矩阵幂的秩一极限

现在将 $v,w$ 缩放到 $w^\mathsf T v=1$，定义秩一矩阵 $\Pi=vw^\mathsf T$。

**定理 33.4（Perron 项与归一化迭代）。** 对 $A>0$，
$$
 \lim_{k\to\infty}\rho^{-k}A^k=vw^\mathsf T.
 \tag{33.5}
$$
若 $\eta$ 是所有异于 $\rho$ 的特征值的最大绝对值除以 $\rho$（无其他特征值时取 $\eta=0$），则对于任何 $\eta<\theta<1$，矩阵幂的上述误差在任一固定矩阵范数下为 $O(\theta^k)$。

**证明。** 取不变子空间 $W=\ker w^\mathsf T$。若 $z\in W$，则 $w^\mathsf TAz=\rho w^\mathsf Tz=0$，故 $A$ 保持 $W$；因为 $w^\mathsf T v=1$，任意向量可唯一写为 $(w^\mathsf T z)v+(z-(w^\mathsf T z)v)$，第一项属于 Perron 特征直线，第二项属于 $W$。因此矩阵在这个直和分解下是一个一阶块 $\rho$ 和一个 $A|_W$ 块，后者的全部特征值绝对值严格小于 $\rho$。归一化后在直线块上作用为恒等映射，在 $W$ 上则是谱半径 $\eta<1$ 的矩阵。

由第十二章的 Jordan 块幂展开，任一大小为 $s$、特征值为 $\lambda$ 的块的幂，其各可能非零项可表示为二项式系数乘 $\lambda$ 的相应幂。若 $\lambda=0$，该幂零块的充分高次幂为零；若 $|\lambda|\le\eta<\theta$ 且 $\lambda\ne0$，对于有限个 $j\le s-1$，$k^j(|\lambda|/\theta)^k$ 一致有界。因此全部 $W$ 块的幂范数是 $O(\theta^k)$；回到原坐标只引入固定的范数等价常数。这证明 (33.5) 及所给误差界，因为在原坐标下投影到 Perron 直线、以 $W$ 为核的投影矩阵为 $\Pi$。

若从 $x>0$ 出发，$w^\mathsf T x>0$；由此可知 $A^kx$ 在除以坐标和后收敛到 $v/(\sum_i v_i)$。同时分量比值的上下界 $m(A^kx),M(A^kx)$ 都趋于 $\rho$。由齐次性可以先将 $A^kx$ 除以 $\rho^k$，其极限为正向量 $(w^\mathsf T x)v$；各比例连续且极限均等于 $\rho$。由此可用分量比值的上下界验证主特征值的数值逼近。下一章将讨论不可约非负矩阵可能出现的等模外围特征值。关于经典结果，亦可参看 [Boyle 的 Perron–Frobenius 讲义](https://www.math.umd.edu/~mboyle/papers/pfnotes.pdf)。

## 习题

<div data-mb-exercise="ch33-ex01">

对 $A=\begin{pmatrix}2&1\\3&4\end{pmatrix}$，利用 $x=\mathbf1$ 求谱半径的双侧界，再求出正 Perron 特征向量和精确谱半径。

</div>

<div data-mb-exercise="ch33-ex02">

仍取习题 33.1 的矩阵，求满足 $w^\mathsf T v=1$ 的左 Perron 向量（选择 $v=(1,3)^\mathsf T$），并写出 $\lim_{k\to\infty}5^{-k}A^k$。

</div>

<div data-mb-exercise="ch33-ex03">

设 $P>0$ 是行和一的矩阵，且每一列和也为一。证明 $\lim_{k\to\infty}P^k$ 的每个元素都等于 $1/n$。

</div>

<div data-mb-exercise="ch33-ex04">

给出一个逐元素严格正、不具有正定二次型的对称二阶矩阵，并核对其特征值满足定理 33.2。

</div>

<div data-mb-exercise="ch33-ex05">

设 $A>0$ 有一个严格正向量 $x$ 使 $Ax\le 2x$，且至少一个分量严格。证明 $\rho<2$；若改成 $Ax\ge2x$ 且至少一分量严格，有何结论？

</div>
