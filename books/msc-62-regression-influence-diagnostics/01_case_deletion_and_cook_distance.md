# 第一章　删掉一条记录，拟合会移动多少

四条虚构记录的横坐标是 $-1,0,1,3$。带截距的最小二乘直线拟合以后，最远的一条正好在线上，中央一条的残差却更大。拿掉任一条记录重画直线，可以看到拟合究竟怎样移动。要从全样本拟合直接算出这种变化，需要先知道每行设计在投影里占多大权重，以及删掉它后还有几个独立的设计方向。

## 1.1 从投影读出杠杆

取整数 $n\ge p\ge1$。设计矩阵 $X\in\mathbb R^{n\times p}$ 列满秩，第 $i$ 行写成 $x_i^{\mathsf T}$，其中 $x_i\in\mathbb R^p$。响应向量为 $y\in\mathbb R^n$。令 $A=X^{\mathsf T}X$。它正定，因为对每个非零 $v$，$v^{\mathsf T}Av=\|Xv\|^2>0$。这里 $\|\cdot\|$ 是所在欧氏空间的范数。最小化 $\|y-X\beta\|^2$ 得正规方程 $A\widehat\beta=X^{\mathsf T}y$，解唯一。

**定义 1.1（拟合投影、残差与杠杆）。** 令
$$
H=X A^{-1}X^{\mathsf T},\qquad
\widehat y=Hy,\qquad e=y-\widehat y .
$$
矩阵 $H$ 对称，且 $H^2=H$。对任意 $v$ 有 $H(Xv)=Xv$，而 $Hy$ 总在 $X$ 的列空间中，故 $H$ 是到列空间的正交投影。残差满足 $X^{\mathsf T}e=0$。记 $u_i\in\mathbb R^n$ 为第 $i$ 个标准坐标向量，令
$$
h_i=H_{ii}=u_i^{\mathsf T}Hu_i=x_i^{\mathsf T}A^{-1}x_i.
$$
$h_i$ 称为第 $i$ 行的杠杆。它也等于 $\|Hu_i\|^2$，所以 $0\le h_i\le1$。当只改变 $y_i$ 时，$\widehat y_i$ 对该改动的系数正是 $h_i$。

## 1.2 删掉一行时何时失去一个设计方向

记 $X_{(-i)}$ 和 $y_{(-i)}$ 为删掉第 $i$ 行后的设计与响应。删后正规矩阵为 $A_{(-i)}=A-x_ix_i^{\mathsf T}$。

**命题 1.2（秩退化与秩一逆）。** 在上述满秩设计中，$h_i=1$ 当且仅当 $u_i$ 在 $X$ 的列空间中，也当且仅当 $X_{(-i)}$ 的秩为 $p-1$。此时每份响应的全样本残差都有 $e_i=0$。若 $h_i<1$，则删后设计仍列满秩，且
$$
A_{(-i)}^{-1}
=A^{-1}+\frac{A^{-1}x_i x_i^{\mathsf T}A^{-1}}{1-h_i}.
\tag{1.1}
$$

**证明。** 将 $u_i$ 分解成 $Hu_i$ 与 $(I-H)u_i$，由正交性得 $1=h_i+\|(I-H)u_i\|^2$。因此 $h_i=1$ 当且仅当 $Hu_i=u_i$。若 $X_{(-i)}v=0$，则 $Xv$ 只能在第 $i$ 个坐标非零。由于 $X$ 列满秩，$v\mapsto Xv$ 单射。这说明删后核的维数至多为一，且核非零恰好在 $u_i$ 处于列空间时成立。在这一情形，$e$ 与该列空间正交，故 $e_i=u_i^{\mathsf T}e=0$。

若 $h_i<1$，$A_{(-i)}=X_{(-i)}^{\mathsf T}X_{(-i)}$ 由满秩而可逆。把式（1.1）的右侧左乘 $A_{(-i)}$。乘第一项得 $I-x_i x_i^{\mathsf T}A^{-1}$，并且 $A_{(-i)}A^{-1}x_i=(1-h_i)x_i$，所以乘第二项恰补上 $x_i x_i^{\mathsf T}A^{-1}$。两项合起来为恒等矩阵，得到所求逆。

当 $h_i=1$ 时，可以在删后拟合的任何最小解上加一个沿删后核的向量。所有保留行上的预测值保持原样，第 $i$ 行的预测则随这个加量改变。因为有一个方向满足 $Xv=u_i$，这个变化甚至可以取任意实值。这解释了为什么当 $e_i=0,h_i=1$ 时，留一残差的 $0/0$ 没有确定的值。

## 1.3 删点的参数、残差与拟合位移

对 $h_i<1$，记 $\widehat\beta_{(-i)}$ 为删后唯一的最小二乘估计。记 $d_i=y_i-x_i^{\mathsf T}\widehat\beta_{(-i)}$ 为留一残差，$\mathrm{RSS}=\|e\|^2$ 为全样本残差平方和，$\mathrm{RSS}_{(-i)}=\|y_{(-i)}-X_{(-i)}\widehat\beta_{(-i)}\|^2$ 为删后保留行的残差平方和。

**定理 1.3（删点恒等式）。** 若 $h_i<1$，则
$$
\begin{aligned}
\widehat\beta-\widehat\beta_{(-i)}
&=\frac{A^{-1}x_i e_i}{1-h_i},&
d_i&=\frac{e_i}{1-h_i},\\
\|X(\widehat\beta-\widehat\beta_{(-i)})\|^2
&=\frac{h_i e_i^2}{(1-h_i)^2},&
\mathrm{RSS}_{(-i)}&=\mathrm{RSS}-\frac{e_i^2}{1-h_i}.
\end{aligned}
\tag{1.2}
$$
第三式衡量两次拟合在原设计全部 $n$ 行上的平方位移。

**证明。** 删后正规方程的右端为 $X^{\mathsf T}y-x_i y_i$。将全样本的 $\widehat\beta$ 代入删后左端并相减，得
$$
A_{(-i)}(\widehat\beta_{(-i)}-\widehat\beta)
=-x_i\bigl(y_i-x_i^{\mathsf T}\widehat\beta\bigr)=-x_i e_i.
$$
由式（1.1），$A_{(-i)}^{-1}x_i=A^{-1}x_i/(1-h_i)$，故得参数位移。取第 $i$ 行的差，再加原残差 $e_i$，得 $d_i=e_i+h_i e_i/(1-h_i)=e_i/(1-h_i)$。令 $\Delta=\widehat\beta-\widehat\beta_{(-i)}$，则 $\|X\Delta\|^2=\Delta^{\mathsf T}A\Delta$。代入参数公式，得式（1.2）的第三项。

同时，$e$ 与 $X\Delta$ 正交。把删后拟合放回全样本的 $n$ 行，残差为 $e+X\Delta$，其平方和为 $\mathrm{RSS}+\|X\Delta\|^2$。从这个和中减去第 $i$ 行对应的 $d_i^2$，便是 $\mathrm{RSS}_{(-i)}$。将第三项和 $d_i$ 的表达式代入即得最后一项。

留一残差的标量恒等式也适用于按设计固定权重的局部最小二乘。本章使用同一个全局投影，并通过向量位移比较整张拟合表。[《非参数统计》定理 6.2](https://github.com/glenzli/math-library/blob/59972a2bc8eac2c8529e1654437aa800f1eb49d0/books/nonparametric-statistics/06_leave_one_out_bandwidth_selection.md#L41)

## 1.4 用原设计衡量 Cook 距离

**定义 1.4（Cook 距离）。** 当 $h_i<1$、$n>p$ 且 $\mathrm{RSS}>0$，记 $\widehat\sigma^2=\mathrm{RSS}/(n-p)$，定义
$$
D_i=\frac{\|X(\widehat\beta-\widehat\beta_{(-i)})\|^2}{p\widehat\sigma^2}
=\frac{e_i^2}{p\widehat\sigma^2}\frac{h_i}{(1-h_i)^2}.
\tag{1.3}
$$
分母用全样本的残差均方和参数个数来定尺度。若 $\mathrm{RSS}=0$ 且删后满秩，式（1.2）仍给出平方位移为零，但这个无量纲的比值不定义。

**例题 1.5（离设计中心远，残差仍可能为零）。** 取带截距的直线设计，四个横坐标为 $(-1,0,1,3)$，响应为 $(1,-2,1,0)^{\mathsf T}$。响应与全一向量及横坐标向量都正交，所以 $\widehat\beta=0$，$e=y$，$\mathrm{RSS}=6$，$\widehat\sigma^2=3$。这里
$$
A^{-1}=\frac1{35}\begin{pmatrix}11&-3\\-3&4\end{pmatrix}.
$$
第四行的杠杆为 $29/35$，但 $e_4=0$，因此删它得到的平方位移和 Cook 距离都为零。第二行的杠杆为 $11/35$，残差为 $-2$，其 Cook 距离为
$$
\frac{4}{2\cdot3}\frac{11/35}{(24/35)^2}=\frac{385}{864}.
$$
整张拟合表的变化同时取决于观测在设计中的位置和响应留下的残差。若要量一项残差在一个随机误差模型下有多罕见，还需要知道这种位置的残差方差，并说明尺度由哪些数据估计。

## 习题

<div data-mb-exercise="regdiag-01-intercept-deletion">

**练习 1.1。** 只拟合截距，取 $y=(0,0,2,6)^{\mathsf T}$。求全样本截距、残差平方和、每行杠杆。删除第四行时，求删后截距、留一残差、删后残差平方和和 Cook 距离。

</div>

<div data-mb-exercise="regdiag-01-rank-loss">

**练习 1.2。** 取设计三行 $(1,0),(1,0),(1,1)$，响应为 $(1,3,8)^{\mathsf T}$。求全样本估计和第三行杠杆。删除第三条记录后，描述所有最小二乘解以及它们对第三行的预测值。

</div>

<div data-mb-exercise="regdiag-01-zero-leverage">

**练习 1.3。** 取一列设计 $X=(1,1,0)^{\mathsf T}$，响应 $y=(1,3,4)^{\mathsf T}$。求第三行杠杆、留一残差和 Cook 距离，并比较删除前后的残差均方。

</div>

<div data-mb-exercise="regdiag-01-reparameterization">

**练习 1.4。** 令 $M\in\mathbb R^{p\times p}$ 可逆。把设计 $X$ 改写为 $XM$ 后，说明杠杆、留一残差和 Cook 距离为什么保持原值。用一个简单的重参数化说明原坐标中的系数欧氏位移 $\|\widehat\beta-\widehat\beta_{(-i)}\|$ 可以改变。

</div>

<div data-mb-exercise="regdiag-01-press">

**练习 1.5。** 若每行都可删除而维持满秩，证明留一预测残差平方和 $\mathrm{PRESS}=\sum_i d_i^2$ 至少为 $\mathrm{RSS}$，并指出等号条件。在只拟合截距且 $y=(0,1,2)^{\mathsf T}$ 的情况下计算这两个量。

</div>
