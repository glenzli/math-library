# 习题解答

## 第一章　怎样让行列式数出二聚体铺法

<div data-mb-solution="solution-dimer-unit-square-two-weights" data-mb-for="dimer-unit-square-two-weights">

**1.1　解。** 一个匹配由两条水平边组成，权重为 $a_1a_2$；另一个由两条垂直边组成，权重为 $b_1b_2$。按水平边对齐行列，取

$$
K=\begin{pmatrix}a_1&ib_1\\ib_2&a_2\end{pmatrix}.
$$

于是 $\det K=a_1a_2-(ib_1)(ib_2)=a_1a_2+b_1b_2$。由于边权非负，这也就是绝对值。

</div>

<div data-mb-solution="solution-unphased-square-cancels" data-mb-for="unphased-square-cancels">

**1.2　解。** 依习题 1.1 的行列顺序，普通邻接矩阵四项都是 $1$。主对角线乘积代表两条水平边，置换符号为正；反对角线乘积代表两条垂直边，置换符号为负。行列式为 $1-1=0$，而完美匹配数是 $2$。

</div>

<div data-mb-solution="solution-odd-interior-cycle-obstruction" data-mb-for="odd-interior-cycle-obstruction">

**1.3　解。** 外围内部有一个格点，围住的单位方格数是四个，所以 $\Pi(C)=(-1)^4=1$。回路有八条边，按交替方式更换会改变一个四循环，符号是 $(-1)^3=-1$。若该回路来自两个完美匹配的相异部分，回路格点都被回路边占据，唯一的内部格点无法在内部成对覆盖，因此不可能出现。

</div>

<div data-mb-solution="solution-six-edge-cycle-face-parity" data-mb-for="six-edge-cycle-face-parity">

**1.4　解。** 回路包含六条边，围住两个单位方格，所以 $\Pi(C)=(-1)^2=1$。三循环的符号也是 $(-1)^2=1$。两条垂直边在六边回路上彼此相隔三步，位于交替次序的不同组。因此两种覆盖各含一条垂直边和两条水平边。

</div>

<div data-mb-solution="solution-delete-zero-weight-dimer-edge" data-mb-for="delete-zero-weight-dimer-edge">

**1.5　解。** 全垂直覆盖的权重为零，全水平覆盖仍有权重一，所以 $Z=1$。例如取 $K=\left(\begin{smallmatrix}1&0\\i&1\end{smallmatrix}\right)$，其行列式为 $1$。另一条垂直边权为零时，两个非对角元素的位置互换，结果相同。

</div>

## 第二章　矩形方格的正弦乘积公式

<div data-mb-solution="solution-dimer-sine-two-by-two" data-mb-for="dimer-sine-two-by-two">

**2.1　解。** 每个方向的角是 $\pi/3,2\pi/3$，两个余弦平方都为 $1/4$。于是任何一对角都给括号量 $4a^2(1/4)+4b^2(1/4)=a^2+b^2$。四个相同的四次方根相乘，得到 $a^2+b^2$。

</div>

<div data-mb-solution="solution-dimer-sine-three-by-two" data-mb-for="dimer-sine-three-by-two">

**2.2　解。** 三列的余弦平方依次是 $1/2,0,1/2$，两行的余弦平方都是 $1/4$。所以四个括号量为 $2a^2+b^2$，另两个为 $b^2$。乘积为 $(2a^2+b^2)b=2a^2b+b^3$。递推给出 $T_0=1,T_1=b,T_2=b^2+a^2$，所以 $T_3=bT_2+a^2T_1=b^3+2a^2b$。

</div>

<div data-mb-solution="solution-odd-board-zero-mode" data-mb-for="odd-board-zero-mode">

**2.3　解。** $mn$ 为奇数时，所有顶点无法由边分成大小为二的组。矩阵 (2.1) 的特征向量仍可取两个开链正弦向量的张量积。取 $r=(m+1)/2$ 与 $s=(n+1)/2$，对应两个角都是 $\pi/2$，两个余弦均为零，从而得到零特征值。

</div>

<div data-mb-solution="solution-dimer-fibonacci-strip" data-mb-for="dimer-fibonacci-strip">

**2.4　解。** $T_0=1=F_1$、$T_1=1=F_2$。$T_m=T_{m-1}+T_{m-2}$ 是同一递推，归纳得 $T_m=F_{m+1}$。从 $T_2$ 到 $T_6$ 依次为 $2,3,5,8,13$，所以结果为 $13$。

</div>

<div data-mb-solution="solution-dimer-uniform-edge-rescaling" data-mb-for="dimer-uniform-edge-rescaling">

**2.5　解。** 每个匹配有 $mn/2$ 条边，所有权重乘 $c$ 时，每项匹配权重都乘 $c^{mn/2}$。另一方面，每个括号量乘 $c^2$，故每个四次方根乘 $c^{1/2}$，总共有 $mn$ 个这样的因子，得到同样的 $c^{mn/2}$。

</div>

## 第三章　一条边被占据的概率怎样计算

<div data-mb-solution="solution-dimer-square-inverse-marginals" data-mb-for="dimer-square-inverse-marginals">

**3.1　解。** 按第一章的顺序，

$$
K^{-1}=\frac{1}{a^2+b^2}
\begin{pmatrix}a&-ib\\-ib&a\end{pmatrix}.
$$

水平边对应 $K$ 的对角元素，所以其概率为 $a^2/(a^2+b^2)$。垂直边对应非对角元素，$ib$ 乘逆矩阵中的 $-ib/(a^2+b^2)$ 得到 $b^2/(a^2+b^2)$。

</div>

<div data-mb-solution="solution-dimer-square-horizontal-covariance" data-mb-for="dimer-square-horizontal-covariance">

**3.2　解。** 两条水平边覆盖完整的行与列，在 (3.2) 中逆矩阵小行列式恰为 $\det K^{-1}=1/(a^2+b^2)$。边矩阵元乘积为 $a^2$，故联合概率是 $a^2/(a^2+b^2)$。减去单边概率乘积，得到

$$
\operatorname{Cov}(I_e,I_f)
=\frac{a^2}{a^2+b^2}-\left(\frac{a^2}{a^2+b^2}\right)^2
=\frac{a^2b^2}{(a^2+b^2)^2}.
$$

</div>

<div data-mb-solution="solution-dimer-white-incident-marginals" data-mb-for="dimer-white-incident-marginals">

**3.3　解。** 对黑点 $b$ 求和，非边的 $K_{bw}=0$ 也可以纳入。式 (3.1) 给

$$
\sum_b K_{bw}(K^{-1})_{wb}=(K^{-1}K)_{ww}=1.
$$

组合上，每个覆盖恰好使用一条与 $w$ 相邻的边，因此相应的多个事件彼此互斥且总会发生一个，概率和为一。

</div>

<div data-mb-solution="solution-dimer-strip-expected-orientations" data-mb-for="dimer-strip-expected-orientations">

**3.4　解。** 设匹配中的横边数为 $H$。把 $a$ 乘 $1+t$ 时，每个匹配的权重乘 $(1+t)^H$。所以 $Z(t)/Z(0)$ 在零点的导数为 $\mathbb E[H]$。代入

$$
Z(t)=b^3+2(1+t)^2a^2b
$$

得到 $\mathbb E[H]=4a^2b/(b^3+2a^2b)=4a^2/(b^2+2a^2)$。若 $a=b=1$，水平期望是 $4/3$。每个覆盖有三条边，故垂直期望为 $3-4/3=5/3$。

</div>

<div data-mb-solution="solution-dimer-strip-three-verticals" data-mb-for="dimer-strip-three-verticals">

**3.5　解。** 全竖覆盖权重变成 $b^3(1+t_1)(1+t_2)(1+t_3)$。另两个覆盖各含两条横边和一条竖边，其竖边分别在第一列或第三列，权重依次为 $a^2b(1+t_1)$ 与 $a^2b(1+t_3)$。所以变权配分函数中 $t_1t_2t_3$ 的系数是 $b^3$。除以 $Z(0)=b^3+2a^2b$，得到三条竖边同时出现的概率。

</div>
