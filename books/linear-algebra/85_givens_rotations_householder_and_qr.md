# 第八十五章　Givens 旋转、Householder 反射与 QR 分解

一般初等行变换不保持欧氏内积。采用正交矩阵左乘原矩阵，可在保持内积的同时将其化为上梯形矩阵。本章建立基于 Givens 旋转与 Householder 反射的 QR 分解，分别讨论两坐标旋转与坐标子空间反射的构造，并明确各变换的复合次序。

## 85.1 Givens 旋转与坐标消元

给定实数 $a,b$，若 $(a,b)\ne(0,0)$，令
$$
r=\sqrt{a^2+b^2}>0,\qquad c=a/r,\qquad s=b/r.
$$
则 $c^2+s^2=1$。矩阵
$$
G(c,s)=\begin{pmatrix}c&s\\-s&c\end{pmatrix}
$$
满足 $G^\top G=I$ 及 $\det G=1$，而且
$$
G(c,s)\binom ab=\binom r0.
\tag{85.1}
$$
若 $a=b=0$，取 $c=1,s=0$，得到恒等旋转。

对于 $1\le i<j\le m$，将 $G(c,s)$ 的作用扩展至 $\mathbb R^m$ 的第 $i,j$ 坐标，其余坐标保持不变，得到 Givens 旋转 $G_{ij}(c,s)$。扩展矩阵仍为正交矩阵，且行列式为一。以 $G_{ij}$ 左乘矩阵时，仅第 $i,j$ 行发生变化，故可用该变换消去某列的一个指定行分量。

例如，当某列的第 $1,2$ 个元素是 $3,4$，选 $c=3/5,s=4/5$，则变换后这两个元素为 $5,0$。该变换同时作用于这两行的其他列，所以应按同一行变换计算其余各列的对应元素。

## 85.2 Givens 旋转的 QR 构造

**定理 85.1（Givens 旋转构造 QR 分解）。** 若实矩阵 $A\in\mathbb R^{m\times n}$、$m\ge n\ge1$，则存在 $m$ 阶正交矩阵 $Q$ 和上梯形矩阵 $R\in\mathbb R^{m\times n}$，使
$$
A=QR,\qquad R_{ij}=0\quad(i>j).
\tag{85.2}
$$
该分解可由有限次 Givens 旋转构造，而不要求 $A$ 列满秩。

**证明。** 从第一列开始，设当前列索引为 $j$，以第 $j$ 行为枢轴行，对每个 $i>j$ 从下向上处理。将第 $j,i$ 行在第 $j$ 列的两个元素代入 (85.1)，确定旋转，使变换后的第 $i$ 行第 $j$ 列成为零。已处理的各列 $\ell<j$ 在这两行的元素均为零，因此该旋转保持此前各列已得到的零元素。依次处理当前列主对角线下方的各元素，使其均为零。随后处理下一列，直至第 $n$ 列。允许选取恒等变换（例如两个元素都为零），上述旋转均有定义。

按实际执行次序记旋转为 $G_1,\ldots,G_L$，它们都左乘当前矩阵，故
$$
R=G_L\cdots G_1 A.
$$
所得矩阵为上梯形矩阵。令 $Q=G_1^\top\cdots G_L^\top$，因为每个因子正交，$Q$ 正交且 $QR=A$，得到所需分解。$\square$

由于 $R$ 的最后 $m-n$ 行为零，若取 $Q$ 的前 $n$ 列组成 $Q_1$，并取 $R$ 的前 $n$ 行组成 $R_1$，则得到薄 QR 分解
$$
A=Q_1R_1,\qquad Q_1^\top Q_1=I_n.
$$
由于 $Q_1^\top Q_1=I_n$，$Q_1$ 为单射，且 $R_1=Q_1^\top A$，故 $\operatorname{rank}R_1=\operatorname{rank}A$。若 $A$ 列满秩，$R_1$ 为可逆的上三角矩阵；若秩不足，$R_1$ 不可逆，但分解仍成立。

## 85.3 Householder 反射与子空间消元

对非零向量 $x\in\mathbb R^d$，取 $r=\|x\|_2$。因 $r>0$，两候选向量 $re_1$ 与 $-re_1$ 不同，至少有一个不等于 $x$，故可选择 $\alpha=r$ 或 $\alpha=-r$ 使得 $v=x-\alpha e_1\ne0$。若指定目标本身满足 $x=\alpha e_1$，可取恒等变换；以下讨论 $v\ne0$ 的情形。定义 Householder 反射矩阵
$$
H=I-\frac{2vv^\top}{v^\top v}.
\tag{85.3}
$$
这是第八十章非迷向反射在正定欧氏内积中的特例，满足 $H^\top=H,H^2=I$。而
$$
v^\top v
=\|x\|^2-2\alpha x_1+\alpha^2
=2(\|x\|^2-\alpha x_1)
=2v^\top x.
$$
因此
$$
Hx=x-\frac{2v(v^\top x)}{v^\top v}=x-v=\alpha e_1.
\tag{85.4}
$$
因此该反射使除第一坐标外的各分量均为零。若 $x=0$，直接令 $H=I$ 即可，无须使用式 (85.3)。

在 QR 消元中，第 $j$ 步取当前矩阵第 $j$ 列从第 $j$ 行至最后一行的子向量 $x$，在这些行的坐标块上施加相应反射；前 $j-1$ 行保持不变。此前各列在该坐标子空间上的分量均为零，故反射保持此前各列的零元素。若记这些扩展后的反射依次为 $H_1,\ldots,H_n$，有
$$
R=H_n\cdots H_1A,\qquad Q=H_1\cdots H_n.
$$
第二式利用 $H_j^\top=H_j=H_j^{-1}$，乘积次序由依次左乘的逆运算确定。

Givens 消元的每一步仅变换两行；Householder 消元则在相应坐标子空间上施加秩一修正。两者均通过正交变换得到 QR 分解。数值实现还需考虑浮点计算中的范数和舍入，代数上的精确等式不蕴含浮点计算无误差。

## 85.4 两种 QR 构造的比较

令
$$
A=\begin{pmatrix}3&1\\4&2\end{pmatrix}.
$$
选 $G=G(3/5,4/5)$ 左乘，得到
$$
GA=\begin{pmatrix}5&11/5\\0&2/5\end{pmatrix}.
$$
所以可取 $Q=G^\top$、$R=GA$。若对第一列施加 Householder 反射并选 $\alpha=-5$，则 $v=(8,4)^\top$，得到
$$
H=\begin{pmatrix}-3/5&-4/5\\-4/5&3/5\end{pmatrix},\qquad
HA=\begin{pmatrix}-5&-11/5\\0&2/5\end{pmatrix}.
$$
此时可取 $Q=H,R=HA$。两种分解均成立，但三角矩阵的第一对角元符号不同。对于列满秩矩阵的薄 QR 分解，可通过同时改变 $Q_1$ 某一列和 $R_1$ 对应的一行的符号，将三角矩阵的对角元都调整为正数，且保持乘积不变。

## 习题

<div data-mb-exercise="ch85-ex01">

**85.1** 用 Givens 旋转把平面向量 $(3,4)^\top$ 变成 $(5,0)^\top$。求具体旋转矩阵，并直接核对正交性和行列式。

</div>

<div data-mb-exercise="ch85-ex02">

**85.2** 对 $A=\begin{pmatrix}3&1\\4&2\end{pmatrix}$，用上一题的旋转给出 QR 分解，核对 $QR=A$，并解释左乘消元矩阵与 $Q$ 的方向区别。

</div>

<div data-mb-exercise="ch85-ex03">

**85.3** 对非零向量 $x=(3,4)^\top$ 选择 Householder 目标 $\alpha=-5$，求反射法向量与矩阵，验证 $Hx=(-5,0)^\top$ 及 $H^2=I$。

</div>

<div data-mb-exercise="ch85-ex04">

**85.4** 对三行两列矩阵 $A=\begin{pmatrix}3&0\\4&5\\0&12\end{pmatrix}$，依次选用作用在第 $1,2$ 行和第 $2,3$ 行的 Givens 旋转，将其化为上梯形，并给出 $Q$ 的正确乘积表达式。

</div>

<div data-mb-exercise="ch85-ex05">

**85.5** 令三行两列矩阵 $A$ 的列为 $(1,2,2)^\top$ 和 $(2,4,4)^\top$。用一次 Householder 反射同时处理这两列，构造薄 QR 分解并说明为何秩不足不妨碍分解存在。

</div>
