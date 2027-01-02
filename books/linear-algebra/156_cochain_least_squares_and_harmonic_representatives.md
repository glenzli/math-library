# 第一百五十六章　余链复形的最小二乘问题与调和代表

有限维 Hodge 分解给出恰当、调和与余恰当三个正交分量。由该分解可研究最近闭余链、最近恰当余链及其最小范数原像，并可确定每个上同调类的最小范数代表。本章用正交投影与 Laplacian 的 Moore–Penrose 伪逆统一表示这些解，并在具体三空间复形中计算各正交分量。

## 156.1 最近恰当余链与最小范数原像

沿用第155章的有限余链复形。固定次数 $i$，简记
$$
D=D_{i-1}:C^{i-1}\to C^i,\qquad
E=D_i:C^i\to C^{i+1},\qquad ED=0.
$$
由 Hodge 分解，
$$
C^i=\operatorname{im}D\ \mathbin{\perp\!\oplus}\ \mathcal H^i\
\mathbin{\perp\!\oplus}\ \operatorname{im}E^*.
$$
给定 $x\in C^i$，记其相应分量为 $x_B,x_H,x_C$。

考虑最小二乘问题
$$
\min_{\xi\in C^{i-1}}\|x-D\xi\|^2.
\tag{156.1}
$$

**命题 156.1（恰当余链的最小二乘投影）。** (156.1) 的最优像唯一，等于 $x_B$，最小残差为 $x_H+x_C$，而最小平方误差为 $\|x_H\|^2+\|x_C\|^2$。在全部使误差达到最小的系数 $\xi$ 中，唯一最小范数系数是 $D^\dagger x$，其中 $D^\dagger$ 是 Moore–Penrose 伪逆。

**证明。** 任意 $D\xi$ 属于第一正交分量，因此
$$
\|x-D\xi\|^2=\|x_B-D\xi\|^2+\|x_H\|^2+\|x_C\|^2.
$$
第一项的最小值为零，因为 $x_B\in\operatorname{im}D$。所以所有最优系数都满足 $D\xi=x_B$，最优像与残差均唯一。任意两解之差属于 $\ker D$；与核正交的解为唯一最小范数解。由第9章的伪逆最小二乘性质，它恰为 $D^\dagger x$（并有 $DD^\dagger x=x_B$）。$\square$

同理，以 $E^*:C^{i+1}\to C^i$ 为线性映射，最小化 $\|x-E^*\eta\|^2$ 时，最优像为 $x_C$，最小范数系数为 $(E^*)^\dagger x$。虽然由矩阵分解可以分别求出这两个投影，Laplacian 的伪逆则提供两个投影的统一公式。

## 156.2 Laplacian 伪逆与 Hodge 投影

记 $\Delta=DD^*+E^*E$，令 $G=\Delta^\dagger$。由自伴算子的谱定理及伪逆定义，$G$ 在 $\Delta$ 的每个正特征值方向上乘以相应特征值的倒数，而在零特征空间 $\mathcal H^i$ 上作用为零。

**定理 156.2（由 Laplacian 伪逆构造 Hodge 投影）。** 对每个 $x\in C^i$，三个 Hodge 分量可写为
$$
x_B=DD^*Gx,\qquad
x_C=E^*EGx,\qquad
x_H=(I-\Delta G)x.
\tag{156.2}
$$
这三个线性映射恰是相应分量空间的正交投影。

**证明。** 因 $\Delta$ 为自伴半正定，$\Delta G$ 在其所有正特征值对应的特征方向上为恒等，在零特征空间上为零，故为到 $(\mathcal H^i)^\perp$ 的正交投影。于是 $I-\Delta G$ 是到 $\mathcal H^i$ 的正交投影，记其作用于 $x$ 得到 $h$。同时
$$
x-h=\Delta Gx=DD^*Gx+E^*EGx.
$$
第一项属于 $\operatorname{im}D$，第二项属于 $\operatorname{im}E^*$，二者互相正交。由第155章正交分解的唯一性，这两项即为 $x_B$ 和 $x_C$，而 $h=x_H$。三个分量均为相应的唯一正交分量，故对应线性映射正是所述投影。$\square$

当 $\mathcal H^i=0$ 时，$\Delta$ 可逆，$G$ 就是通常的 $\Delta^{-1}$；当存在非零调和方向时，应使用伪逆；此时不能假定 $\Delta$ 可逆。

由相同的投影分解还可得 $\Delta y=x$ 的最小范数解判据。因为 $\operatorname{im}\Delta=(\ker\Delta)^\perp=(\mathcal H^i)^\perp$，故方程有解当且仅当 $x_H=0$；在此条件下最小范数解恰为 $Gx$。若 $x_H\ne0$，则方程不可解，但 $Gx$ 仍是唯一最小范数最小二乘解。事实上，对任意 $y$，有 $\|x-\Delta y\|^2=\|x-x_H-\Delta y\|^2+\|x_H\|^2$，因为第一项对应的向量属于 $\operatorname{im}\Delta$，与 $x_H$ 正交。第一项的最小值为零，由 $\Delta Gx=x-x_H$ 实现，全部最小二乘解恰为 $Gx+\mathcal H^i$；由于 $Gx\perp\mathcal H^i$，其中仅 $Gx$ 的范数最小，残差 $x-\Delta Gx$ 等于 $x_H$。

## 156.3 最近闭余链与最小范数代表

闭余链空间 $Z^i=\ker E$。由 Hodge 分解，它等于 $\operatorname{im}D\mathbin{\perp\!\oplus}\mathcal H^i$。因此对任意 $x\in C^i$，其最近闭向量为 $x_B+x_H$，而距离为 $\|x_C\|$。结合 (156.2)，可具体写成
$$
P_{Z^i}x= (I-E^*EG)x.
$$

若给定的 $x$ 已是闭向量，则 $x_C=0$。与 $x$ 表示同一上同调类的所有闭向量恰为 $x+\operatorname{im}D$。由于 $x=x_B+x_H$ 且 $x_B\in\operatorname{im}D$，任意这样的向量具有形式 $x_H+z$，$z\in\operatorname{im}D$，且两项正交。因此
$$
\|x_H+z\|^2=\|x_H\|^2+\|z\|^2.
$$
该上同调类中唯一范数最小的代表是 $x_H$，恰是其调和代表。因此调和代表也是由内积确定的最小范数代表。

## 156.4 三边环及其填充复形

取 $C^0=C^1=\mathbb R^3$，其中 $C^0$ 的坐标为三个顶点值，$C^1$ 为沿定向三边环的边值。定义
$$
D_0=\begin{pmatrix}
-1&1&0\\
0&-1&1\\
1&0&-1
\end{pmatrix}.
$$
该映射给出各定向边端点值之差。三条边的有向差之和为零，且 $\operatorname{rank}D_0=2$，故
$$
\operatorname{im}D_0=\{(u_1,u_2,u_3)^{\mathsf T}:u_1+u_2+u_3=0\}.
$$

若没有二维填充，则令 $C^2=0,D_1=0$。中间次数的调和空间恰是 $\operatorname{im}D_0$ 的正交补，即 $\mathbb R(1,1,1)^{\mathsf T}$。任一边向量可正交分解为和为零的梯度型边向量和三边取值相同的调和向量。此处 $D_1=0$，所以每个边向量都是闭的，但不是所有边向量都是恰当的。

若加入一个二维单形对应的余链坐标 $C^2=\mathbb R$，定义
$$
D_1=\begin{pmatrix}1&1&1\end{pmatrix}.
$$
有 $D_1D_0=0$，复形条件成立。由于 $\ker D_1$ 也恰为三项和为零的空间，此时 $\ker D_1=\operatorname{im}D_0$，中间次数上同调为零。直接计算
$$
D_0D_0^{\mathsf T}=
\begin{pmatrix}2&-1&-1\\-1&2&-1\\-1&-1&2\end{pmatrix},
\quad
D_1^{\mathsf T}D_1=
\begin{pmatrix}1&1&1\\1&1&1\\1&1&1\end{pmatrix},
$$
求和得 $\Delta_1=3I_3$。所以 $G=\frac13I_3$，由 (156.2) 可计算任何中间空间向量的恰当和余恰当分量，调和分量恒为零。因此增设下一余边界映射使原来非正合的调和方向成为余恰当方向；闭余链空间随之改变。

![定向三边环与填充二维单形的对比。两者具有同一顶点到边的余边界矩阵；填充后边到面的余边界为三边值之和，原调和方向 (1,1,1) 成为余恰当方向，第一上同调维数从1降为0。](assets/triangle-cochain-filling.svg)

图 156.1　三边环的定向边与填充二维单形。两图的边定向和顶点差分相同；显式给出边到面的余边界以及两种 Hodge Laplacian，从而说明闭条件为何变化。图中 J₃ 表示全一矩阵。

## 习题

<div data-mb-exercise="ch156-ex01">

**156.1** 沿用第155.4节的三空间复形，给定中间空间向量 $x=(3,1,2)^{\mathsf T}$，求 $\Delta_1^\dagger$ 及三个正交分量，并核对它们的和为原向量。

</div>

<div data-mb-exercise="ch156-ex02">

**156.2** 对第156.4节未填充的三边环，取边向量 $x=(4,1,1)^{\mathsf T}$，求其调和代表与最近恰当向量，并给出最近恰当向量的残差范数平方。

</div>

<div data-mb-exercise="ch156-ex03">

**156.3** 在第156.4节的填充复形中仍取 $x=(4,1,1)^{\mathsf T}$，利用 $G$ 求三个 Hodge 分量及最近闭向量，解释它与未填充情形的区别。

</div>

<div data-mb-exercise="ch156-ex04">

**156.4** 在第155.4节的复形中，考虑 $\Delta_1y=(2,4,1)^{\mathsf T}$。判断是否有精确解；若没有，求最小范数最小残差解及残差向量。

</div>

<div data-mb-exercise="ch156-ex05">

**156.5** 假定某个有限余链复形在次数 $i$ 上正合，给定任意闭向量 $x\in C^i$。证明它是前一步某个向量的像，并证明它在自己的上同调等价类中对应的调和代表为零。

</div>
