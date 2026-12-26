# 第一章　Bloch 球与三轴概率的逆映射

一个单量子位在固定基下的密度矩阵有三个实参数。沿一个方向作二结果测量，只能给出一个独立概率。若三个测量方向彼此独立，可以从概率反解三个参数。若缺了一个方向，则两份不同的态可能在其余测量中给出完全相同的概率。

本章把正性和概率反演写进同一个实坐标系。这样既能检验给定概率是否来自某个态，也能在缺少一组概率时，明确写出所有仍与已知数据相容的态。

## 1.1 矩阵正性与 Bloch 球

设 $\rho$ 是 $\mathbb C^2$ 上的密度矩阵，即 $\rho$ Hermitian、$\operatorname{Tr}\rho=1$、且 $\rho\succeq0$。取 Pauli 矩阵
$$
\sigma_x=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
\sigma_y=\begin{pmatrix}0&-\mathrm i\\\mathrm i&0\end{pmatrix},\quad
\sigma_z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$
在实 Hermitian 矩阵空间里，$I,\sigma_x,\sigma_y,\sigma_z$ 构成一组迹内积下的正交基，且 $\operatorname{Tr}(\sigma_j\sigma_k)=2\delta_{jk}$。因此任意迹为一的 Hermitian 矩阵都唯一写成
$$
\rho(r)=\tfrac12(I+r\cdot\sigma),\qquad
r=(r_x,r_y,r_z)\in\mathbb R^3,\qquad
r_j=\operatorname{Tr}(\rho\sigma_j).
$$
其中 $r\cdot\sigma=r_x\sigma_x+r_y\sigma_y+r_z\sigma_z$。

**命题 1.1（Bloch 球）。** $\rho(r)$ 的特征值是 $(1+|r|)/2$、$(1-|r|)/2$，故它是物理态当且仅当 $|r|\le1$。在物理态中，纯态恰好对应 $|r|=1$。

**证明。** Pauli 矩阵满足 $\sigma_j^2=I$，当 $j\ne k$ 时 $\sigma_j\sigma_k+\sigma_k\sigma_j=0$。因此 $(r\cdot\sigma)^2=|r|^2 I$。该矩阵 Hermitian 且迹为零，故特征值为 $|r|$ 与 $-|r|$，包括 $r=0$ 的情况。进行仿射变换即得 $\rho(r)$ 的特征值与正性条件。当 $|r|=1$，$\rho(r)$ 的特征值为一与零，是秩一投影。球内 $|r|<1$ 时两个特征值都正。$\square$

## 1.2 从观测概率解线性方程

沿单位轴 $a\in\mathbb R^3$ 作投影测量，其效应为
$$
P_{a,\pm}=\tfrac12(I\pm a\cdot\sigma).
$$
因为 $(a\cdot\sigma)^2=I$，这两个算符是相互正交的投影且和为 $I$。按 Born 规则及迹内积，
$$
p_{a,\pm}=\operatorname{Tr}(\rho(r)P_{a,\pm})
=\tfrac12(1\pm a\cdot r).
$$
对三条正交坐标轴 $e_x,e_y,e_z$，由各轴的正结果概率直接恢复 $r_j=2p_{e_j,+}-1$。这里讨论的态层析就是从这些结果概率，或从后来以频数估计的概率，恢复 $\rho$。

**命题 1.2（方向张成与可辨识性）。** 对给定的单位轴 $a_1,\dots,a_k$，精确概率可以唯一确定任意单量子位态，当且仅当这些轴张成 $\mathbb R^3$。

**证明。** 各轴的概率给线性数据 $a_j\cdot r$。若轴张成全空间，则两个产生相同数据的向量之差垂直于全空间，所以为零。反过来，若轴的张成空间是适当子空间，可取单位向量 $b$ 垂直于所有轴。对任意 $0<\lambda\le1$，两态 $r=\lambda b$ 与 $r=-\lambda b$ 都在 Bloch 球内，且所有这些测量的正结果概率均为 $1/2$，所以两态不可辨识。$\square$

这里可辨识性针对全部态。若只欠 $z$ 轴测量且已知 $r_x,r_y$，只要 $r_x^2+r_y^2\le1$，相容的自由坐标就是
$$
-\sqrt{1-r_x^2-r_y^2}\ \le r_z\le\ \sqrt{1-r_x^2-r_y^2}.
$$
当已知两个坐标的平方和恰好为一时，这个区间只含零，个别数据仍可确定唯一态。

## 1.3 一个完整反演与一个缺轴反例

给定三轴正结果概率 $(3/4,1/4,1/2)$。反演得 $r=(1/2,-1/2,0)$，且 $|r|=1/\sqrt2$，所以
$$
\rho=\begin{pmatrix}
1/2&(1+\mathrm i)/4\\
(1-\mathrm i)/4&1/2
\end{pmatrix}.
$$
其特征值为 $(1\pm1/\sqrt2)/2$。重新取迹 $\operatorname{Tr}(\rho\sigma_y)=-1/2$，给回 $y$ 轴正结果概率 $1/4$，也核对了相位项的符号。

若只知道 $x$ 轴正结果概率 $3/4$ 和 $y$ 轴正结果概率 $1/2$，则两向量 $(1/2,0,1/2)$ 与 $(1/2,0,-1/2)$ 都相容。二者的 $z$ 轴正结果概率分别为 $3/4$、$1/4$。增加这个独立方向才能区分它们。

## 练习

<div data-mb-exercise="qubit-bloch-complex-density">

**练习 1.1.** 对 $\rho=\left(\begin{smallmatrix}3/4&(1-\mathrm i)/4\\(1+\mathrm i)/4&1/4\end{smallmatrix}\right)$，求 Bloch 向量、特征值及三个坐标轴的正结果概率。

</div>

<div data-mb-exercise="qubit-bloch-oblique-axis">

**练习 1.2.** 对 $r=(1/2,1/2,0)$，求沿 $a=(1,1,1)/\sqrt3$ 的两个结果概率，并求该轴观测量的期望。

</div>

<div data-mb-exercise="qubit-bloch-missing-axis-fiber">

**练习 1.3.** 已知 $x$、$y$ 两轴的正结果概率都为 $3/4$。求相容的 $r_z$ 区间和对应的 $z$ 轴正结果概率范围，并指出其中的纯态。

</div>

<div data-mb-exercise="qubit-bloch-nonorthogonal-inversion">

**练习 1.4.** 分别沿 $e_x,e_y,(e_x+e_z)/\sqrt2$ 作测量，给出的正结果概率为 $3/4,1/2,1/2$。求相容密度矩阵，说明为何这组非正交测量仍能唯一恢复态。

</div>

<div data-mb-exercise="qubit-bloch-incompatible-triple">

**练习 1.5.** 分别检查三轴概率向量 $(1,1,1/2)$ 与 $(3/4,3/4,3/4)$ 是否相容于物理态。给出两次线性反演各自的最小特征值。

</div>
