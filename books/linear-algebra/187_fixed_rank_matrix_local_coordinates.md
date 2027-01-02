# 第一百八十七章　固定秩矩阵流形与切空间

矩阵的固定秩条件可以在局部表示为矩阵元素间的光滑关系。选定一个可逆子式后，其余矩阵块中存在由秩条件确定的分量。本章通过分块消元给出固定秩矩阵集合的局部坐标，计算其维数与切空间，并用正交投影给出切空间的基无关刻画。

## 187.1 分块秩条件与 Schur 补

设矩阵空间为 $\mathbb F^{m\times n}$，其中 $\mathbb F=\mathbb R$ 或 $\mathbb C$，$m,n\ge1$。对 $0\le r\le\min(m,n)$，定义固定秩集合
$$
\mathcal M_r=\{A\in\mathbb F^{m\times n}:\operatorname{rank}A=r\}.
$$
先取 $r\ge1$ 且 $A\in\mathcal M_r$。根据秩的子式刻画，存在一个非零的 $r$ 阶子式。这里的行、列指标可分别选取，不要求该子式为主子式。适当排列行、列后，将该子式对应的子矩阵置于左上角，记为
$$
A=\begin{pmatrix}P&Q\\R&S\end{pmatrix},
$$
其中 $P$ 为可逆的 $r\times r$ 矩阵，$Q,R,S$ 大小依次为 $r\times(n-r),(m-r)\times r,(m-r)\times(n-r)$。对附近的矩阵，只要该子块仍可逆，就有以下恒等式（第37章的块消元）：
$$
\begin{pmatrix}I_r&0\\-RP^{-1}&I_{m-r}\end{pmatrix}
A
\begin{pmatrix}I_r&-P^{-1}Q\\0&I_{n-r}\end{pmatrix}
=\begin{pmatrix}P&0\\0&S-RP^{-1}Q\end{pmatrix}.
\tag{187.1}
$$
左、右乘子可逆，因此
$$
\operatorname{rank}A=r+\operatorname{rank}(S-RP^{-1}Q).
\tag{187.2}
$$
在该坐标区域内，秩固定为 $r$ 恰等价于 $S=RP^{-1}Q$。利用可逆子式可将固定秩集合局部表示为函数图像，无须同时处理所有相关的子式方程。

## 187.2 局部坐标与维数

**定理187.1（固定秩流形的局部维数）。** 固定秩集合 $\mathcal M_r$ 在每个点附近都有 $r(m+n-r)$ 个独立的 $\mathbb F$ 值光滑参数。对 $\mathbb F=\mathbb R$，这就是实维数；对 $\mathbb F=\mathbb C$，对应实维数 $2r(m+n-r)$。

**证明。** 对 $r=0$，集合仅含零矩阵，维数为0。对 $r\ge1$，选取上述非零子式并固定行列排列。由于行列式连续，$P$ 可逆的条件在矩阵空间中为开条件。由 (187.2)，这个区域内的秩 $r$ 集合恰由
$$
(P,Q,R)\longmapsto
\begin{pmatrix}P&Q\\R&RP^{-1}Q\end{pmatrix}
\tag{187.3}
$$
给出。参数允许 $P$ 取任意可逆 $r$ 阶矩阵，$Q,R$ 任取相应尺寸。逆映射为三个参数块的坐标投影，正、逆映射均光滑，因为在可逆矩阵集合上 $P^{-1}$ 的元素可写作代数余子式除以非零行列式。具体而言，环境矩阵空间中的坐标变换 $(P,Q,R,S)\mapsto(P,Q,R,S-RP^{-1}Q)$ 也光滑可逆，将固定秩条件化为最后一块等于零。这直接证明局部为光滑子流形，无须调用隐函数定理。

参数总数为
$$
r^2+r(n-r)+(m-r)r=r(m+n-r).
$$
复矩阵的每个复坐标对应两个实参数。若某个剩余块尺寸为零，则视为空块，公式仍成立。$\square$

例如 $2\times3$ 的秩一矩阵在某个非零元素附近具有4个实参数（若为实矩阵），而不是6个。不能将环境维数与所有二阶子式的个数之差直接作为该维数，因为不同子式约束之间未必独立。

## 187.3 曲线速度与切空间

给定 $A\in\mathcal M_r$，称 $H$ 为一个切向速度，若存在定义在实参数 $t=0$ 邻域内的可微矩阵曲线 $A(t)\in\mathcal M_r$，满足 $A(0)=A$、$A'(0)=H$。其集合记为 $T_A\mathcal M_r$。对于复矩阵，曲线参数仍为实数。

先取 $r\ge1$，使用上面的块坐标。在 $t=0$ 的切向分量分别写为 $\dot P,\dot Q,\dot R,\dot S$，曲线满足 $S(t)=R(t)P(t)^{-1}Q(t)$，得
$$
\dot S=\dot R P^{-1}Q-RP^{-1}\dot P P^{-1}Q+RP^{-1}\dot Q.
\tag{187.4}
$$
这里使用逆矩阵的求导公式 $(P^{-1})'=-P^{-1}P'P^{-1}$，后者通过对 $PP^{-1}=I$ 求导得到。反过来若各块速度满足此式，可令 $P(t)=P+t\dot P,Q(t)=Q+t\dot Q,R(t)=R+t\dot R$，在保证 $P(t)$ 可逆的某个零邻域内，用 (187.3) 构造曲线，其各块导数即为所给速度。故 (187.4) 是充要条件。

由此可见，固定秩的切空间是一个线性子空间，但其具体方程系数依赖基点矩阵 $A$。不能仅由速度矩阵的秩来判断它是否属于切空间。

## 187.4 基无关的切空间条件

记 $A^+$ 为伪逆，$P_c=AA^+$ 为到 $\operatorname{im}A$ 的正交投影，$P_r=A^+A$ 为到 $(\ker A)^\perp$ 的正交投影。

**定理187.2（切空间的正交投影刻画）。** 对任意 $0\le r\le\min(m,n)$ 和 $A\in\mathcal M_r$，
$$
T_A\mathcal M_r
=\{H:(I_m-P_c)H(I_n-P_r)=0\}.
\tag{187.5}
$$
换言之，切向速度必须将 $\ker A$ 映到 $\operatorname{im}A$ 中。

**证明。** 对 $r=0$，$A=0$ 且固定秩集合为单点，切空间为 $\{0\}$；两个投影均为0，式 (187.5) 仍成立。对 $r\ge1$，由奇异值分解，存在酉（实数情形正交）矩阵 $U,V$ 使
$$
U^*AV=\begin{pmatrix}\Sigma&0\\0&0\end{pmatrix}
$$
其中 $\Sigma$ 为正对角可逆 $r$ 阶块。固定的可逆线性坐标变换 $T\mapsto U^*TV$ 保留矩阵秩并将曲线速度变换为 $U^*HV$。在变换后的基点处，式 (187.4) 中 $Q=R=0$，故速度条件恰为其右下块为零，即
$$
U^*HV=\begin{pmatrix}H_{11}&H_{12}\\H_{21}&0\end{pmatrix}.
$$
在变换后的坐标中，列空间投影的矩阵为 $U^*P_cU=\operatorname{diag}(I_r,0_{m-r})$，行空间投影的矩阵为 $V^*P_rV=\operatorname{diag}(I_r,0_{n-r})$。因此只留下 $H$ 的右下块的操作正是 $(I_m-P_c)H(I_n-P_r)$，故有 (187.5)。又 $I_n-P_r$ 的像为 $\ker A$，而 $I_m-P_c$ 的核为 $\operatorname{im}A$，故与定理中的基无关条件等价。$\square$

这个条件也给出切空间的维数：在适配的基中其余三个块可任取，右下块必须为零，故恰有 $r(m+n-r)$ 个独立域值坐标，与局部坐标数一致。

## 习题

<div data-mb-exercise="ch187-ex01">

**187.1** 取实矩阵 $A=\begin{pmatrix}p&q\\r&s\end{pmatrix}$，在 $p\ne0$ 的区域给出秩一矩阵的参数坐标，并计算在该区域秩一矩阵集合的实维数。

</div>

<div data-mb-exercise="ch187-ex02">

**187.2** 对 $m=4,n=3,r=2$，计算固定秩集合的独立域值参数个数；若为复矩阵，再写出其实维数。

</div>

<div data-mb-exercise="ch187-ex03">

**187.3** 对 $A=\begin{pmatrix}2&0\\0&0\end{pmatrix}$，使用 (187.5) 判断切向速度 $H$ 的条件，并给出一个秩为2的切向速度。

</div>

<div data-mb-exercise="ch187-ex04">

**187.4** 取 $A=\begin{pmatrix}1&2\\3&6\end{pmatrix}$，由 (187.4) 将右下块的速度表示为其他三个元素的速度，并验证取 $\dot P=1,\dot Q=\dot R=0$ 时的切向速度。

</div>

<div data-mb-exercise="ch187-ex05">

**187.5** 给定任意秩为 $r$ 的矩阵 $A$，证明对于任意相应阶数的方阵 $L\in\mathbb F^{m\times m}$、$M\in\mathbb F^{n\times n}$，$LA+AM$ 都是一个切向速度，并说明如何构造对应曲线。

</div>
