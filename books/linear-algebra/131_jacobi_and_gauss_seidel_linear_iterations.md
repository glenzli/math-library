# 第一百三十一章　线性方程组的 Jacobi 与 Gauss–Seidel 定常迭代

对线性方程组，可将系数矩阵分裂为易于求解的部分与余项，构造定常线性迭代。Jacobi 方法以迭代步开始时的各坐标为数据作同步更新，Gauss–Seidel 方法则在同一步内依次采用已经更新的坐标值。两种方法的迭代矩阵不同，因此各自的收敛条件可能不同。本章由迭代矩阵与误差递推建立一般收敛判据，并分别证明严格行对角占优及实对称正定条件下的相关收敛定理。

## 131.1 定常迭代及谱半径判据

设 $A\in\mathbb C^{n\times n}$ 可逆，方程为 $Ax=b$，真实解 $x_*=A^{-1}b$。将 $A$ 写作 $A=M-N$，其中 $M$ 可逆。构造迭代
$$
Mx_{k+1}=Nx_k+b
\quad\Longleftrightarrow\quad
x_{k+1}=Bx_k+c,\qquad B=M^{-1}N,\quad c=M^{-1}b.
\tag{131.1}
$$
矩阵 $B$ 在各步均不变。定义误差 $e_k=x_k-x_*$。因为精确解满足 $Mx_*=Nx_*+b$，两式相减得
$$
e_{k+1}=Be_k,\qquad e_k=B^ke_0.
$$

**定理 131.1（定常迭代的谱半径判据）。** 迭代 (131.1) 对每个初始向量 $x_0$ 均收敛至 $x_*$，当且仅当 $B$ 的谱半径满足 $\rho(B)<1$。

**证明。** 若 $\rho(B)<1$，将 $B$ 作 Jordan 分解。对于任一大小为 $m$ 的 Jordan 块 $\lambda I+J$，其中 $J^m=0$，其 $k$ 次幂可用二项式展开为 $\sum_{j=0}^{\min(k,m-1)}\binom kj\lambda^{k-j}J^j$。若 $\lambda=0$，该块的充分高次幂为零；若 $0<|\lambda|<1$，每项都是固定有限次数的多项式增长乘指数衰减，均趋于零。故 $B^k\to0$，对每个 $e_0$ 均有 $e_k\to0$。反之，若存在 $|\lambda|\ge1$ 的特征值，取非零对应特征向量作为 $e_0$，误差就是 $\lambda^ke_0$，不趋于零，故并非对所有初值均收敛。$\square$

对实矩阵，虽然判据使用复谱，结论同样成立：如果所有实初值均收敛，则由实线性性，将任意复初值分成实部与虚部可推出复初值也收敛。一个充分条件为存在某种诱导算子范数 $\|B\|<1$，此时
$$
\|e_k\|\le \|B\|^k\|e_0\|.
$$
某一指定诱导范数不小于一，并不能推出谱半径不小于一。

## 131.2 Jacobi 迭代与严格行对角占优

假设 $A$ 的所有对角元非零。写
$$
A=D+L+U,
$$
其中 $D$ 为对角部分，$L,U$ 分别是严格下、上三角部分（保留原矩阵的符号）。将非对角部分移至方程右端，得到 Jacobi 迭代
$$
Dx_{k+1}=b-(L+U)x_k.
\tag{131.2}
$$
第 $i$ 个新坐标由上一步各坐标独立确定：
$$
(x_{k+1})_i=\frac1{a_{ii}}\left(b_i-\sum_{j\ne i}a_{ij}(x_k)_j\right).
$$
因此在给定 $x_k$ 后，各新坐标可独立计算。这一方法的迭代矩阵是 $B_J=-D^{-1}(L+U)$。

**命题 131.2（Jacobi 迭代的严格行对角占优条件）。** 若矩阵 $A$ 严格按行对角占优，即
$$
|a_{ii}|>\sum_{j\ne i}|a_{ij}|\qquad(1\le i\le n),
$$
则 Jacobi 迭代从任意初始向量收敛至唯一解，且有
$$
\|e_k\|_\infty\le
\left(\max_i\frac{\sum_{j\ne i}|a_{ij}|}{|a_{ii}|}\right)^k
\|e_0\|_\infty.
$$

**证明。** 诱导无穷范数等于各行元素绝对值之和的最大值，所以
$$
\|B_J\|_\infty=\max_i\frac{\sum_{j\ne i}|a_{ij}|}{|a_{ii}|}<1.
$$
若 $Ax=0$ 且 $x\ne0$，选取达到 $\|x\|_\infty$ 的坐标 $i$，第 $i$ 行方程给 $|a_{ii}|\|x\|_\infty\le(\sum_{j\ne i}|a_{ij}|)\|x\|_\infty$，与严格行对角占优矛盾，故 $A$ 可逆。应用一般迭代的误差递推即得结论。$\square$

## 131.3 Gauss–Seidel 迭代与严格行对角占优

仍写 $A=D+L+U$，定义
$$
(D+L)x_{k+1}=b-Ux_k.
\tag{131.3}
$$
因为 $D+L$ 为对角元非零的下三角矩阵，可采用前代法求解。第 $i$ 个坐标的公式是
$$
(x_{k+1})_i=\frac1{a_{ii}}\left(
b_i-\sum_{j<i}a_{ij}(x_{k+1})_j-\sum_{j>i}a_{ij}(x_k)_j
\right).
$$
因此该方法在一次迭代内按坐标顺序更新，并立即用于随后坐标的计算。该方法的迭代矩阵为 $B_G=-(D+L)^{-1}U$。

**命题 131.3（Gauss–Seidel 迭代的严格行对角占优条件）。** 若 $A$ 严格按行对角占优，则 Gauss–Seidel 从任意初始向量收敛。

**证明。** 设 $B_Gv=\lambda v$，$v\ne0$，并假设 $|\lambda|\ge1$。由 $-\!Uv=\lambda(D+L)v$，选取 $i$ 使 $|v_i|=\|v\|_\infty>0$，得到
$$
|\lambda||a_{ii}||v_i|
\le |\lambda|\sum_{j<i}|a_{ij}||v_j|+\sum_{j>i}|a_{ij}||v_j|.
$$
除以 $|\lambda||v_i|$，利用 $|\lambda|\ge1$ 与 $|v_j|\le|v_i|$，可推出 $|a_{ii}|\le\sum_{j\ne i}|a_{ij}|$，矛盾。因此所有特征值的模严格小于一，由定理 131.1 得收敛。$\square$ 严格行对角占优还给出显式误差界。令 $\ell_i=\sum_{j<i}|a_{ij}|$、$u_i=\sum_{j>i}|a_{ij}|$，则 $|a_{ii}|-\ell_i>u_i\ge0$。由 $(D+L)e_{k+1}=-Ue_k$，取 $i$ 使 $|(e_{k+1})_i|=\|e_{k+1}\|_\infty$，有 $(|a_{ii}|-\ell_i)\|e_{k+1}\|_\infty\le u_i\|e_k\|_\infty$。故 $\|e_k\|_\infty\le q_G^k\|e_0\|_\infty$（$k\ge1$），其中 $q_G=\max_i u_i/(|a_{ii}|-\ell_i)<1$。

## 131.4 正定情形的 Gauss–Seidel 能量收敛

进一步假设 $A\in\mathbb R^{n\times n}$ 实对称正定，$b$ 实向量。定义二次函数
$$
\varphi(x)=\tfrac12x^{\mathsf T}Ax-b^{\mathsf T}x.
$$
沿标准坐标方向 $u_i$ 改变 $x$ 为 $x+tu_i$，有
$$
\varphi(x+tu_i)=\varphi(x)+t(Ax-b)_i+\tfrac12a_{ii}t^2.
$$
其中 $a_{ii}>0$，故最小值在 $t=(b-Ax)_i/a_{ii}$ 处达到；该增量即 Gauss–Seidel 方法在第 $i$ 坐标采用当前其余坐标数据时的更新量。更新量为 $t$，则函数值的下降量为 $a_{ii}t^2/2$。

**定理 131.4（正定矩阵的 Gauss–Seidel 收敛性）。** 对任意实对称正定矩阵，Gauss–Seidel 方法从每个初始向量收敛至真实解。

**证明。** 记误差 $e=x-x_*$。因 $\varphi(x)-\varphi(x_*)=\frac12\|e\|_A^2$，在每个坐标更新中能量范数平方下降 $a_{ii}t^2\ge0$。若一整轮能量保持不变，所有坐标更新量均为零；于是轮内各次更新均保持轮首向量不变，所有残差坐标都为零。由于 $A$ 可逆，轮首误差为零。因此对所有非零误差 $e$，一轮后满足严格不等式 $\|B_Ge\|_A<\|e\|_A$。在紧致的 $A$ 范数单位球面上，连续函数 $e\mapsto\|B_Ge\|_A$ 取得最大值 $q$；取得该最大值的单位向量亦满足严格下降条件，所以 $q<1$。迭代得到 $\|e_k\|_A\le q^k\|e_0\|_A\to0$。$\square$

正定性不能单独保证普通 Jacobi 方法收敛。例如三阶矩阵对角为一、非对角均为 $3/4$，它的特征值为 $5/2,1/4,1/4$，所以正定。但 $B_J=I-A$ 的特征值之一为 $-3/2$，故 Jacobi 对某些初始向量发散。因此使用同步更新或逐坐标更新会导致不同的能量变化关系与收敛条件。

## 习题

<div data-mb-exercise="ch131-ex01">

**131.1** 对 $A=\begin{pmatrix}4&1\\1&3\end{pmatrix}$、$b=(1,2)^{\mathsf T}$、$x_0=0$，计算第一次 Jacobi 更新及第一次 Gauss–Seidel 更新，比较各自的第二坐标。

</div>

<div data-mb-exercise="ch131-ex02">

**131.2** 沿用习题 131.1 的矩阵，写出两种方法的迭代矩阵并求谱半径，验证二者从任意初值收敛。

</div>

<div data-mb-exercise="ch131-ex03">

**131.3** 对 $A=\begin{pmatrix}3&-1&0\\1&4&1\\0&-1&2\end{pmatrix}$，验证严格对角占优条件，求 Jacobi 的无穷范数误差比，并说明 Gauss–Seidel 是否也收敛。

</div>

<div data-mb-exercise="ch131-ex04">

**131.4** 对三阶实对称矩阵，对角元均为一、非对角元均为 $3/4$，直接求出其谱和 Jacobi 迭代矩阵的谱。举出一个 Jacobi 发散的初始误差方向。

</div>

<div data-mb-exercise="ch131-ex05">

**131.5** 对 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$、$b=0$，取 $x_0=(1,1)^{\mathsf T}$。用逐坐标最小化计算一次 Gauss–Seidel 更新，求新旧能量范数平方及每次坐标更新的能量下降量。

</div>
