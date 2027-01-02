# 第一百二十九章　GMRES 与 Krylov 最小残差

Krylov 子空间除用于特征值计算之外，也可作为非奇异线性方程组的近似解空间。在逐步扩大的仿射候选空间内，须指定近似解的最优性条件。一般非奇异矩阵不必定义正定能量内积，因此可采用欧氏残差范数最小化。本章研究广义最小残差方法 GMRES，利用 Arnoldi 分解将原最小残差问题转化为低维最小二乘问题，并给出有限步终止性质与残差多项式刻画。

## 129.1 候选空间与残差

设 $A\in\mathbb C^{n\times n}$ 可逆，$b\in\mathbb C^n$，给定初始向量 $x_0$。原方程及初始残差为
$$
Ax=b,\qquad r_0=b-Ax_0.
$$
若 $r_0=0$，则 $x_0$ 已为精确解，无需迭代。以下假设 $r_0\ne0$。令
$$
\mathcal K_k=\mathcal K_k(A,r_0)=
\operatorname{span}(r_0,Ar_0,\ldots,A^{k-1}r_0).
$$
第 $k$ 步 GMRES 在仿射空间 $x_0+\mathcal K_k$ 中求解
$$
x_k=\arg\min_{x\in x_0+\mathcal K_k}\|b-Ax\|_2.
\tag{129.1}
$$

**定理 129.1。** (129.1) 对每个 $k\ge1$ 具有唯一最小点。其残差 $r_k=b-Ax_k$ 满足
$$
r_k\perp A\mathcal K_k,
\tag{129.2}
$$
而且 $\|r_k\|_2$ 随 $k$ 非增。

**证明。** 设候选向量为 $x=x_0+v$，其中 $v\in\mathcal K_k$。残差为 $r_0-Av$。对线性子空间 $A\mathcal K_k$，取 $r_0$ 在该空间上的正交投影，得到唯一向量 $z$ 使 $\|r_0-z\|_2$ 最小，且 $r_0-z\perp A\mathcal K_k$。由于 $A$ 可逆，存在唯一 $v\in\mathcal K_k$ 使 $Av=z$，即得到所求最小点。故最小点存在且唯一，并满足 (129.2)。由候选空间随 $k$ 嵌套扩大知最小残差范数非增。$\square$

(129.2) 是对残差的正交条件，而不是对误差 $x-x_k$ 的正交条件。一般矩阵既不必正规也不必正定，故二者的正交条件一般不同。

## 129.2 Arnoldi 关系与小型最小二乘

令 $\beta=\|r_0\|_2$，从 $q_1=r_0/\beta$ 开始实施 Arnoldi 过程。记其精确停止步数为 $s$。当 $1\le k<s$ 时，已得到正交归一矩阵 $Q_k,Q_{k+1}$ 及关系
$$
AQ_k=Q_{k+1}\overline H_k,
$$
其中 $\overline H_k\in\mathbb C^{(k+1)\times k}$，前 $k$ 行是上 Hessenberg 矩阵 $H_k$，最后一行只有最后一个元素可能非零。

**命题 129.2。** 在 $1\le k<s$ 时，GMRES 最小点可写为
$$
x_k=x_0+Q_k y_k,\qquad
y_k=\arg\min_{y\in\mathbb C^k}\|\beta e_1-\overline H_k y\|_2.
\tag{129.3}
$$
其中 $e_1$ 为 $\mathbb C^{k+1}$ 的第一坐标向量；$\overline H_k$ 列满秩。

**证明。** 因 $Q_k$ 的列构成 $\mathcal K_k$ 的基，任一候选向量可唯一表示为 $x_0+Q_ky$。同时 $r_0=\beta Q_{k+1}e_1$，故
$$
b-A(x_0+Q_ky)=Q_{k+1}(\beta e_1-\overline H_k y).
$$
$Q_{k+1}$ 等距，取范数得原问题与低维最小二乘问题的目标值相同。若 $\overline H_ky=0$，则 $AQ_ky=0$，$A$ 可逆及 $Q_k$ 列独立推出 $y=0$，所以低维最小二乘的系数矩阵满列秩。$\square$

当 $k=s$，Arnoldi 关系为 $AQ_s=Q_sH_s$。由于 $A$ 可逆，$H_s$ 为可逆方阵（若 $H_sy=0$，则 $AQ_sy=0$，于是 $y=0$）。取 $y=H_s^{-1}(\beta e_1)$ 得到残差为零的候选解，其中此时 $e_1\in\mathbb C^s$。因此 GMRES 在精确算术中最迟于 $s\le n$ 步得到精确解。精确算术下 Arnoldi 过程终止表明该子空间是 $A$ 的不变子空间；此时可直接求解线性系统。

实际实现小型最小二乘时可以用 QR 分解而无须通过正规方程求解，以避免正规方程造成的条件数平方；本章的推导是对数学最小点的刻画。

## 129.3 残差多项式

由于每个 $v\in\mathcal K_k$ 都可写作 $v=q(A)r_0$，其中多项式 $q$ 的次数至多 $k-1$，每个候选残差具有形式
$$
r_0-Av=(I-Aq(A))r_0=p(A)r_0
$$
其中 $p(z)=1-zq(z)$ 满足 $\deg p\le k$ 与 $p(0)=1$。反向任意满足这些约束的 $p$ 都可写成 $1-zq(z)$，因为 $1-p(z)$ 的常数项为零。所以
$$
\|r_k\|_2=\min_{\deg p\le k,\ p(0)=1}\|p(A)r_0\|_2.
\tag{129.4}
$$
最优多项式未必唯一，但相应最优残差唯一。

**命题 129.3。** 若 $A=U\Lambda U^*$ 正规且可逆，则对任意多项式 $p$ 满足 $\deg p\le k,p(0)=1$，有
$$
\|r_k\|_2\le \max_{\lambda\in\operatorname{spec}(A)}|p(\lambda)|\,\|r_0\|_2.
\tag{129.5}
$$

**证明。** 由 (129.4)，最小残差范数不超过任一候选残差范数 $\|p(A)r_0\|$。正规谱分解给出 $p(A)=Up(\Lambda)U^*$，其算子范数等于各 $|p(\lambda)|$ 的最大值。代入即得所证不等式。$\square$

对非正规矩阵，仅由多项式在各特征值上的模不能一般地得到 (129.5) 的估计。一般仍可用 (129.4) 以及矩阵 $p(A)$ 的算子范数估计。若 $A$ 为 Hermitian 正定，谱包含于 $[a,c]$ 且 $0<a\le c$，取候选多项式 $p(z)=(1-2z/(a+c))^k$。由于在实区间 $[a,c]$ 上 $|1-2z/(a+c)|\le (c-a)/(c+a)$，得到
$$
\|r_k\|_2\le
\left(\frac{c-a}{c+a}\right)^k\|r_0\|_2
\qquad(k\ge1).
$$
当 $a=c$ 时右端为零，因而一步得到精确解；此时 $A=aI$。下一章将讨论正定情形下最小化能量误差的共轭梯度法。

## 习题

<div data-mb-exercise="ch129-ex01">

**129.1** 对 $A=\operatorname{diag}(2,1)$、$b=(1,1)^{\mathsf T}$、$x_0=0$，计算一步 GMRES 的近似解与残差，验证残差垂直于 $A\mathcal K_1$。

</div>

<div data-mb-exercise="ch129-ex02">

**129.2** 沿用习题 129.1，显式求第一步 Arnoldi 的 $\overline H_1$，利用小型最小二乘重新计算一步 GMRES 解并与直接极小化核对。

</div>

<div data-mb-exercise="ch129-ex03">

**129.3** 设 $A=\begin{pmatrix}1&1\\0&1\end{pmatrix}$、$b=e_2$、$x_0=0$。求第一步 GMRES 的解和残差范数，并验证第二步空间已允许精确解。

</div>

<div data-mb-exercise="ch129-ex04">

**129.4** 对任意可逆矩阵 $A$，若初始残差 $r_0$ 是其特征向量，证明只需一步 GMRES 就能得到精确解，并构造达到零残差的多项式。

</div>

<div data-mb-exercise="ch129-ex05">

**129.5** 若 Hermitian 正定矩阵的谱位于 $[2,6]$，利用 (129.5) 的简单区间多项式给出五步残差相对于初始残差的上界，并写出对应的候选多项式。

</div>
