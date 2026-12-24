# 第二十二章　全最小二乘：最小奇异方向何时给出有限解

普通最小二乘只允许改右端的观测数，认为系数矩阵的每个读数都完全正确。如果矩阵和右端都来自不精确的测量，就该比较两者共同改多少，才能让方程恰好成立。把它们拼成一张增广矩阵后，最小奇异值给出了最小代价。不过，一个奇异方向未必能缩放成最后一坐标恰为负一；这时最小代价仍然确定，却没有任何有限的回归系数实现它。

## 22.1 固定回归系数时，最佳校正只有秩一

设实矩阵 $A$ 有 $m$ 行 $n$ 列，$b\in\mathbb R^m$，令 $C=[A\ b]$。对于任何矩阵 $T$，记 $\underline\sigma(T)=\min_{\|v\|_2=1}\|Tv\|_2$，其中列空间有核时最小值就是零，不排除零奇异值。全最小二乘要求
$$
\inf_{x,\ E=[\Delta A\ \Delta b]}\|E\|_F
 \quad\text{使得}\quad (A+\Delta A)x=b+\Delta b.
\tag{22.1}
$$
这里所有列的改动都用同一个 Frobenius 范数计价；不同数据单位如何计价留到下一章。

**引理 22.1（固定 $x$ 的最优改动）。** 令 $v=(x^{\mathsf T},-1)^{\mathsf T}$，则唯一最小范数校正为
$$
E_x=-\frac{Cv\,v^{\mathsf T}}{\|v\|_2^2},\qquad
\|E_x\|_F^2=\frac{\|Ax-b\|_2^2}{1+\|x\|_2^2}.
\tag{22.2}
$$

**证明。** 约束是 $Ev=-Cv$。对 $E$ 的第 $i$ 行，沿行方向 $v^{\mathsf T}$ 的分量已由给定的内积固定，垂直分量不影响约束，却会增加该行范数的平方。因此唯一最小的是各行都没有垂直分量，合起来得到 $E_x$。对秩一矩阵取 Frobenius 范数即得右式；在残差已经为零的情形，校正就是零。

## 22.2 为什么计算出的下确界可能取不到

令 $\sigma=\underline\sigma(C)$、$\lambda=\sigma^2$。$E_x$ 的平方代价是 $C^{\mathsf T}C$ 在方向 $v=(x,-1)$ 上的 Rayleigh 商。

**定理 22.2（下确界以及有限解的精确判据）。** （22.1）的下确界为 $\sigma$。它能取到，当且仅当 $C^{\mathsf T}C$ 的最小特征空间中有最后一坐标非零的向量。每个这样的向量 $(w,t)$（$t\ne0$）给一个解 $x=-w/t$，且给出了所有有限解。

**证明。** 对任意 $x$，Rayleigh 商不小于 $\lambda$。取一个最小特征向量：若最后一坐标非零，可缩放成 $(x,-1)$，所以达到这个下界。若所有最低方向最后一坐标都是零，取其中一个非零向量 $(w,0)$，用 $(w,-\varepsilon)$ 逼近它即可；Rayleigh 商对非零向量连续，对任意 $\varepsilon>0$ 该方向允许用 $x=w/\varepsilon$ 表示。于是即使不存在有限解，下确界仍是 $\sigma$。反过来，若 $x$ 达到下界，谱分解说明其 Rayleigh 商只能在最低特征空间上达到最小值，故 $(x,-1)$ 必在该空间中。这也给出了全部有限解。

由只取最后一坐标为零的向量可知 $\lambda\le\underline\sigma(A)^2$。若严格小于，最低方向绝不可能只有末坐标零；若恰相等，有限解要么有无穷多个，要么一个也没有。下面用同一个块方程分辨边界上的情形。

## 22.3 移位方程与边界余量

记 $H=A^{\mathsf T}A$、$c=A^{\mathsf T}b$、$d=b^{\mathsf T}b$。将特征向量定为 $(x,-1)$ 后，块特征方程就是
$$
(H-\lambda I)x=c,\qquad c^{\mathsf T}x=d-\lambda .
\tag{22.3}
$$

**命题 22.3（严格谱间隔与广义 Schur 判据）。** 若 $\sigma<\underline\sigma(A)$，全最小二乘解唯一，为 $x=(H-\lambda I)^{-1}c$。一般地，令 $S=H-\lambda I$，它半正定，且 $c\in\operatorname{im}S$。写
$$
\eta=d-\lambda-c^{\mathsf T}S^\dagger c
$$
（$S^\dagger$ 为 Moore–Penrose 逆），有 $\eta\ge0$。若 $\eta=0$，所有有限解为 $S^\dagger c+\ker S$；若 $\eta>0$，没有有限解。

**证明。** 注意
$$
C^{\mathsf T}C-\lambda I=
\begin{pmatrix}S&c\\c^{\mathsf T}&d-\lambda\end{pmatrix}\succeq0.
$$
主块 $S$ 半正定。取 $z\in\ker S$，在向量 $(z,t)$ 上的二次型是 $2t z^{\mathsf T}c+t^2(d-\lambda)$。它对足够小的正负 $t$ 都非负，故 $z^{\mathsf T}c=0$，这就给 $c\in\operatorname{im}S$。将 $(-S^\dagger c,1)$ 代入同一个二次型得到 $\eta\ge0$。解决（22.3）的第一式得到 $x=S^\dagger c+z$、$z\in\ker S$；这时第二式不再依赖 $z$，恰要求 $\eta=0$，故得一般判据。

有严格谱间隔时，$S$ 正定，且最低特征向量不能在最后一坐标为零的超平面（否则其商至少是 $\underline\sigma(A)^2$）。据定理 22.2 已有一个解，再用第一条方程的可逆性即得唯一。这样移位方程是极小奇异值已经确定后的结果，并不是先把 $\lambda$ 当作零来回代。

在严格间隔下还可检验 $\lambda$ 是标量方程
$$
\phi(t)=d-t-c^{\mathsf T}(H-tI)^{-1}c=0,\qquad t<\lambda_{\min}(H)
\tag{22.4}
$$
的唯一根。消去前块即得到这条方程；在给定区间内，$\phi'(t)=-1-\|(H-tI)^{-1}c\|_2^2<0$，所以根不会重复。数值求解时仍应注意，形成 $C^{\mathsf T}C$ 和直接计算最小奇异向量不是同一稳定性；本章用移位方程解释精确代数与灵敏度，不把计算正规方程当成默认做法。原始奇异值分析见 [Golub 与 Van Loan 的论文](https://doi.org/10.1137/0717073)。

## 习题

<div data-mb-exercise="ch22-ex01">

令 $A=(2,0)^{\mathsf T}$、$b=(1,1)^{\mathsf T}$。求全最小二乘的最小代价、有限解，以及唯一最佳数据改动的秩一公式。

</div>

<div data-mb-exercise="ch22-ex02">

取 $A=(1,0)^{\mathsf T}$、$b=(0,\gamma)^{\mathsf T}$，$\gamma\ge0$。分别对 $\gamma<1,\gamma=1,\gamma>1$ 判定取到性和全部有限解；在不取到时给趋近下确界的序列。

</div>

<div data-mb-exercise="ch22-ex03">

若 $Ax=b$ 本来就相容，证明全最小二乘的全部有限解正是该线性方程的所有解。对 $A=\begin{pmatrix}1&1\\0&0\\0&0\end{pmatrix}$、$b=(2,0,0)^{\mathsf T}$ 写出解集。

</div>

<div data-mb-exercise="ch22-ex04">

取 $A=\begin{pmatrix}1&0\\0&2\\0&0\end{pmatrix}$、$b=(0,1,2/\sqrt3)^{\mathsf T}$。用命题 22.3 求最低特征值与全部有限解，说明为何相等的最小奇异值不必意味着没有解。

</div>

<div data-mb-exercise="ch22-ex05">

令 $A=(3,0)^{\mathsf T}$、$b=(1,2)^{\mathsf T}$。用（22.4）将 $\lambda$ 隔离在 $(3,4)$，再求其精确值和回归系数。

</div>
