# 第三十六章　只选出一部分正交轴时，Morse 指标怎样读出标架空间的同调

旋转群要求选齐一整组正交轴，但许多几何问题只需选出前几根。例如三维空间中一个有序的二标架已经确定第三根定向轴，在更高维时部分标架还能向未选的方向独立倾斜。对矩形矩阵的迹高度，除了前面研究过的轴间转动，这些外向变化也会影响临界指标。我们将把两类方向分开，并由固定点不等式得到实 Stiefel 流形的完整模二 Betti 数。

## 36.1 矩形正交约束与迹梯度

对整数 $1\le k\le n$，令实 Stiefel 流形为

$$
V_k(\mathbb R^n)=\{X\in\mathbb R^{n\times k}:X^{\mathsf T}X=I_k\}.
$$

其元素是 $\mathbb R^n$ 中有序的 $k$ 支正交单位向量。约束映射 $X\mapsto X^{\mathsf T}X-I$ 的微分在 $X$ 处为 $Z\mapsto X^{\mathsf T}Z+Z^{\mathsf T}X$，对任意对称矩阵 $H$ 取 $Z=XH/2$ 即得 $H$，所以正则值定理保证这是紧光滑流形，维数 $nk-k(k+1)/2$。

将 $X$ 补成正交矩阵 $(X,X_\perp)$，其切向量可唯一写成

$$
Z=X\Omega+X_\perp K,\qquad \Omega^{\mathsf T}=-\Omega,\quad
K\in\mathbb R^{(n-k)\times k}.
$$

其中第一项给标架内的轴转动，第二项给选出的子空间向未选方向的转动。对给定矩形实矩阵 $A$，考察高度函数

$$
f_A(X)=-\operatorname{tr}(A^{\mathsf T}X).
$$

在 Frobenius 内积下，法空间为 $\{XS:S=S^{\mathsf T}\}$，因为这些矩阵与上式两类切向量均正交，维数也正好等于约束数。因此

$$
\operatorname{grad} f_A(X)=-A+X\operatorname{sym}(X^{\mathsf T}A),
\qquad
\operatorname{sym}(B)=\frac{B+B^{\mathsf T}}2.
$$

临界条件恰为存在实对称 $S$ 使 $A=XS$，其中 $S=X^{\mathsf T}A$。于是 $S^2=A^{\mathsf T}A$。这与[方阵的迹函数](34_rotation_trace_height_and_procrustes_morse.md)有相似结构，却没有要求 $\det X$ 取某个值，更没有在 $k<n$ 时为标架定义不存在的行列式。

## 36.2 互异奇异值给出全部符号临界点

先设 $A$ 满列秩，且奇异值 $\sigma_1>\cdots>\sigma_k>0$。利用左右正交变换的奇异值分解，可设 $A$ 的上方 $k\times k$ 块为 $D=\operatorname{diag}(\sigma_1,\ldots,\sigma_k)$，其余行全为零；这一变换保持约束、迹函数和切空间内积。

由于 $S^2=D^2$，$S$ 与 $D^2$ 对易；互异特征值迫使 $S$ 为对角阵，且第 $i$ 元为 $s_i=\epsilon_i\sigma_i$，$\epsilon_i\in\{-1,1\}$。$S$ 可逆，临界标架由 $X=AS^{-1}$ 唯一恢复。故临界点正好为

$$
X_{\boldsymbol\epsilon}
=\begin{pmatrix}\operatorname{diag}(\epsilon_1,\ldots,\epsilon_k)\\0\end{pmatrix},
\qquad f_A(X_{\boldsymbol\epsilon})=-\sum_i\epsilon_i\sigma_i.
$$

临界点共 $2^k$ 个，允许临界值重合，但这与临界点退化并非同义。下面验证它们确实都是 Morse 临界点。

## 36.3 Hessian 的内旋与外转

取流形上一条光滑曲线 $X(t)$，满足 $X(0)=X$ 为临界点、$X'(0)=Z$。由二次求导约束得

$$
X^{\mathsf T}X''(0)+X''(0)^{\mathsf T}X+2Z^{\mathsf T}Z=0.
$$

因 $A=XS$ 且 $S$ 对称，

$$
\frac{d^2}{dt^2}f_A(X(t))\bigg|_{t=0}
=-\operatorname{tr}(S X^{\mathsf T}X''(0))
=\operatorname{tr}(S Z^{\mathsf T}Z).
$$

在临界点，这是 Hessian 的二次型；它与选取哪条实现切向量的曲线无关。写成切分解且用临界点处的对角 $S$，便有

$$
\operatorname{Hess} f_A(Z,Z)
=\sum_{1\le i<j\le k}(s_i+s_j)\Omega_{ij}^2
+\sum_{a=1}^{n-k}\sum_{i=1}^{k}s_iK_{ai}^2.
\tag{36.1}
$$

这两个坐标块互不干涉（Frobenius 归一化下内旋坐标的长度平方为二，所以对应 Hessian 特征值是 $(s_i+s_j)/2$；计算符号不受影响）。由于奇异值互异且非零，式中无零系数。对 $i<j$，$|s_i|>|s_j|$，所以内旋系数符号由 $\epsilon_i$ 决定。每个负号 $\epsilon_i=-1$ 贡献 $k-i$ 个内旋负方向以及 $n-k$ 个外转负方向。因此

$$
\boxed{\operatorname{ind}(X_{\boldsymbol\epsilon})
=\sum_{\epsilon_i=-1}(n-i).}
\tag{36.2}
$$

全正标架是唯一的全局极小点（若 $n=k$，零权的最后一项也允许另一局部极小点，但其函数值更高）。当 $n>k$，任意一个负号都产生外转负方向，故没有额外的局部极小点。该性质不同于固定定向的满标架配准。

## 36.4 模二完美性与 Poincaré 多项式

单用临界点计数只会限制同调维数。这里额外使用[第三十三章的 Smith 不等式](33_lagrangian_grassmannian_smith_perfectness_and_orientation.md)：紧光滑流形上对合的固定点空间的模二 Betti 总数不超过原空间。

对 $i=1,\ldots,k$，令 $D_i^{(n)}$ 是 $\mathbb R^n$ 中只反射第 $i$ 根轴的矩阵，$D_i^{(k)}$ 是 $\mathbb R^k$ 的对应反射，定义交换的光滑对合

$$
\tau_i(X)=D_i^{(n)} X D_i^{(k)}.
$$

若一个标架同时固定于所有对合，考察它的第 $j$ 列。在 $\tau_j$ 下该列必须满足 $-D_j^{(n)}x_j=x_j$，只可能在第 $j$ 根坐标轴上。单位约束给 $x_j=\pm e_j$；反过来任何这样的符号标架固定于全部对合。故共同固定点恰为上面的 $2^k$ 个临界点。

对合交换，故能依次在已经取出的固定点流形上限制其他对合，各固定点流形依旧紧而光滑（允许维数不同的连通分支）。迭代 Smith 不等式得原流形模二 Betti 总数至少 $2^k$。另一方面，Morse 不等式逐次给 $b_j\le m_j$，而 $\sum_jm_j=2^k$。因此每个次数都取等，得到

$$
\boxed{P_{V_k(\mathbb R^n)}(t;\mathbb F_2)
=\prod_{i=1}^k(1+t^{n-i}).}
\tag{36.3}
$$

当 $n=k$，最后一个因子 $1+t^0=2$ 记录正交群的两个分支；当 $n>k$ 所有指数为正，零次 Betti 数为一。$k=1$ 退化为球面公式 $1+t^{n-1}$。顶次指数和为 $nk-k(k+1)/2$，吻合流形维数。本结论只给出模二 Betti 数和由之决定的 Euler 示性数，不把模二 Morse 边界的消失擅自提升为整系数结论。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 在 $V_2(\mathbb R^4)$ 上取奇异值 $3,1$，列出四种临界符号的迹高度、Morse 指标及 Hessian 中每一类方向的数目。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 解释为什么在 $n>k$ 时任意带负号的临界点都不是局部极小点。若 $n=k$，最小奇异值负而其余全正时为何可能成为另一分支的局部极小点？

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 计算 $V_3(\mathbb R^5)$ 的模二 Poincaré 多项式，列出所有非零次数和 Betti 数，并计算 Euler 示性数。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 直接以列向量证明对合 $\tau_i$ 的共同固定点数为 $2^k$。若改为只对左边作反射而不反射右边，对共同固定点集会产生什么影响？

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 对 $V_2(\mathbb R^3)$，用叉乘给出与 $SO(3)$ 的微分同胚，并从 (36.3) 写出其模二 Betti 数。解释模式与满标架 $V_3(\mathbb R^3)$ 的因子为什么有一处差别。

</div>

[查看本章题解](SOLUTIONS.md#第三十六章)
