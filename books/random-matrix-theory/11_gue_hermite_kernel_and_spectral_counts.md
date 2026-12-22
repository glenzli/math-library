# 第十一章　Hermite 核、特征值计数与谱方差

上一章把全部特征值的联合密度写成了一个行列式的平方。要问某个区间里有几个特征值，不必每次把这个高维密度完整积分。用正交归一的 Hermite 函数先做乘积求和，会得到一个只含两个实变量的核；它的对角线给平均数，两个变量的耦合给方差。这里的恒等式对每个有限矩阵都成立，不需要先把维数送到无穷，也不把有限维精确公式误认成渐近定理。

## 11.1　由联合密度得到各阶相关函数

用第十章的权 $w_n$、首一多项式 $p_j$ 与平方范数 $h_j$，令
$$
\phi_j(x)=h_j^{-1/2}p_j(x)\sqrt{w_n(x)},\qquad
K_n(x,y)=\sum_{j=0}^{n-1}\phi_j(x)\phi_j(y).
$$
$\phi_j$ 关于 Lebesgue 测度正交归一。因第十章的归一化常数为 $n!\prod_{j<n}h_j$，对称联合密度就是
$$
p^{\mathrm{eig}}_n(x_1,\ldots,x_n)
=\frac1{n!}\det\bigl[K_n(x_i,x_j)\bigr]_{i,j=1}^n .
$$
等式来自将行列式写成矩阵 $(\phi_{j-1}(x_i))$ 与其转置相乘的行列式。

对 $1\le r\le n$，令
$$
\rho_r(x_1,\ldots,x_r)
=\frac{n!}{(n-r)!}\int_{\mathbb R^{n-r}}p^{\mathrm{eig}}_n(x_1,\ldots,x_n)\,dx_{r+1}\cdots dx_n .
$$
前面的因子把任选 $r$ 个不同标号并排定顺序的次数算进去。因此 $\rho_r$ 的积分记录的是对互异特征值标号取和的期望，不是已归一为一的密度。

**定理 11.1（相关函数的行列式公式）。** 对每个 $1\le r\le n$，有 $\rho_r(x_1,\ldots,x_r)=\det[K_n(x_i,x_j)]_{i,j=1}^r$。

**证明。** 对 $r\times n$ 矩阵 $(\phi_j(x_i))$ 用 Cauchy–Binet，得
$$
\det[K_n(x_i,x_j)]_{i,j=1}^r
=\sum_{\substack{J\subseteq\{0,\ldots,n-1\}\\ |J|=r}}
\det[\phi_j(x_i)]_{1\le i\le r,\,j\in J}^{\,2}.
$$
在每项右端沿最后一行展开并对 $x_r$ 积分，平方中的交叉项由正交性消失，得到删去某一列后的各余子式平方之和。每个固定的 $r-1$ 元列集由 $n-r+1$ 个 $r$ 元列集删列产生，所以积分等于 $n-r+1$ 乘上大小为 $r-1$ 的核行列式。从大小 $n$ 逐次积分到 $r$，得到因子 $(n-r)!$，与 $\rho_r$ 的归一化相消。$\square$

## 11.2　方差只剩跨边界的核平方

正交归一意味着
$$
\int_{\mathbb R}K_n(x,y)K_n(y,z)\,dy=K_n(x,z),
$$
所以这个核定义到 $\phi_0,\ldots,\phi_{n-1}$ 张成空间的正交投影。对可测集合 $A\subseteq\mathbb R$，记 $N_A=\#\{i:\lambda_i\in A\}$。

**命题 11.2（计数与谱统计方差）。** 有
$$
\mathbb E N_A=\int_A K_n(x,x)\,dx,\qquad
\operatorname{Var}(N_A)=\int_{A\times A^c}|K_n(x,y)|^2\,dx\,dy.
\tag{11.2}
$$
更一般地，设 $f$ 实值，且以下高斯权矩积分绝对收敛（例如 $f$ 有界或为多项式）。记 $X_f=\sum_i f(\lambda_i)$，则
$$
\operatorname{Var}(X_f)
=\tfrac12\int_{\mathbb R^2}(f(x)-f(y))^2|K_n(x,y)|^2\,dx\,dy .
\tag{11.3}
$$

**证明。** 由 $\rho_1$ 得到计数均值，或 $X_f$ 的均值 $\int f(x)K_n(x,x)\,dx$。展开 $X_f^2$ 时，同一个标号贡献 $\int f(x)^2K_n(x,x)\,dx$，不同标号贡献
$$
\int_{\mathbb R^2}f(x)f(y)\bigl(K_n(x,x)K_n(y,y)-|K_n(x,y)|^2\bigr)\,dx\,dy
$$
（若 $n=1$，二阶行列式为零，同样可用）。减去均值平方消去前一乘积。利用 $\int|K_n(x,y)|^2dy=K_n(x,x)$，将余下的首项分别写成含 $f(x)^2$、$f(y)^2$ 的积分再平均，得 (11.3)。取 $f=\mathbf 1_A$，因对称性两个跨边界区域各贡献一次相同的积分，得到 (11.2)。$\square$

## 11.3　把一个长度为 $n$ 的核和式压成两项

首一正交多项式的递推在这里是
$$
x p_j(x)=p_{j+1}(x)+\frac{h_j}{h_{j-1}}p_{j-1}(x)\qquad(j\ge1).
$$
因为 $x p_j$ 首一，$p_{j+1}$ 的系数是一；对次数不超过 $j-2$ 的 $p_\ell$，可以把 $x$ 转给 $p_\ell$，其次数仍低于 $j$，故内积为零。偶高斯权使 $p_j$ 的奇偶性与 $j$ 一致，故 $p_j$ 这一项的系数也为零。最后 $\langle xp_j,p_{j-1}\rangle=\langle p_j,xp_{j-1}\rangle=h_j$ 读出所列系数。对 $j=0$ 只保留升次的一项。于是 (10.2) 给
$$
x\phi_j(x)=\sqrt{\frac{j+1}{n}}\phi_{j+1}(x)+\sqrt{\frac jn}\phi_{j-1}(x),
$$
约定 $\phi_{-1}=0$。代入 $(x-y)K_n(x,y)$，相邻两项交错抵消，仅余截断边界：
$$
(x-y)K_n(x,y)=
\phi_n(x)\phi_{n-1}(y)-\phi_{n-1}(x)\phi_n(y).
\tag{11.4}
$$
这就是本归一化的 Christoffel–Darboux 恒等式。比如在 (11.3) 取 $f(x)=x$，右端成为 (11.4) 的平方积分的一半。两项范数都为一且互相正交，所以得到 $\operatorname{Var}(\operatorname{Tr}H)=1$，与直接在矩阵坐标计算一致。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 对 $n=2$，明确写出 $K_2(x,y)$，算出二阶相关函数，并与第十章的全联合密度核对归一化倍数。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 对 $n=2$ 和 $A=[0,\infty)$，计算 $\mathbb E N_A$ 与 $\operatorname{Var}(N_A)$。提示：可先算 $\phi_0,\phi_1$ 在半轴上的两两内积。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 若 $A,B$ 是两个不交可测集合，求 $\operatorname{Cov}(N_A,N_B)$，并从二阶相关函数说明它为什么总非正。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 用 (11.3)、(11.4) 和 Hermite 三项递推求 $\operatorname{Var}(\operatorname{Tr}H^2)$。不要直接从独立矩阵坐标计算。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 令 $M_A=(\int_A\phi_i(x)\phi_j(x)\,dx)_{0\le i,j<n}$。展开联合密度中的两个行列式，证明 $\mathbb E z^{N_A}=\det(I+(z-1)M_A)$；由此算 $n=2,A=[0,\infty)$ 时 $N_A=0$ 的概率。

</div>
