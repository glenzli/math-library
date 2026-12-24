# 第四十五章　Lagrange 图上二次形式为零，为什么另一个复体积相位还能校准面积

上一章校准复子流形的是 $\omega$ 的幂。若实 $n$ 维子流形是 Lagrange 的，其切空间恰恰满足 $\omega=0$，故不能再使用同一校准。然而复欧氏空间还有一个复 $n$ 次体积形式，它在 Lagrange 平面上的模长恰好等于 Euclidean 体积，只剩一个相位自由度。本章证明固定相位给出另一份校准，随后对梯度图推导特殊 Lagrange 方程及其线性化，说明为什么它是一类非线性椭圆方程，并展示二维与三维的不同具体表达式。

## 45.1 复体积形式的点态不等式

在 $\mathbb C^n$ 的标准坐标中，取

$$
\Psi=dz_1\wedge\cdots\wedge dz_n,\qquad
\alpha_\theta=\operatorname{Re}(e^{-i\theta}\Psi),\quad \theta\in\mathbb R.
$$

它们是常系数形式，实形式 $\alpha_\theta$ 因而闭。对任意有向实 $n$ 维平面上的 Euclidean 正交单位标架 $(v_1,\ldots,v_n)$，以这些向量为列组成复矩阵 $V$。有

$$
\Psi(v_1,\ldots,v_n)=\det_{\mathbb C} V.
$$

各列的复 Hermitian 范数均为一，复 Hadamard 行列式不等式给 $|\det_{\mathbb C}V|\le1$。当且仅当各列复正交时取等号（由复 Gram–Schmidt，行列式的绝对值等于逐列取正交补后的长度之积）。实正交性已给 Hermitian 内积的实部为零；其虚部正是标准辛形式的取值。因而复正交等价于 $\omega(v_i,v_j)=0$ 对任意 $i,j$ 成立，即该 $n$ 维实平面是 Lagrange 平面。

**定理 45.1（特殊 Lagrange 校准）。** $\alpha_\theta$ 是一份实 $n$ 次校准。一张有向实 $n$ 维平面被它校准，当且仅当该平面为 Lagrange 平面且 $\Psi(v_1,\ldots,v_n)=e^{i\theta}$。

**证明。** 上述行列式界给 $|\alpha_\theta(v_1,\ldots,v_n)|\le|\Psi(v_1,\ldots,v_n)|\le1$。若实部恰取一，单位圆上的条件迫使 $e^{-i\theta}\Psi(v_1,\ldots,v_n)=1$，且复行列式界取等号，所以为 Lagrange 平面且复相位为 $\theta$。反向由两条件立刻得到实部一。闭性已经说明；取标准实 $\mathbb R^n$ 乘复标量 $e^{i\theta/n}$ 即给相位 $\theta$ 的定向 Lagrange 平面，确实存在取等号的标架。$\square$

因此在光滑定向 Lagrange 子流形上，可以定义复相位函数的单位圆值 $e^{i\Theta}=\Psi(v_1,\ldots,v_n)$，在更换同定向正交单位实标架时因行列式为一而不变。这个单位圆相位不必存在全局实值提升；若它为一个常值 $e^{i\theta}$，称之为相位 $\theta$ 的特殊 Lagrange 子流形。

由[上一章](44_wirtinger_calibration_and_complex_submanifold_area.md)的校准原理，这样的子流形是面积最小的且稳定。由于 $\Psi$ 的标准原函数可以取 $z_1dz_2\wedge\cdots\wedge dz_n$，$\alpha_\theta$ 也是正合的，所以在 $\mathbb C^n$ 中同一有向边界的紧比较者不要求额外的同调假设。这个最小性并非仅在 Lagrange 比较者当中成立，而是对所有同维有向光滑比较链成立。

## 45.2 梯度图的复相位

取实开域 $U\subset\mathbb R^n$、光滑函数 $u:U\to\mathbb R$。考察梯度图

$$
F(x)=x+i\nabla u(x)\in\mathbb C^n .
\tag{45.1}
$$

以 $x$ 的标准定向给图定向。拉回标准辛形式，有

$$
F^*\omega=\sum_j dx_j\wedge d(\partial_j u)=0
$$

因为 Hessian $H=D^2u$ 对称，楔积项两两抵消。故梯度图为 Lagrange 浸入，且作为图实际是嵌入。

复切向矩阵为 $I+iH$，实诱导度量矩阵为 $I+H^{\mathsf T}H=I+H^2$。于是

$$
F^*\Psi=\det(I+iH)\,dx_1\wedge\cdots\wedge dx_n,\qquad
d\operatorname{Vol}_F=\sqrt{\det(I+H^2)}\,dx .
\tag{45.2}
$$

实对称 Hessian 的实特征值记为 $\lambda_j$，正交变化可将其对角化。每个复数 $1+i\lambda_j$ 的辐角都取唯一的 $(-\pi/2,\pi/2)$ 内值 $\arctan\lambda_j$，模长为 $\sqrt{1+\lambda_j^2}$，故从 $F^*\Psi$ 与体积之比得到一个明确的实相位函数

$$
\Theta(H)=\sum_{j=1}^n\arctan\lambda_j(H),\qquad
\frac{\det(I+iH)}{\sqrt{\det(I+H^2)}}=e^{i\Theta(H)} .
\tag{45.3}
$$

这与一般 Lagrange 子流形可能无全局相位提升不同：对梯度图，(45.3) 的主值相位和给出了一个自然、连续的实提升，且范围在 $(-n\pi/2,n\pi/2)$ 中。

所以相位 $\theta$ 的特殊 Lagrange 方程为

$$
\boxed{\sum_{j=1}^n\arctan\lambda_j(D^2u)\equiv\theta\pmod{2\pi}.}
\tag{45.4}
$$

若 $U$ 连通，由连续性，左侧减 $\theta$ 必是同一个 $2\pi$ 整数倍。在 PDE 讨论中通常固定这个实值分支，直接写 $\Theta(D^2u)=\theta_0$，而不是只指定复相位后忽略可能的分支差。这一条件使 $F^*\alpha_{\theta_0}$ 恰等于图的体积密度，故梯度图便成为特殊 Lagrange 校准曲面。

## 45.3 线性化与椭圆性的准确含义

**定理 45.2（相位线性化）。** 对实对称矩阵 $H$ 和实对称扰动矩阵 $B$，

$$
D\Theta(H)[B]=\operatorname{tr}\bigl((I+H^2)^{-1}B\bigr).
\tag{45.5}
$$

**证明。** 因每个 $1+i\lambda_j$ 非零，$\det(I+iH)$ 永不为零，可局部选取复对数使其虚部等于 (45.3)（两者相差 $2\pi$ 整数倍，常数对导数无影响）。行列式微分公式给

$$
D\log\det(I+iH)[B]
=\operatorname{tr}\bigl((I+iH)^{-1}iB\bigr).
$$

又因 $(I+iH)^{-1}=(I-iH)(I+H^2)^{-1}$，故取虚部，利用 $H,B$ 为实矩阵，恰得 (45.5)。这一方法无需先对各特征值求导，重特征值处也成立。$\square$

对固定相位方程作 $u\mapsto u+\varepsilon v$ 的线性化，就得到

$$
\mathcal L_u v=\sum_{i,j=1}^n
\bigl((I+(D^2u)^2)^{-1}\bigr)_{ij}\partial_{ij}v.
\tag{45.6}
$$

系数矩阵正定，故这一完全非线性方程在每个有限 Hessian 处都是椭圆的。若 $\|D^2u\|_{\rm op}\le M$，则系数谱位于 $[(1+M^2)^{-1},1]$，从而一致椭圆；若没有 Hessian 上界，则最低特征值可以趋于零，不能凭“椭圆”二字断言满足统一的椭圆常数。

例如若 $u,v$ 是同一有界连通域上的 $C^2(\overline U)$ 解，取同一实分支相位常数，且边界函数值相同，则由 (45.5) 沿 Hessian 线段积分，

$$
0=\Theta(D^2u)-\Theta(D^2v)
=\operatorname{tr}\bigl(A(x)D^2(u-v)\bigr),\quad
A(x)=\int_0^1\bigl(I+((1-s)D^2v+sD^2u)^2\bigr)^{-1}ds .
$$

由于域有界且 Hessian 连续至紧闭包，$A$ 一致正定；对该无零阶项的线性非散度型方程使用经典椭圆最大值原理，$u-v$ 在边界为零，故在全域恒零。这是在这些正则假设下的固定实相位 Dirichlet 唯一性，而非给定任意边界值时的存在性定理。

## 45.4 二维和三维公式的区别

当 $n=2$，有

$$
\det(I+iH)=1-\det H+i\operatorname{tr}H .
$$

相位零的条件等价于 $\operatorname{tr}H=0$ 且 $1-\det H>0$。但若实对称 $2\times2$ 矩阵迹为零，它的两个特征值即 $\lambda,-\lambda$，故 $\det H=-\lambda^2$，实部自动为正。因此零实值相位恰等价于

$$
\Delta u=0\qquad(n=2,\ \theta_0=0).
\tag{45.7}
$$

任何光滑实调和函数都在 $\mathbb C^2$ 给一个特殊 Lagrange 梯度图。例如 $u(x,y)=x^3-3xy^2$ 的 Hessian 为 $\begin{pmatrix}6x&-6y\\-6y&-6x\end{pmatrix}$，迹恒为零，故其梯度图虽然不是仿射平面，仍被 $\operatorname{Re}(dz_1\wedge dz_2)$ 校准而局部面积最小。

当 $n=3$，记实特征值的初等对称式为 $\sigma_1,\sigma_2,\sigma_3$（依次为和、两两积之和、三者之积），则

$$
\det(I+iH)=1-\sigma_2(H)+i\bigl(\sigma_1(H)-\sigma_3(H)\bigr).
$$

所以零相位方程可写为

$$
\sigma_1(H)-\sigma_3(H)=0,\qquad 1-\sigma_2(H)>0 .
\tag{45.8}
$$

必须保留实部符号条件。仅令虚部为零，可能得到负实值，意味着相位 $\pi$ 模 $2\pi$，不是零相位。与二维情况不同，此时出现 Hessian 的行列式项，不能一般化简成调和方程。

这个例子说明特殊 Lagrange 方程同时兼具几何和分析两方面的结构：几何上是闭形式校准和体积等号，分析上是谱函数的非线性椭圆 PDE。两条线的等号条件必须一致，不能从形式上消去相位分支信息。

## 习题

<div data-mb-exercise="ch45-ex01">

**练习 45.1。** 取实平面 $\mathbb R^n\subset\mathbb C^n$ 按标准定向，计算复相位。若把所有坐标同时乘以 $e^{i\phi}$，新平面的相位怎样改变？

</div>

<div data-mb-exercise="ch45-ex02">

**练习 45.2。** 对二次势函数 $u(x)=a|x|^2/2$，求梯度图的相位、体积密度，并说明被哪份实复体积形式校准。

</div>

<div data-mb-exercise="ch45-ex03">

**练习 45.3。** 在二维中令 $u(x,y)=x^3-3xy^2$。求梯度图的面积密度并验证相位为零。如果定义域是单位圆盘，计算图面面积。

</div>

<div data-mb-exercise="ch45-ex04">

**练习 45.4。** 对三维 Hessian $H=\operatorname{diag}(1/2,1/2,-4/3)$，计算 $\sigma_1,\sigma_2,\sigma_3$，核对零相位方程及分支条件。再求线性化矩阵 $(I+H^2)^{-1}$。

</div>

<div data-mb-exercise="ch45-ex05">

**练习 45.5。** 构造三维实对称矩阵使 $\sigma_1-\sigma_3=0$ 但 $1-\sigma_2<0$，计算它的实际相位。这为什么不是相位零特殊 Lagrange Hessian？

</div>

[查看本章题解](SOLUTIONS.md#第四十五章)
