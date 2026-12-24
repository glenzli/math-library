# 第八十五章 Frolov 代数容许格与对偶 Poisson 求积

第79至84章研究周期函数的秩一格点求积与随机采样。对于在单位立方内紧支撑、具有混合光滑性的非周期函数，还可以利用另一种格点结构：不允许非零对偶频率向量的坐标乘积过小，从而在频域排除大片双曲十字区域。本章从一个具体全实不可约整数多项式构造 Frolov 容许格，并证明其格点计数和求积误差的 Poisson 表达式。

## 85.1 代数构造与坐标乘积下界

固定整数 $d\ge2$，构造首一整数多项式

$$
P(X)=\prod_{j=1}^d(X-6j)-2.
$$

除首项外的全部系数都可被2整除，常数项为 $(-6)^d d!-2$，因为 $d\ge2$，可被2整除但不可被4整除。由 Eisenstein 判别法（素数2），$P$ 在 $\mathbb Q$ 上不可约。

它同时有 $d$ 个不同实根。对每个 $j=1,\ldots,d$，在 $6j-1$ 和 $6j+1$ 处，乘积 $\prod_i(X-6i)$ 的第 $j$ 个因子分别为 $-1,1$，其他因子的符号不改变且绝对值至少5，所以端点乘积异号且绝对值至少 $5^{d-1}>2$。减2后仍异号，介值定理在每个不交区间 $(6j-1,6j+1)$ 内给一个实根。次数为 $d$，因此恰为 $d$ 个不同实根 $\xi_1,\ldots,\xi_d$。

构造 Vandermonde 矩阵 $A$，第 $i$ 行为 $(1,\xi_i,\ldots,\xi_i^{d-1})$。因根不同，$A$ 可逆。对非零整数向量 $z=(z_0,\ldots,z_{d-1})$，设 $g(X)=\sum_{\ell=0}^{d-1}z_\ell X^\ell$，则 $(Az)_i=g(\xi_i)$。由于 $P$ 不可约且 $g\ne0$ 的次数小于 $d$，二者无公共根。

乘积 $\prod_i g(\xi_i)$ 是一个非零整数：例如考虑商环 $\mathbb Z[X]/(P)$ 的基 $1,X,\ldots,X^{d-1}$，乘 $g$ 的矩阵 $M_g$ 有整数元素（首一多项式除法不需要除以非单位整数），在复数上通过对所有不同根的评价映射与对角矩阵 $\operatorname{diag}(g(\xi_i))$ 相似。因此其行列式恰等于该乘积且为非零整数。于是

$$
\boxed{\prod_{i=1}^d |(Az)_i|\ge1\qquad(0\ne z\in\mathbb Z^d).}
$$

这就是 Frolov 容许格性质。对 $d=1$，直接取 $A=(1)$ 即有同样性质。这里 $A$ 是随固定维数选定的实矩阵，不声称不同维数有统一条件数。

## 85.2 体积控制格点数

给参数 $N\ge1$，令 $T=N^{1/d}A$。对任意不同的格点 $\omega,\omega'\in T\mathbb Z^d$，

$$
\prod_i|\omega_i-\omega_i'|\ge N .
$$

因此若轴平行盒子的边长为 $L_1,\ldots,L_d$，体积 $V=\prod_iL_i<N$（允许退化盒子），最多包含一个格点。若 $V\ge N$，将第一条边均分为 $M=\lfloor V/N\rfloor+1$ 段，各子盒体积为 $V/M<N$，故每个最多一个点；即使子盒边界重复计数也只影响上界方向。因此

$$
\#(T\mathbb Z^d\cap R)\le1+V/N
$$

对任意有界轴平行盒 $R$ 成立。特别所有格点彼此的最大坐标差至少为 $N^{1/d}$，因为否则差的坐标乘积小于 $N$。这同时给 Euclid 距离的分离界。

另一重要后果是对任何非零格点 $\omega$，$\prod_i|\omega_i|\ge N$，所以没有任何坐标为零，且不存在坐标乘积小于 $N$ 的非零频率。这比普通欧氏最短格向量界更适合支配混合导数范数。

## 85.3 原格求积和实际节点数

定义 $B=T^{-\mathsf T}$，其对应原格的对偶正是 $T\mathbb Z^d$（转置约定如此选定）。对 $f\in C_c^\infty((0,1)^d)$ 延拓为 $\mathbb R^d$ 上零函数，定义

$$
Q_N(f)=|\det B|\sum_{z\in\mathbb Z^d} f(Bz).
$$

此时只有 $Bz\in[0,1]^d$ 的点可能有非零贡献。因为 $B^{-1}=T^{\mathsf T}=N^{1/d}A^{\mathsf T}$，该条件蕴含 $z\in N^{1/d} A^{\mathsf T}[0,1]^d$，右侧包含于边长至多 $C_A N^{1/d}$ 的轴平行盒。因此整数点数至多 $(C_A N^{1/d}+2)^d\le C'_A N$。求积节点数是 $O_d(N)$（矩阵已按维数固定），但不必恰等于 $N$。权重 $|\det B|=1/(N|\det A|)$ 正且相同。

若要满足严格节点预算 $n$，可选足够小的 $N$ 与 $n$ 成比例，例如对 $n\ge C'_A$ 取 $N=n/C'_A$，从而节点数不超过 $n$。这种调节只改变固定维数常数。

## 85.4 Poisson 求和表达式

采用 $\widehat f(\omega)=\int_{\mathbb R^d}f(x)e^{-2\pi i\omega\cdot x}dx$。周期化

$$
H(u)=\sum_{z\in\mathbb Z^d} f(B(z+u))
$$

在 $\mathbb R^d$ 光滑且每个坐标一周期（紧支撑使局部有限）。对整数 $m$，拼接平移单位立方并令 $x=Bv$ 得 Fourier 系数

$$
\begin{aligned}
\widehat H[m]&=\sum_z\int_{[0,1]^d}
 f(B(z+u))e^{-2\pi i m\cdot u}du\\
&=\int_{\mathbb R^d}f(Bv)e^{-2\pi i m\cdot v}dv
=|\det B|^{-1}\widehat f(B^{-\mathsf T}m).
\end{aligned}
$$

因 $H$ 光滑周期，其 Fourier 系数快速衰减（逐坐标分部积分），故 Fourier 级数绝对一致收敛并等于 $H$。在 $u=0$ 代入并使用 $B^{-\mathsf T}=T$，得到

$$
\boxed{Q_N(f)-\int_{\mathbb R^d} f(x)\,dx
=\sum_{0\ne m\in\mathbb Z^d}\widehat f(Tm).}
$$

不同于周期秩一格上的整数频率混叠，此处非周期函数的 Fourier 变换在一个实代数格上采样。下一章利用坐标乘积下界与统一格点采样 Bessel 控制，求混合 Sobolev 范数下的确定性误差上界。

## 习题

<div data-mb-exercise="ch85-ex01">

对 $d=2$ 写出 $P(X)=(X-6)(X-12)-2$ 的具体根，并直接计算 $(Az)_1(Az)_2$，核对其为非零整数（$z\ne0$）。

</div>
<div data-mb-exercise="ch85-ex02">

详细证明一般 $d\ge2$ 时 $P(X)$ 满足素数2的 Eisenstein 条件，并证明所有根均为实且不同。

</div>
<div data-mb-exercise="ch85-ex03">

令 $N=10$、$d=3$。对边长分别为 $(1,2,3)$ 以及 $(2,3,4)$ 的轴平行盒，给出第85.2节保证的格点数上界，说明为何盒子的具体中心无关。

</div>
<div data-mb-exercise="ch85-ex04">

证明原格的求积节点数对参数 $N$ 是 $O(N)$，并给出利用矩阵列绝对值和所表示的具体上界。

</div>
<div data-mb-exercise="ch85-ex05">

若求积节点整体平移 $Bv$，$v\in\mathbb R^d$，证明 Poisson 表达式中的非零频率项乘上 $e^{2\pi i m\cdot v}$，并说明这对绝对误差估计的影响。

</div>

[本章习题解答](SOLUTIONS.md#第八十五章)
