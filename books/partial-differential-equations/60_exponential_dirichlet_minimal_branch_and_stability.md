# 第六十章　同一个参数有多个正解时，最小解支为何首先能验证稳定

前章在一维直接算出了 Bratu 方程的折点。但更一般的区域没有现成的曲线参数式；此时，可以从零出发逐步求解线性 Poisson 方程，在所有非负解中选出一条有序的最小支。为了判断这条支的线性稳定性，无须先算全部谱。取更高参数处的另一个解作比较，两个解之差恰好给线性化算子的一个严格正上解，便能看出最低本征值的符号。

## 60.1　最小解是由上下解之间的迭代选出来的

设 $\Omega\subset\mathbb R^d$ 为有界连通光滑区域。研究正参数的零边界值问题
$$
             -\Delta u=\lambda e^u\quad\text{于 }\Omega,\qquad
             u=0\quad\text{在 }\partial\Omega.
\tag{60.1}
$$
下文的经典解在闭区域有足够正则性作分部积分。正的右端使任何经典解都在内部为正。记 $\lambda_*$ 为至少有一个经典解的正参数集合的上确界。

**命题 60.1（有界的参数区间与最小支）。** $0<\lambda_*<\infty$。对任意 $0<\lambda<\lambda_*$，存在唯一的逐点最小解 $u_\lambda$。它随 $\lambda$ 严格递增（在内部每一点都严格）。

**证明。** 令 $w$ 为零边界的 torsion 解 $-\Delta w=1$，最大值原理给 $w\ge0$。当 $\lambda e^{\|w\|_\infty}\le1$，零是下解而 $w$ 是上解，按[第五十八章](58_semilinear_subsupersolutions_and_monotone_iteration.md)的单调迭代得到解，说明 $\lambda_*>0$。对任何经典解，取 Dirichlet 负 Laplacian 的正第一本征函数 $\phi_1$ 与第一本征值 $\lambda_1$，分部积分得
$$
 \lambda\int_\Omega e^u\phi_1=\lambda_1\int_\Omega u\phi_1
                   \le\frac{\lambda_1}{e}\int_\Omega e^u\phi_1 .
$$
最后用 $s e^{-s}\le1/e$ 对 $s\ge0$。故 $\lambda_*\le\lambda_1/e$。

给定 $\lambda<\lambda_*$，由上确界可选 $\mu>\lambda$ 且在 $\mu$ 有解。该解也是 $\lambda$ 的上解，从 $u_0=0$ 开始逐次解 $-\Delta u_{j+1}=\lambda e^{u_j}$ 得递增有界序列，极限为解。给定任何其它 $\lambda$ 的非负解，最大值原理和归纳表明其在每次迭代之上，故同一个极限是逐点最小解。对于 $0<\lambda<\mu<\lambda_*$，高参数最小解本身也是上解，给 $u_\lambda\le u_\mu$。二者的差有 $-\Delta(u_\mu-u_\lambda)>0$ 且零边界，由强最大值原理知内部严格。$\square$

## 60.2　用高参数解证明线性化的最低本征值为正

令
$$
              L_\lambda=-\Delta-\lambda e^{u_\lambda}
$$
带 Dirichlet 边界。其最低本征值 $\eta_1(\lambda)$ 由二次型的 Rayleigh 商刻画，并有严格正的本征函数，具体可由有界势下的紧性极小化与强最大值原理得到。本章所称稳定性首先是这一线性化二次型的正性，不直接宣称任意大的非线性演化也会回到原解。

**定理 60.2（最小支在端点以前的严格谱稳定）。** 对每个 $0<\lambda<\lambda_*$，有 $\eta_1(\lambda)>0$。

**证明。** 取 $\lambda<\mu<\lambda_*$，令 $w=u_\mu-u_\lambda>0$。指数凸性给
$$
 L_\lambda w=(\mu-\lambda)e^{u_\mu}
      +\lambda\big(e^{u_\mu}-e^{u_\lambda}-e^{u_\lambda}w\big)
       \ \ge\ (\mu-\lambda)e^{u_\mu}>0 .
$$
与 $L_\lambda$ 的正第一本征函数 $\psi_\lambda$ 配对并分部积分。两个函数边界同为零，故
$$
 \eta_1(\lambda)\int_\Omega w\psi_\lambda
       =\int_\Omega (L_\lambda w)\psi_\lambda>0 .
$$
左侧积分因子为正，因此 $\eta_1(\lambda)>0$。$\square$

## 60.3　若端点仍是有界解，严格余量必然消失

**命题 60.3（有界端点的零最低本征值）。** 若 $\sup_{\lambda<\lambda_*}\|u_\lambda\|_\infty<\infty$，则单调极限 $u_*$ 是参数 $\lambda_*$ 的经典解，且 $-\Delta-\lambda_* e^{u_*}$ 的第一本征值为零。

**证明。** 利用右端在 $L^\infty$ 中的一致界，Dirichlet 的 $W^{2,p}$ 估计（取 $p>d$）给 $u_\lambda$ 在闭区域的统一 $C^{1,\gamma}$ 控制；再用 Schauder 估计及紧性，在较小的 Hölder 指数中可取收敛至经典解的子列。由单调性，所有这样的极限都是同一 $u_*$。稳定二次型的不等式对任意固定测试函数传到极限，所以最低本征值非负。

若最低本征值严格正，则零不在该线性化的 Dirichlet 谱中，由椭圆 Fredholm 备择，它在适当的零边界 Hölder 空间与右端空间之间可逆。将 $-\Delta u-\lambda e^u=0$ 在 $(u_*,\lambda_*)$ 处用隐函数定理，就得到略大于 $\lambda_*$ 的经典解，与定义矛盾。于是最低本征值恰为零。$\square$

这里的有界条件不可省略来推出经典性。单调极限本身不会保证在全区域强范数内收敛，下一章给出可以明确写出奇异端点的情形。

## 习题

<div data-mb-exercise="ch60-ex01">

**60.1　球内可写出的存在性下界。** 设 $\Omega$ 是半径 $R$ 的球。用 $w(x)=(R^2-|x|^2)/(2d)$，对上解 $c w$ 优化可保证存在的参数下界。

</div>

<div data-mb-exercise="ch60-ex02">

**60.2　同一个参数上界可以用 Jensen 得到。** 归一化 $\int_\Omega\phi_1=1$，令 $m=\int_\Omega u\phi_1$，用 Jensen 证明 $\lambda\le\lambda_1/e$。

</div>

<div data-mb-exercise="ch60-ex03">

**60.3　较高参数的非最小解也能作上解。** 若 $\mu>\lambda$ 处已知任意经典解 $v$，证明 $\lambda$ 的逐次迭代始终不超过 $v$，并说明最小解为何不依赖这个上解的选取。

</div>

<div data-mb-exercise="ch60-ex04">

**60.4　稳定证书可否保留一个数值下界？** 给定 $\lambda<\mu<\lambda_*$ 和正第一本征函数 $\psi_\lambda$，由证明写出一个显式的 $\eta_1(\lambda)$ 下界，讨论它需要哪些读数。

</div>

<div data-mb-exercise="ch60-ex05">

**60.5　单调极限没有自己长出一致上界。** 在单位球上构造一列连续零边界的非负函数，逐点非减、在每个非零半径处都有有限极限，但最大值趋于无穷。说明这个例子为何只是展示命题 60.3 的假设不能靠一般单调性代替。

</div>

[查看本章题解](SOLUTIONS.md#第六十章)
