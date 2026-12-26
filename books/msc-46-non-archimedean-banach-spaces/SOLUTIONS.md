# 习题解答

## 第一章　只用最大一项控制级数的尾部

<div data-mb-solution="sol-nonarch-banach-01-01" data-mb-for="nonarch-banach-01-01">

**1.1** 设严格最大项为 $x_j$。当 $m=1$ 时结论直接成立。否则其余向量之和 $y$ 的范数不超过其余项范数的最大值，故 $\|y\|<\|x_j\|$。由强三角不等式，$\|x_j+y\|\leq\|x_j\|$。再写 $x_j=(x_j+y)-y$，得 $\|x_j\|\leq\max\{\|x_j+y\|,\|y\|\}$，从而必须取等。在非零空间中取任意 $x\neq0$，令两项为 $x$ 和 $-x$，它们的范数相同，和的范数为零。

</div>

<div data-mb-solution="sol-nonarch-banach-01-02" data-mb-for="nonarch-banach-01-02">

**1.2** 两因子的最低幂分别是 $-2$ 和 $3$，两最低系数都为 $1$。乘积的最低幂因而是 $1$，对应绝对值 $\rho$。级数 $\sum_{j=0}^\infty\varpi^{2j}$ 的项趋于零，故收敛。将前 $N+1$ 项乘以 $1-\varpi^2$ 得 $1-\varpi^{2N+2}$。令 $N$ 趋于无穷，可知和等于 $(1-\varpi^2)^{-1}$，且截断误差恰为

$$
\frac{\varpi^{2N+2}}{1-\varpi^2}.
$$

由于 $|\varpi^2|=\rho^2<1$，有 $|1-\varpi^2|=1$，所以误差绝对值为 $\rho^{2N+2}$。

</div>

<div data-mb-solution="sol-nonarch-banach-01-03" data-mb-for="nonarch-banach-01-03">

**1.3** 令 $\rho=|\varpi|$。第 $n$ 项的范数至多 $\max\{\rho^n,\rho^{2n}\}=\rho^n$。因此级数在 $c_0(K)$ 中收敛。坐标读数连续，因为 $|x_j|\leq\|x\|_\infty$，故可逐坐标求和。第一个坐标等于 $\sum_{n\geq1}\varpi^n+\varpi^2=\varpi/(1-\varpi)+\varpi^2$，绝对值为 $\rho$，因为两项绝对值分别为 $\rho,\rho^2$。第 $j\geq2$ 个坐标等于 $\varpi^{2j}$，绝对值不超过 $\rho^4<\rho$。所以和的最大范数为 $\rho$。定理 1.3 也给出任意重排都保持这个向量和。

</div>

<div data-mb-solution="sol-nonarch-banach-01-04" data-mb-for="nonarch-banach-01-04">

**1.4** 定义 $U:X\to c_0(K)$ 为 $(Ux)_n=\varpi^{-n}x_n$。其坐标的绝对值为 $\rho^{-n}|x_n|$，故由定义趋于零，且 $\|Ux\|_\infty=\|x\|_X$。线性逐坐标成立。对任意 $y\in c_0(K)$，令 $x_n=\varpi^n y_n$，便有 $x\in X$ 且 $Ux=y$，所以 $U$ 为满射等距。若 $(x^{(m)})$ 在 $X$ 为 Cauchy 列，$(Ux^{(m)})$ 在 $c_0(K)$ 有极限 $y$，则 $U^{-1}y$ 是原列的极限。这证明 $X$ 完备。取 $x_n=\varpi^n$，它属于 $c_0(K)$，而 $\rho^{-n}|x_n|=1$，故不属于 $X$。

</div>

<div data-mb-solution="sol-nonarch-banach-01-05" data-mb-for="nonarch-banach-01-05">

**1.5** 对任意 $y\in c_0(K)$，逐坐标有 $|x_n|\leq\max\{\|x-y\|_\infty,|y_n|\}$，取上极限得 $\limsup_n |x_n|\leq\|x-y\|_\infty$。另一方面，有限截断 $P_Nx$ 属于 $c_0(K)$，距原序列为 $\sup_{n>N}|x_n|$。让 $N$ 趋于无穷，后者趋于 $\limsup_n |x_n|$，达到所求下确界。对常值序列，上极限为 $1$，故距离为 $1$。

</div>

## 第二章　用一列测量或一张矩阵处理无穷坐标

<div data-mb-solution="sol-nonarch-banach-02-01" data-mb-for="nonarch-banach-02-01">

**2.1** $a_jx_j=(-1)^{2j}\varpi^j=\varpi^j$，故 $F_a(x)=\varpi/(1-\varpi)$。所有 $|a_j|=1$，所以定理 2.2 给 $\|F_a\|=1$。只留前 $N$ 个系数得到的泛函与原泛函之差，对应系数列在前 $N$ 项为零，之后与 $a_j$ 相等。该系数列的最大范数为 $1$，所以两个泛函的算子范数距离也是 $1$。

</div>

<div data-mb-solution="sol-nonarch-banach-02-02" data-mb-for="nonarch-banach-02-02">

**2.2** 第 $j$ 列只有第 $j+1$ 行可能非零，其值为 $w_j$，故每列属于 $c_0(K)$，矩阵系数也一致有界。定理 2.3 于是给有界算子 $S$。反复作用于单位向量可得

$$
S^ne_j=\left(\prod_{r=0}^{n-1}w_{j+r}\right)e_{j+n},\qquad
\|S^n\|=\sup_{j\geq1}\prod_{r=0}^{n-1}|w_{j+r}|.
$$

这里第二个等号由 $S^n$ 矩阵的系数上确界公式得到。若 $w_j=\varpi^j$，第 $j$ 列的非零系数绝对值为 $\rho^{nj+n(n-1)/2}$，其最大值在 $j=1$ 处取得，故 $\|S^n\|=\rho^{n(n+1)/2}$。

</div>

<div data-mb-solution="sol-nonarch-banach-02-03" data-mb-for="nonarch-banach-02-03">

**2.3** 因为 $T e_j=a_j u$，所以第 $(i,j)$ 条目为 $u_i a_j$。其绝对值的上确界为 $\|u\|_\infty\|a\|_\infty$，故由定理 2.3 得同样的算子范数。把 $T$ 换成 $T-P_N T$ 就是把 $u$ 换成 $u-P_Nu$，因此

$$
\|T-P_N T\|=\|u-P_Nu\|_\infty\,\|a\|_\infty .
$$

若 $u=0$ 或 $a=0$，则像为零空间。反之取一个 $a_j\ne0$，对任意 $\lambda\in K$ 有 $T((\lambda/a_j)e_j)=\lambda u$。由于像总包含在 $Ku$，它在此情形下恰为一维空间 $Ku$。

</div>

<div data-mb-solution="sol-nonarch-banach-02-04" data-mb-for="nonarch-banach-02-04">

**2.4** 复合算子有界，因为 $\|ABx\|_\infty\leq\|A\|\|B\|\|x\|_\infty$。其第 $j$ 列为 $A(B e_j)$。将 $A$ 的行公式应用到 $B e_j=(b_{kj})_{k\geq1}$，得第 $i$ 个坐标为 $\sum_{k=1}^\infty a_{ik}b_{kj}$。由 $A$ 的系数一致有界和 $B e_j\in c_0(K)$，级数项的绝对值趋于零，所以求和合法。对左右移，逐坐标有 $LRx=x$，而 $RLx=(0,x_2,x_3,\ldots)$，故 $LR=I$、$RL=I-P_1$。

</div>

<div data-mb-solution="sol-nonarch-banach-02-05" data-mb-for="nonarch-banach-02-05">

**2.5** 从给定的有界算子 $T$ 取 $y_j=T e_j$，则 $\sup_j\|y_j\|\leq\|T\|$，且连续性和坐标展开给 $Tx=\lim_N\sum_{j=1}^N x_j y_j$。反过来，若 $M=\sup_j\|y_j\|<\infty$，对任意 $x\in c_0(K)$，有 $\|x_jy_j\|\leq M|x_j|\to0$。因此级数 $\sum_j x_jy_j$ 在 $Y$ 收敛，可据此定义 $Tx$。有限和的线性与范数估计保留到极限，知 $T$ 线性且 $\|T\|\leq M$。对每个 $e_j$ 代入得到 $T e_j=y_j$，给 $\|T\|\geq M$。这两个过程互逆，且算子范数等于 $\sup_j\|y_j\|$。

</div>
