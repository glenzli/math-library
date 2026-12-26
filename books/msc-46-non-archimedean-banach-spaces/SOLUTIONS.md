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

## 第三章　延拓一个泛函需要哪串球有交点

<div data-mb-solution="sol-nonarch-banach-03-01" data-mb-for="nonarch-banach-03-01">

**3.1** 有 $|s_{n+1}-s_n|=|\varpi^{n+1}|=r_n$，且 $r_{n+1}<r_n$，因此 $\overline B(s_{n+1},r_{n+1})\subseteq\overline B(s_n,r_n)$。记 $s=(1-\varpi)^{-1}$。几何级数公式给 $s-s_n=\varpi^{n+1}/(1-\varpi)$，又因 $|1-\varpi|=1$，有 $|s-s_n|=r_n$，故 $s$ 在所有球内。若 $z$ 也在所有球内，则 $|z-s|\leq r_n$ 对每个 $n$ 成立。让 $n\to\infty$，得到 $z=s$，所以交集是单点 $\{s\}$。

</div>

<div data-mb-solution="sol-nonarch-banach-03-02" data-mb-for="nonarch-banach-03-02">

**3.2** 每个线性延拓都写成 $F_c(u,v)=u+cv$，其中 $c\in K$。由强三角不等式，

$$
|F_c(u,v)|\leq\max\{|u|,|c||v|\}
\leq \max\{1,|c|/r\}\,\|(u,v)\|.
$$

测试 $(1,0)$ 与 $(0,1)$ 给出两个相应下界，故 $\|F_c\|=\max\{1,|c|/r\}$。所以恰在 $|c|\leq r$ 时范数为 $1$。在引理 3.3 中用方向 $(0,1)$，约束为 $|c-u|\leq\max\{|u|,r\}$ 对每个 $u\in K$ 成立。取 $u=0$ 得 $|c|\leq r$，该界反过来由强三角不等式满足所有约束。这实半径 $r$ 是否落在 $|K^\times|$ 中并不改变判据。

</div>

<div data-mb-solution="sol-nonarch-banach-03-03" data-mb-for="nonarch-banach-03-03">

**3.3** 若有这类泛函，则 $F(x)\neq0$，所以 $\|x\|=|F(x)|\in|K^\times|$。反过来，取非零 $b\in K$ 使 $|b|=\|x\|$，在一维子空间 $Kx$ 上定义 $f(\alpha x)=\alpha b$。对每个 $\alpha\ne0$，有 $|f(\alpha x)|=\|\alpha x\|$，所以 $\|f\|=1$。由定理 3.4 保范数延拓，且 $|F(x)|=|b|=\|x\|$。

</div>

<div data-mb-solution="sol-nonarch-banach-03-04" data-mb-for="nonarch-banach-03-04">

**3.4** 对 $m\geq n$，有 $|s_m-s_n|\leq r_n$，因此

$$
|u+v s_n|\leq\max\{|u+v s_m|,|v|r_n\}
\leq\max\{N_m(u,v),|v|r_n\}.
$$

令 $m\to\infty$，并用 $N(u,v)\geq\rho|v|$，得到 $|F_n(u,v)|\leq (r_n/\rho)N(u,v)$。对 $m>n$ 测试 $(-s_m,1)$，其范数为 $r_m$，而 $|F_n(-s_m,1)|=|s_n-s_m|=r_n$。令 $m\to\infty$ 得 $\|F_n\|\geq r_n/\rho$，故取等。每个延拓的范数至少是原范数 $1$，而 $\|F_n\|$ 趋于 $1$，故下确界正是 $1$。第 3.4 节的空交集论证说明没有延拓取到它。

</div>

<div data-mb-solution="sol-nonarch-banach-03-05" data-mb-for="nonarch-banach-03-05">

**3.5** $M$ 闭且 $x\notin M$，所以存在以 $x$ 为中心与 $M$ 不交的开球，给出 $d>0$。先在 $M+Kx$ 上规定 $f(m+\alpha x)=\alpha$。表示唯一，故线性。若 $\alpha\ne0$，则

$$
\|m+\alpha x\|=|\alpha|\|x+m/\alpha\|\geq |\alpha|d .
$$

若 $\alpha=0$，读数为零。于是 $\|f\|\leq1/d$。取一列 $m_n\in M$ 使 $\|x-m_n\|\to d$，而 $f(x-m_n)=1$，可知 $\|f\|\geq1/d$。定理 3.4 给同范数的全空间延拓。任意满足 $F|_M=0,F(x)=1$ 的泛函都在 $x-m_n$ 上取值 $1$，所以每个这样的有界泛函范数都至少为 $1/d$。

</div>

## 第四章　删去多少输出坐标才能逼近一个算子

<div data-mb-solution="sol-nonarch-banach-04-01" data-mb-for="nonarch-banach-04-01">

**4.1** 对角矩阵在第 $i$ 行只有第 $i$ 列可能非零，其值为 $\lambda_i$，故定理 4.2 的尾部上确界是 $\sup_{i>N}|\lambda_i|$，距离为 $\limsup_i|\lambda_i|$。给定交替序列的上极限为 $1$，所以距离为 $1$，由定理 4.3 的第一部分也知算子非紧。直接看则 $D_\lambda e_{2j}=e_{2j}$，这些像都是单位球像中两两相距 $1$ 的点，故其闭包不能紧。

</div>

<div data-mb-solution="sol-nonarch-banach-04-02" data-mb-for="nonarch-banach-04-02">

**4.2** 第 $j$ 列只有前 $j$ 项非零，系数的最大绝对值为 $1$，故定理 2.3 给有界 $T$，且 $(Tx)_i=\sum_{j\geq i}x_j$。定义 $D$ 为 $(Dy)_i=y_i-y_{i+1}$，则它把 $c_0(K)$ 送回 $c_0(K)$，且 $\|D\|\leq1$。对每个 $i$，相邻尾和之差满足 $(DTx)_i=x_i$。反向逐项相消给

$$
(TDy)_i=\lim_{n\to\infty}\sum_{j=i}^n(y_j-y_{j+1})=y_i,
$$

因为 $y_{n+1}\to0$。所以 $D$ 为有界逆。对每个 $N$，可取 $i=j=N+1$，相应条目等于 $1$，故矩阵尾部上确界恒为 $1$，所求距离为 $1$。

</div>

<div data-mb-solution="sol-nonarch-banach-04-03" data-mb-for="nonarch-banach-04-03">

**4.3** $T$ 的第 $(i,j)$ 个系数是 $\varpi^i$。因此 $T-P_NT$ 只有第 $N$ 行以后的非零条目，最大绝对值为 $\rho^{N+1}$。$T-TP_N$ 只有第 $N$ 列以后的非零条目，而其第一行越过第 $N$ 列以后仍恒为 $\varpi$，所以范数为 $\rho$。前一个范数趋于零，后一个与 $N$ 无关。

</div>

<div data-mb-solution="sol-nonarch-banach-04-04" data-mb-for="nonarch-banach-04-04">

**4.4** 两个有限秩算子之和的像包含在两个有限维像的和中，标量倍数也有限秩。若 $F$ 有限秩、$A$ 有界，则 $AF$ 的像包含在 $A(\operatorname{im}F)$，而 $FA$ 的像包含在 $\operatorname{im}F$，故两者仍有限秩。设 $F_n\to T$、$G_n\to S$ 于算子范数，且 $F_n,G_n$ 有限秩。基本算子范数估计给 $F_n+G_n\to T+S$、$\lambda F_n\to\lambda T$，并由 $\|A(F_n-T)\|,\|(F_n-T)A\|\leq\|A\|\|F_n-T\|$ 得 $AF_n\to AT$ 和 $F_n A\to TA$。因此所述算子类在这些操作下封闭。它是有限秩集合的范数闭包，所以也拓扑闭。

</div>

<div data-mb-solution="sol-nonarch-banach-04-05" data-mb-for="nonarch-banach-04-05">

**4.5** 平移后可考虑 $\overline B(0,r)$。半径为零时是单点。半径为正时，由 $|\varpi|=\rho$ 和离散值群，可以选整数 $N$ 使球中的级数只含 $N$ 及以上的幂。从球中任意序列出发，第 $N$ 个系数只有有限种可能，取一个该系数固定的无穷子列。再逐级对 $N+1,N+2,\ldots$ 的系数操作，取对角子列，便使每个有限段的系数最终同时稳定。这个子列于绝对值度量下是 Cauchy 列，由完备性收敛，极限仍在闭球内。闭球在度量下序列紧，故紧。定理 4.3 于是把带权右移的紧性等价于有限秩范数逼近，而第 4.2 节的距离公式给出相应条件正是 $|w_j|\to0$。

</div>
