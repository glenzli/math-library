# 习题解答

## 第一章　总变化和强平均

<div data-mb-solution="aw-01-unit-step-bound-answer" data-mb-for="aw-01-unit-step-bound">

**1.1** $s_n=0$ 当 $n<m$，$s_n=1$ 当 $n\ge m$。因 $P_n=(n+1)(n+2)/2$，$u_n=0$ 当 $n<m$，随后 $u_n=1-m(m+1)/((n+1)(n+2))$。对 $n\ge m$（包含跳跃开始时），
$$
u_n-u_{n-1}=P_{m-1}\left(\frac1{P_{n-1}}-\frac1{P_n}\right)
=\frac{2m(m+1)}{n(n+1)(n+2)}.
$$
各项非负，此前增量为零，故总变化为 $P_{m-1}(1/P_{m-1}-\lim_n1/P_n)=1$。

</div>

<div data-mb-solution="aw-01-zero-weight-gaps-answer" data-mb-for="aw-01-zero-weight-gaps">

**1.2** 偶子列为零，奇子列无界，所以不通常收敛。但每一项 $p_n s_n$ 都是零，所有 $u_n$ 都是零，绝对带权可和于零。对于任意 $r>0$，每项 $p_n|s_n|^r$ 也是零，故强平均恒为零。一般的零权位置也满足 $p_n(s_n-L)=0$ 且 $P_n(u_n-u_{n-1})=0$，因此定理 1.2 在此位置仍可用，不必除以 $p_n$。

</div>

<div data-mb-solution="aw-01-sparse-bounded-answer" data-mb-for="aw-01-sparse-bounded">

**1.3** 只有 $n=2^j$ 的位置对 $\sum_n\rho_n|s_n|$ 有贡献，每项 $\rho_{2^j}=2/(2^j+2)\le 2^{1-j}$，故这个和有限。第一章的稀疏输入估计给出绝对带权可和于零。对 $N\ge1$，取 $J$ 使 $2^J\le N<2^{J+1}$。任意 $r>0$ 都有 $|s_n|^r=s_n$，强平均分子为
$$
\sum_{j=0}^J(2^j+1)=(2^{J+1}-1)+(J+1)\le3N.
$$
其中 $J+1\le2^J\le N$。而 $P_N\ge N^2/2$，故强平均不超过 $6/N$。原列仍不通常收敛，因为一的子列和零的子列都无穷。

</div>

<div data-mb-solution="aw-01-exponential-weights-answer" data-mb-for="aw-01-exponential-weights">

**1.4** 分子是等比和 $\sum_{k=0}^n(-2)^k=(1-(-2)^{n+1})/3$，分母为 $2^{n+1}-1$，所以
$$
u_n=\frac{1-(-2)^{n+1}}{3(2^{n+1}-1)}.
$$
偶子列趋于 $1/3$，奇子列恒为 $-1/3$。因此通常带权平均不收敛；绝对带权可和会推出平均值收敛，所以这里也不绝对带权可和。

</div>

<div data-mb-solution="aw-01-finite-total-weight-answer" data-mb-for="aw-01-finite-total-weight">

**1.5** 与命题 1.1 的计算相同，只将望远镜和末端改为
$$
\sum_{n\ge k}\frac{p_n}{P_nP_{n-1}}=\frac1{P_{k-1}}-\frac1{P_\infty}.
$$
由非负项换序得到
$$
\sum_{n\ge1}|u_n-u_{n-1}|\le
\sum_{k\ge1}\left(1-\frac{P_{k-1}}{P_\infty}\right)|b_k|.
$$
系数在 $[0,1]$ 内；若 $b_k$ 在 $k\ge1$ 同号，仍为等号。例取 $p_n=2^{-n}$、$s_0=0,\ s_n=1$（$n\ge1$），普通极限是一，但平均分子趋于一、分母趋于二，带权极限为 $1/2$。最初位置在总权重中的非零份额一直保留，所以通常极限不必被保持。

</div>

## 第二章　绝对方法的比较

<div data-mb-solution="aw-02-uniform-comparable-answer" data-mb-for="aw-02-uniform-comparable">

**2.1** $Q_n/P_n=\sum_{k=0}^n (p_k/P_n)(q_k/p_k)$，是落在 $[c,C]$ 的数的凸组合，因此也落在该区间。故正向份额比 $(q_n/p_n)/(Q_n/P_n)$ 落在 $[c/C,C/c]$，反向取倒数，同样不超过 $C/c$。应用定理 2.1，两种方法互相包含并保值。若 $q_n=c p_n$，每个 $\alpha_n=1$、$C_n=0$，所以 $t_{nk}$ 就是单位矩阵，而两种平均在每个时刻已经相同。

</div>

<div data-mb-solution="aw-02-power-weights-answer" data-mb-for="aw-02-power-weights">

**2.2** 对任意 $h>-1$，有 $\sum_{k=1}^{N} k^h\sim N^{h+1}/(h+1)$。具体地，$h\ge0$ 时，单调性把这份和夹在 $\int_0^N x^h\,dx$ 与 $\int_1^{N+1}x^h\,dx$ 之间（$h=0$ 也可直接计算）。当 $-1<h<0$，用递减性得到 $\int_1^{N+1}x^h\,dx\le \sum_{k=1}^{N}k^h\le1+\int_1^N x^h\,dx$；两边仍与 $N^{h+1}/(h+1)$ 等价。于是
$$
\alpha_n=\frac{(n+1)^b}{(n+1)^a}\frac{P_n}{Q_n}
\longrightarrow\frac{b+1}{a+1}.
$$
极限严格为正且有限，每个初始值也严格为正，故它与倒数分别一致有界。由判据，两种绝对方法互相保值包含。

</div>

<div data-mb-solution="aw-02-geometric-arithmetic-answer" data-mb-for="aw-02-geometric-arithmetic">

**2.3** $P_n=2^{n+1}-1,\ Q_n=n+1$，所以 $\alpha_n=(2^{n+1}-1)/(2^n(n+1))$；$\alpha_0=1$，对 $n\ge1$ 有 $0<\alpha_n<2/(n+1)\le1$。故绝对几何权重可和推出绝对算术平均可和，且比较范数为一：每列范数 $\alpha_n+|\alpha_n-1|=1$。反向的份额比为 $1/\alpha_n$，因 $\alpha_n\to0$ 而无界，故不包含。

</div>

<div data-mb-solution="aw-02-single-jump-trajectory-answer" data-mb-for="aw-02-single-jump-trajectory">

**2.4** 由 2.1 节公式，$v_n=0$ 当 $n<k$，$v_k=\alpha_k$，$n>k$ 时 $v_n=1+C_k/Q_n$，趋于一。若 $\alpha_k<1$，$C_k<0$，所以 $v_k$ 后的轨迹从下方单调增加到一；正跳 $\alpha_k$ 加上后续移动 $1-\alpha_k$，总变化是一。若 $\alpha_k>1$，$C_k>0$，轨迹先越过一，再从上方单调回落，故总变化为 $\alpha_k+(\alpha_k-1)=2\alpha_k-1$。若 $\alpha_k=1$，第一次跳到一后即不动。统一写成 $\alpha_k+|\alpha_k-1|$。

</div>

<div data-mb-solution="aw-02-two-geometric-weights-answer" data-mb-for="aw-02-two-geometric-weights">

**2.5** 底数为 $r$ 的第 $n$ 个当期份额等于
$$
\frac{r^n}{P_n}=\frac1{\sum_{j=0}^n r^{-j}}\longrightarrow 1-\frac1r .
$$
底数 $s$ 的份额同样趋于 $1-1/s$。令 $p$ 对应 $r$，$q$ 对应 $s$，则 $\alpha_n\to r(s-1)/(s(r-1))\in(0,\infty)$，所以份额比及其倒数一致有界，两种绝对方法等价。对每个 $n\ge1$，份额随底数严格增加（分母中的每个非零指数项严格减少）。因此若 $s<r$，从 $r$ 变到 $s$ 的份额比都不大于一，包括第零时刻为一，从而范数为一；若 $r<s$，则从 $s$ 变到 $r$ 的方向范数为一。

</div>
