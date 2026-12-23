# 第十二章　换掉区间两端的权，正交多项式会怎样变

Legendre 多项式在 $[-1,1]$ 上对均匀权正交。若靠近左端和右端的读数要按不同的幂加权，原来的多项式就不再适用。构造新的正交族，不必先解一条更陌生的递推：在权函数的两端各多放入 $n$ 个零，再求 $n$ 次导数。积分时这些导数可以逐个转移给另一个多项式，端点消失的阶数刚好保证不留下边界项。

## 12.1 Rodrigues 公式与实际的次数

设实数 $\alpha,\beta>-1$，在 $-1<x<1$ 用权
$$
w(x)=(1-x)^\alpha(1+x)^\beta,\qquad
w_n(x)=(1-x)^{n+\alpha}(1+x)^{n+\beta}.
$$
Jacobi 多项式按这一约定定义为
$$
P_n^{(\alpha,\beta)}(x)
 =\frac{(-1)^n}{2^n n!}\,w(x)^{-1}\frac{\mathrm d^n}{\mathrm dx^n}w_n(x).
\tag{12.1}
$$
这里 $\alpha$ 控制右端 $1$ 处的权，$\beta$ 控制左端 $-1$，两者若弄反会交换端点取值。

**命题 12.1。** 式 (12.1) 延伸为 $n$ 次多项式，其首项系数与右端值为
$$
\kappa_n=2^{-n}\binom{2n+\alpha+\beta}{n},
\qquad
P_n^{(\alpha,\beta)}(1)=\binom{n+\alpha}{n}.
\tag{12.2}
$$
其中实上标的二项式系数按下降积除以阶乘定义。

**证明。** 用 Leibniz 公式分配 $n$ 次导数，让 $n-j$ 次落在左因子、$j$ 次落在右因子。提出 $w$ 后，剩下 $(-1)^j(1-x)^j(1+x)^{n-j}$ 的倍数。因此
$$
P_n^{(\alpha,\beta)}(x)=2^{-n}\sum_{j=0}^n
 \binom{n+\alpha}{n-j}\binom{n+\beta}{j}(x-1)^j(x+1)^{n-j}.
\tag{12.3}
$$
在 $x=1$ 只剩 $j=0$，给右端值。取 $x^n$ 的系数，把两个二项式和看成 $(1+u)^{n+\alpha}(1+u)^{n+\beta}$ 的 $u^n$ 系数，得到 (12.2) 中的首项。$n\ge1$ 时下降积的最小因子是 $n+\alpha+\beta+1>0$，所以首项确实不为零；$n=0$ 时多项式为一。$\square$

## 12.2 正交性与范数都是积分分部

**定理 12.2。** 对任意次数小于 $n$ 的多项式 $Q$，有 $\int_{-1}^1 wP_n^{(\alpha,\beta)}Q\,\mathrm dx=0$；并且
$$
h_n:=\int_{-1}^1 w(x)\bigl(P_n^{(\alpha,\beta)}(x)\bigr)^2\,\mathrm dx
=2^{\alpha+\beta+1}\binom{2n+\alpha+\beta}{n}
   B(n+\alpha+1,n+\beta+1).
\tag{12.4}
$$

**证明。** 代入 (12.1)，在截去端点的区间上积分分部 $n$ 次，再令截断趋于端点。对 $0\le j<n$，$w_n^{(j)}$ 在右端的各项所含 $(1-x)$ 的指数至少是 $\alpha+n-j>0$，在左端同理。因此与多项式及其导数相乘的各边界项都消失。剩下
$$
\int_{-1}^1 wP_n^{(\alpha,\beta)}Q\,\mathrm dx
 =\frac1{2^n n!}\int_{-1}^1 w_n Q^{(n)}\,\mathrm dx.
$$
当 $\deg Q<n$ 它为零；当 $Q=P_n$，右边的导数为 $n!\kappa_n$。用 $x=2t-1$ 将剩余积分化成 $2^{2n+\alpha+\beta+1}B(n+\beta+1,n+\alpha+1)$，代入 (12.2) 且交换 Beta 的两个参数，即得范数式。所有积分收敛，因为 $\alpha,\beta>-1$。$\square$

## 12.3 从正交导出微分方程

**命题 12.3。** 这些多项式满足
$$
(1-x^2)P_n''+[\beta-\alpha-(\alpha+\beta+2)x]P_n'
    +n(n+\alpha+\beta+1)P_n=0.
\tag{12.5}
$$
写 $z=(1-x)/2$，则在第十章的归一化下
$$
P_n^{(\alpha,\beta)}(x)=\binom{n+\alpha}{n}\,
 {}_2F_1(-n,n+\alpha+\beta+1;\alpha+1;z).
\tag{12.6}
$$

**证明。** 令 $\mathcal D Q=w^{-1}((1-x^2)w Q')'$。展开便得 (12.5) 中前两项的算子。分部积分显示它在多项式上关于 $w$ 对称，因为 $(1-x^2)w$ 在两端消失：
$$
\int wP\,\mathcal D Q=-\int (1-x^2)w P'Q'=\int w(\mathcal D P)Q.
$$
$\mathcal D$ 不升高多项式次数，所以对 $\deg Q<n$，$\mathcal D P_n$ 与 $Q$ 正交（移到 $Q$ 上用定理 12.2）。因此 $\mathcal D P_n$ 只能是 $P_n$ 的标量倍数：减去合适倍数后，低次余项与自身正交，只能为零。比较 $x^n$ 的系数得到倍数 $-n(n+\alpha+\beta+1)$，即 (12.5)。换元到 $z$ 后，方程为 Gauss 方程，参数为 $a=-n,b=n+\alpha+\beta+1,c=\alpha+1$。因 $c>0$，在零点给定常数项后的幂级数解唯一，且 $a=-n$ 使其终止。用 (12.2) 的常数项即得 (12.6)。$\square$

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 直接求 $P_1^{(\alpha,\beta)}(x)$，并由其零点读出权 $w$ 的均值坐标。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 由 Rodrigues 公式证明 $P_n^{(\alpha,\beta)}(-x)=(-1)^nP_n^{(\beta,\alpha)}(x)$。对称权时，这给出了什么奇偶性？

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 对 $\alpha=1,\beta=0$，算 $P_2$ 和 $h_2$。再直接验证它与常数 $1$ 的加权积分为零。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 对 $n\ge1$，用超几何式证明
$$
\frac{\mathrm d}{\mathrm dx}P_n^{(\alpha,\beta)}
 =\frac{n+\alpha+\beta+1}{2}\,P_{n-1}^{(\alpha+1,\beta+1)}.
$$

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 在 $\alpha=\beta=-1/2,n=0$ 时用 (12.4) 求范数，另作一个实变量代换核对。解释为什么这里不宜机械使用一个可能带零因子的整理过的 Gamma 分母。

</div>

[查看本章题解](SOLUTIONS.md#第十二章)
