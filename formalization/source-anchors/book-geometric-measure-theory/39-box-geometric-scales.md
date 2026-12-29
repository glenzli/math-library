# #h-cb137f26a0bcf988 等比尺度与盒维数

命题 #h-28fe57e84d3b4eef（等比尺度与幂次判据）：设 $E\subset\mathbb R^d$ 非空有界，$d\ge1$ 为整数。任取 $a>1$，令 $r_n=a^{-n}$，其中 $n=1,2,\ldots$。记 $K_r(E)$ 为 $N_r(E)$ 或 $M_r(E)$，在下述公式中固定一种，则
$$
\underline{\dim}_{\mathrm B}E
=\liminf_{n\to\infty}\frac{\log K_{r_n}(E)}{n\log a},
\qquad
\overline{\dim}_{\mathrm B}E
=\limsup_{n\to\infty}\frac{\log K_{r_n}(E)}{n\log a}.
$$
特别地，若存在 $s\ge0$ 和常数 $0<c_1\le c_2<\infty$，使所有充分大的 $n$ 都满足
$$
c_1 a^{ns}\le K_{r_n}(E)\le c_2 a^{ns},
$$
则 $\dim_{\mathrm B}E=s$。

**证明。** 先取 $K=N$，记 $u_n=\log N_{r_n}(E)/(n\log a)$。当 $r_{n+1}\le r\le r_n$ 时，由覆盖数的单调性和分母的范围，
$$
\frac{n}{n+1}u_n
\le \frac{\log N_r(E)}{\log(1/r)}
\le \frac{n+1}{n}u_{n+1}.
$$
第 4.1 节的覆盖数上界保证 $u_n$ 有界。因此，全尺度的下极限不小于 $\liminf_n u_n$，全尺度的上极限不大于 $\limsup_n u_n$。另一方面，$r_n$ 本身就是可以取的一串尺度，所以反向不等式也成立。这证明了 $K=N$ 时的公式。由命题 4.3，改用 $K=M$ 时，取样比值之差趋于零。

最后，对幂次夹逼取对数，再除以 $n\log a$。所得上下界分别是 $s+\log c_1/(n\log a)$ 和 $s+\log c_2/(n\log a)$，两者都趋于 $s$。

幂次夹逼是计算维数的充分条件，不是说维数存在时一定有这样两个常数。从定义 4.1 直接读出：若盒维数为 $s$，那么对任意 $\eta>0$，只要 $r$ 足够小，就有
$$
r^{-(s-\eta)}\le N_r(E)\le r^{-(s+\eta)}.
$$
这里控制的是指数的误差，而不是 $N_r(E)$ 与 $r^{-s}$ 的比值。
