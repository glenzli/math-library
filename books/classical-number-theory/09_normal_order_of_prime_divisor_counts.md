# 第九章　通常一个整数含有多少个不同的素因子

从一到一千随机取一个整数，它可能是素数，也可能同时被好几个小素数整除。平均数能说明大致有几个，但也可能让少量因子特别多的整数掩盖了多数的情况。这里把每个素数是否出现当成一个零一量，直接算出这些量的均方。真正有用的是一个截断：大于平方根的不同素因子最多一个，小素数两两同时出现的频率则可用一次取整准确估计。

## 9.1 平均数是从倍数表里数出来的

对正整数 $n$，记 $\omega(n)=\#\{p:p\mid n\}$，只数不同素数；记 $\Omega(n)=\sum_p v_p(n)$，把重复也数进去。约定两者在 $n=1$ 都是零。例如 $72=2^3 3^2$，所以 $\omega(72)=2$，$\Omega(72)=5$。

令 $U_N$ 均匀取遍 $1,\ldots,N$，并写 $I_p=\mathbf1_{\{p\mid U_N\}}$。下文取 $N\ge3$，令 $L_N=\log\log N$。练习 8.5 已给出
$$
\sum_{p\le y}\frac1p=\log\log y+M+O(1/\log y)\qquad(y\ge2),
$$
其中 $M$ 为固定常数。对每个素数，$\mathbb E I_p=\lfloor N/p\rfloor/N$。交换有限求和顺序，得到
$$
\mathbb E\omega(U_N)=\sum_{p\le N}\frac{\lfloor N/p\rfloor}{N}
 =L_N+M+O(1/\log N).
\tag{9.1}
$$
最后一步中，所有取整误差至多 $\pi(N)/N$，而第八章的切比雪夫上界给出 $\pi(N)=O(N/\log N)$。此处不需要素数定理。

## 9.2 截去平方根以上的素因子

**定理 9.1（正常量级）。** 随 $N\to\infty$，
$$
\mathbb E\bigl(\omega(U_N)-L_N\bigr)^2
 =L_N+O(\sqrt{L_N}).
\tag{9.2}
$$
特别地，对任意固定 $\varepsilon>0$，满足 $|\omega(n)-L_N|>\varepsilon L_N$ 的 $1\le n\le N$ 所占比例为 $O_\varepsilon(1/L_N)$。

**证明。** 对充分大的 $N$，取 $y=\sqrt N$，令 $S=\sum_{p\le y}I_p$、$\mu=\sum_{p\le y}1/p$。若有两个不同素数都大于 $y$ 且整除同一个正整数，它们的乘积大于 $N$，不可能。所以 $0\le\omega(U_N)-S\le1$。又因 $\log\log y=L_N-\log 2$，有 $\mu=L_N+O(1)$。

令 $q_p=1/p$。用 $I_p^2=I_p$ 与一次取整，
$$
\mathbb E(I_p-q_p)^2=q_p(1-q_p)+O(1/N).
$$
当 $p\ne q$ 时，$I_pI_q$ 正是 $pq$ 的倍数指示量，因此 $\mathbb E I_pI_q=\lfloor N/(pq)\rfloor/N$。把它与两个一次期望代入，主项 $1/(pq)$ 消掉，得到 $\mathbb E[(I_p-q_p)(I_q-q_q)]=O(1/N)$，其中常数与素数无关。故
$$
\mathbb E(S-\mu)^2
 =\sum_{p\le y}q_p(1-q_p)+O(\pi(y)^2/N)
 =L_N+O(1).
$$
这里 $\pi(y)\le y$ 足以控制成对取整误差，而 $\sum_p q_p^2$ 收敛。最后，将 $\omega(U_N)-L_N$ 写成 $S-\mu$ 加一个一致有界的余项；展开平方，用 Cauchy–Schwarz 估计交叉项为 $O(\sqrt{L_N})$，即得 (9.2)。在偏差事件上平方至少为 $\varepsilon^2 L_N^2$，将 (9.2) 除以这个下界即可。$\square$

这里控制的是从整个区间内均匀抽取的频率，并不逐个约束整数。也可把中心由 $\log\log N$ 换成每个整数自己的 $\log\log n$：先丢掉至多 $\sqrt N$ 个小整数，对 $\sqrt N\le n\le N$，两者只差至多 $\log2$，比例趋于 $1$。所以对每个固定 $\varepsilon>0$，偏离 $\log\log n$ 超过其 $\varepsilon$ 倍的整数占比趋零，这正是说 $\log\log n$ 是 $\omega(n)$ 的正常量级。比如素数总是只有一个不同素因子；这和素数在越来越长的区间内所占比例趋零并不矛盾。

## 9.3 重复素因子让计数增加多少

**命题 9.2。** 令 $D_N=\Omega(U_N)-\omega(U_N)$，则 $\mathbb E D_N\le1$、$\mathbb E D_N^2\le7$，对所有 $N\ge1$ 都成立。因此 (9.2) 及其偏差比例结论对 $\Omega$ 同样成立。

**证明。** 有 $D_N=\sum_{p,a\ge2}\mathbf1_{\{p^a\mid U_N\}}$，因为指数为 $b$ 的素因子恰多计 $b-1$ 次（若 $b=0$ 则不计）。取整上界给
$$
\mathbb E D_N\le\sum_p\sum_{a\ge2}p^{-a}
 =\sum_p\frac1{p(p-1)}
 \le\sum_{m=2}^\infty\frac1{m(m-1)}=1.
$$
平方后，不同素数的两项同现，正好要求两个素幂的乘积整除 $U_N$，所以这一部分的期望不超过上式中素幂倒数和的平方，至多为 $1$。同一素数的两项同现则要求较高的那次幂整除。把两个指数按最大值 $j$ 分组，$a,b\ge2$ 以及 $\max(a,b)=j$ 恰有 $(j-1)^2-(j-2)^2=2j-3$ 个有序选择。该部分不超过
$$
\sum_p\sum_{j\ge2}\frac{2j-3}{p^j}
 \le 6\sum_p p^{-2}\le 6.
$$
第一个不等式提出 $p^{-2}$ 并用 $p\ge2$：$\sum_{\ell\ge0}(2\ell+1)2^{-\ell}=6$；第二个用 $\sum_{m\ge2}m^{-2}\le\sum_{m\ge2}1/[m(m-1)]=1$。所以 $\mathbb E D_N^2\le7$。把 $D_N$ 加到 (9.2) 对应的随机量上，用 Cauchy–Schwarz 控制交叉项为 $O(\sqrt{L_N})$，即得所述结论。$\square$

均方显示偏差的自然尺度为 $\sqrt{L_N}$，但没有告诉我们这一级别的波动是什么形状。为看见形状，需要把任意固定次数的乘积都算进去。

## 习题

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 不逐个分解整数，用倍数表分别计算 $\mathbb E\omega(U_{12})$ 与 $\mathbb E\Omega(U_{12})$。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 设 $p\ne q$。计算 $N=10$、$p=2,q=3$ 的 $\operatorname{Cov}(I_p,I_q)$；再证明任意 $N$ 下协方差绝对值至多 $3/N$。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 固定整数 $h\ge2$。证明一个 $1\le n\le N$ 的整数，至多有 $h-1$ 个不同素因子大于 $N^{1/h}$。以 $U_N$ 为取样，求这样的素因子个数的期望极限。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 固定一个素数 $p$，只令 $D_{N,p}=\max(v_p(U_N)-1,0)$。求 $\lim_{N\to\infty}\mathbb E D_{N,p}^2$，写成 $p$ 的有理式。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 固定非负整数 $k$，证明满足 $\omega(n)\le k$ 的整数在 $1,\ldots,N$ 中所占比例趋于零，并给出 $O_k(1/L_N)$ 型比例界。相同结论是否对 $\Omega(n)\le k$ 成立？

</div>

[查看本章题解](SOLUTIONS.md#第九章)
