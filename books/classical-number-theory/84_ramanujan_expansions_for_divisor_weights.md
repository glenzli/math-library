# 第八十四章　因子权重的 Ramanujan 展开：逐点求和与平均系数

数列 $f(n)=\sum_{d\mid n}1/d$ 在 $n=6$ 处等于二，但这个数列的长期平均并不是二。每个除数 $d$ 只在 $d$ 的倍数处贡献 $1/d$，贡献的频率也是 $1/d$，于是猜想平均值为 $\sum_{d\ge1}1/d^2$。上一章的整除投影把这个猜想推广到所有既约频率；关键是分别控制固定 $n$ 时的级数，以及随平均区间增长出现的新除数。

## 84.1 先完成有限拆分

设 $g:\mathbb Z_{>0}\to\mathbb C$，令
$$
 f(n)=\sum_{d\mid n}g(d),\qquad n\ge1.
$$
这里是有限和。截到 $D\ge1$ 后，$f_D(n)=\sum_{d\le D}g(d)\mathbf 1_{d\mid n}$ 是周期数列。[上一章](83_ramanujan_sums_and_divisibility_projections.md)的 (83.2) 把每个条件 $d\mid n$ 写成 $d^{-1}\sum_{q\mid d}c_q(n)$。代入并交换有限和，
$$
 f_D(n)=\sum_{q\le D}a_{q,D}c_q(n),
 \qquad a_{q,D}=\sum_{\substack{d\le D\\q\mid d}}\frac{g(d)}d.
 \tag{84.1}
$$
这个公式已说明第 $q$ 层只来自 $q$ 的倍数所带的因子权重。要把 $D$ 送到无穷，不能只凭每个 $a_{q,D}$ 有极限就交换两重求和；还要控制它们与 $c_q(n)$ 的乘积。

## 84.2 用固定整数的除数控制绝对收敛

记 $\tau(d)=\sum_{u\mid d}1$，$\sigma(n)=\sum_{u\mid n}u$。由 (83.2) 及 $|\mu(m)|\le1$，
$$
 |c_q(n)|\le\sum_{u\mid\gcd(q,n)}u\le\sigma(n)
 \qquad(n\ge1).
 \tag{84.2}
$$
对固定 $n$，这个上界不随 $q$ 增长。

**定理 84.1（绝对展开）。** 若
$$
 \sum_{d\ge1}\frac{|g(d)|\tau(d)}d<\infty,
 \tag{84.3}
$$
则每个 $n\ge1$ 都有绝对收敛的展开
$$
 f(n)=\sum_{q\ge1} a_q c_q(n),\qquad
 a_q=\sum_{k\ge1}\frac{g(qk)}{qk}.
 \tag{84.4}
$$
若有更强的 $\sum_{d\ge1}|g(d)|<\infty$，则展开还在全部正整数上绝对一致收敛，即 $\sum_{q\ge1}\sup_{n\ge1}|a_qc_q(n)|<\infty$。

**证明。** 因为 $\tau(d)\ge1$，条件 (84.3) 先保证每个系数和绝对收敛。对固定 $n$，
$$
 \sum_{d\ge1}\sum_{q\mid d}\frac{|g(d)|}{d}|c_q(n)|
 \le \sigma(n)\sum_{d\ge1}\frac{|g(d)|\tau(d)}d.
$$
故可绝对重排：按 $d$ 先求和得到 $f(n)$，按 $q$ 先求和得到 (84.4)。若 $\sum_d|g(d)|<\infty$，则由 $\tau(d)\le d$ 可知 (84.3) 成立。再用 $|c_q(n)|\le\varphi(q)$ 和 $\sum_{q\mid d}\varphi(q)=d$ 估计
$$
 \sum_{q\ge1}\sup_{n\ge1}|a_qc_q(n)|
 \le\sum_{d\ge1}\frac{|g(d)|}{d}\sum_{q\mid d}\varphi(q)
 =\sum_{d\ge1}|g(d)|.
$$
这里的欧拉函数恒等式也可由 (83.2) 取 $n=0$，并注意 $c_q(0)=\varphi(q)$ 得到。证毕。

## 84.3 平均数凭另一条尾项估计

即使只知道较弱的 $\sum_{d\ge1}|g(d)|/d<\infty$，每个系数 $a_r$ 依然可用一个长期平均读出。对正整数 $r$，
$$
 \lim_{N\to\infty}\frac1N\sum_{n=1}^{N} f(n)c_r(n)=\varphi(r)a_r .
 \tag{84.5}
$$
这里 $N$ 取正整数；因为 $c_r(n)$ 为实数，无须另写共轭。公式不能由普通的逐点收敛直接推出，它来自下面的两步估计。

第一步固定 $d$。在 $n=dm$ 上展开 $c_r(dm)$。若 $r\mid d$，每项恒为一，故
$$
 \frac1N\sum_{n\le N}\mathbf 1_{d\mid n}c_r(n)
 =\frac{\lfloor N/d\rfloor}{N}\varphi(r)\longrightarrow \frac{\varphi(r)}d.
$$
若 $r\nmid d$，则对每个 $\gcd(a,r)=1$，公比 $e(ad/r)\ne1$，从 $m=1$ 到 $\lfloor N/d\rfloor$ 的指数和被 $2/|1-e(ad/r)|$ 一致控制。对有限多个 $a$ 求和再除以 $N$，极限为零。包括 $r=1$ 的情形，因为一整除每个 $d$，它只会进入第一支。

第二步把 $d$ 送到无穷。对所有 $N\ge1$，
$$
 \left|\frac1N\sum_{n\le N}(f(n)-f_D(n))c_r(n)\right|
 \le \varphi(r)\sum_{d>D}\frac{|g(d)|}{d}.
$$
这是因为 $d$ 的倍数占比最多为 $1/d$。右端随 $D$ 增大趋零，且与 $N$ 无关。对 $f_D$ 可取有限和的极限，得 $\varphi(r)a_{r,D}$；再令 $D\to\infty$ 便证明 (84.5)。特别地，对 $r=1$ 读出普通算术平均 $a_1$。

## 84.4 负幂除数和的系数

设 $s>0$ 为实数，取 $g(d)=d^{-s}$，所得数列记为 $\sigma_{-s}(n)$。对实数 $t>1$，记 $\zeta(t)=\sum_{d\ge1}d^{-t}$。用 $\tau(d)$ 数分解 $d=uv$ 的有序正整数对，非负项重排给出
$$
 \sum_{d\ge1}\frac{\tau(d)}{d^{1+s}}
 =\sum_{u,v\ge1}\frac{1}{(uv)^{1+s}}
 =\zeta(1+s)^2<\infty .
$$
因此 (84.3) 对所有 $s>0$ 成立，且
$$
 \sigma_{-s}(n)=\zeta(1+s)\sum_{q\ge1}\frac{c_q(n)}{q^{1+s}},
 \qquad
 \lim_{N\to\infty}\frac1N\sum_{n\le N}\sigma_{-s}(n)c_r(n)
 =\frac{\varphi(r)\zeta(1+s)}{r^{1+s}}.
 \tag{84.6}
$$
例如 $s=1,n=6$ 时，(84.6) 中除去因子 $\zeta(2)$ 的和等于 $2/\zeta(2)$，因为 $1+1/2+1/3+1/6=2$。但 $r=1$ 读出的长期平均则是 $\zeta(2)$。若想衡量偶数上的偏差，取 $r=2$；此时 $c_2(n)=(-1)^n$，故偶数总和减奇数总和除以 $N$ 的极限为 $\zeta(2)/4$。这两个平均由同一展开给出，却观测的是不同的频率。

## 习题

<div data-mb-exercise="ch84-ex01">

取 $g(1)=1$、$g(2)=2$、$g(6)=-3$，其余 $g(d)=0$。求 $f(n)=\sum_{d\mid n}g(d)$ 的 Ramanujan 展开，并在 $n=1,2,3,6$ 上分别核对展开值与除数和。

</div>

<div data-mb-exercise="ch84-ex02">

在 $n=1$ 处利用 (84.6) 读出 $\sum_{q\ge1}\mu(q)/q^t$ 的值（$t>1$）。再用绝对收敛的乘积及 $\sum_{q\mid m}\mu(q)$ 独立验证。

</div>

<div data-mb-exercise="ch84-ex03">

证明 (84.6) 的展开在全体正整数 $n$ 上一致收敛恰当 $s>1$。对 $0<s\le1$，考虑 $n=M!$，并说明这为什么不与逐点绝对收敛和 (84.5) 矛盾。

</div>

<div data-mb-exercise="ch84-ex04">

设 $f(n)=\mu(n)^2$ 是无平方因子整数的指示函数。利用 $f(n)=\sum_{d^2\mid n}\mu(d)$，证明 (84.3) 对相应的因子权重成立，并求其展开系数 $a_q$。具体比较 $a_1,a_2,a_4,a_8$。

</div>

<div data-mb-exercise="ch84-ex05">

设 $h\ge0$ 是整数，$s>0$。求
$$
 \lim_{N\to\infty}\frac1N\sum_{n=1}^{N}\sigma_{-s}(n+h)c_r(n).
$$
要求按 $n+h$ 的除数来做尾项估计；特别说明平移后单个整除条件的计数上界为什么不再总是 $N/d$，以及如何恢复与 $N$ 无关的尾项控制。

</div>
