# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**解答 1.1。** 写 $\sigma=\operatorname{Re}s$。项的绝对值为 $n^{2-\sigma}$，所以绝对收敛恰在 $\sigma>3$。在这个区域，积分比较给
$$
\left|\sum_{n>N} n^{2-s}\right|
\le \int_N^\infty x^{2-\sigma}\,\mathrm dx
=\frac{N^{3-\sigma}}{\sigma-3}.
$$
若 $\sigma\ge3+\delta$，因 $N\ge1$，右边至多为 $N^{-\delta}/\delta$，是所求一致误差界。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**解答 1.2。** $\zeta(s-1)=\sum_{n\ge1}n\,n^{-s}$ 和 $\zeta(s)=\sum_{n\ge1}n^{-s}$ 在所给区域都绝对收敛。由 (1.1)，
$$
\zeta(s-1)\zeta(s)=\sum_{n\ge1}\left(\sum_{d\mid n}d\right)n^{-s}.
$$
$12$ 的正因子为 $1,2,3,4,6,12$，所以 $12^{-s}$ 的系数为 $28$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**解答 1.3。** $n>1$ 时，$\sum_{d\mid n}\mu(d)=0$，因为只有由不同素因子选成的平方自由因子有贡献，展开后等于每个不同素因子贡献一个 $1-1$ 的乘积。$n=1$ 时因子和为 $1$。又因为 $|\mu(n)|\le1$，对应的 Dirichlet 级数在 $\operatorname{Re}s>1$ 绝对收敛。由卷积公式，
$$
\zeta(s)\sum_{n\ge1}\mu(n)n^{-s}
=\sum_{n\ge1}\left(\sum_{d\mid n}\mu(d)\right)n^{-s}=1.
$$
从而该级数是 $\zeta(s)$ 的倒数。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**解答 1.4。** 去掉 $2$ 的因子相当于乘以 $1-2^{-s}$。对绝对收敛的级数分开奇偶项，偶项和为 $\sum_{m\ge1}(2m)^{-s}=2^{-s}\zeta(s)$，所以
$$
\prod_{p\ne2}(1-p^{-s})^{-1}
=(1-2^{-s})\zeta(s)
=\sum_{\substack{n\ge1\\n\text{ 为奇数}}} n^{-s}.
$$
由 $\operatorname{Re}s>1$ 得 $|2^{-s}|<1$，故 $1-2^{-s}\ne0$，而 $\zeta(s)\ne0$ 由定理 1.3 得出。所以这个乘积也非零。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**解答 1.5。** 若 $\sigma\ge2$，有 $\zeta(\sigma)-1\le\sum_{n=2}^\infty n^{-2}\le\int_1^\infty x^{-2}\,\mathrm dx=1$，所以定理 1.3 给 $|\zeta(s)|\ge e^{-1}$。式 (1.4) 的误差界此时至多为 $Y^{-1}$。在 $s=2,Y=3$，乘积是
$$
(1-1/4)^{-1}(1-1/9)^{-1}=\frac43\cdot\frac98=\frac32.
$$

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**解答 2.1。** 有限和与校正项之和为 $1+1/4+1/2=7/4$。尾项从这个和中减去
$$
2\int_2^\infty\{x\}x^{-3}\,\mathrm dx .
$$
小数部几乎处处严格介于 $0$ 与 $1$，所以该尾项严格介于 $0$ 与 $2\int_2^\infty x^{-3}\,\mathrm dx=1/4$ 之间。因而 $3/2<\zeta(2)<7/4$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**解答 2.2。** 有限和为 $1+1/\sqrt2+1/\sqrt3+1/2$，校正项为 $4^{1-1/2}/(1/2-1)=-4$。令
$$
B=-\frac52+\frac1{\sqrt2}+\frac1{\sqrt3}.
$$
则 $\zeta(1/2)=B-\tfrac12\int_4^\infty\{x\}x^{-3/2}\,\mathrm dx$。减去的积分项为正，且小于 $\tfrac12\int_4^\infty x^{-3/2}\,\mathrm dx=1/2$，因此 $B-1/2<\zeta(1/2)<B$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**解答 2.3。** $H_4=1+1/2+1/3+1/4=25/12$。由例 2.2，$\gamma$ 等于 $25/12-\log4$ 减去 $\int_4^\infty\{x\}x^{-2}\,\mathrm dx$。后者严格介于 $0$ 与 $1/4$ 之间。所以两界可取
$$
\frac{11}{6}-\log 4<\gamma<\frac{25}{12}-\log 4.
$$

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**解答 2.4。** 定理 2.2 给出 $G(s)=1-sI(s)$。在 $s=1$ 求导，再用 (2.5)，得
$$
G'(1)=-I(1)-I'(1)
=\int_1^\infty\{x\}(\log x-1)x^{-2}\,\mathrm dx.
$$
因为 $|\{x\}(\log x-1)|\le \log x+1$，这个积分绝对收敛。分部积分给 $\int_1^\infty x^{-2}\log x\,\mathrm dx=1$，加上 $\int_1^\infty x^{-2}\,\mathrm dx=1$ 得 $|G'(1)|\le2$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**解答 2.5。** 对交错系数，$A(x)$ 只取 $0,1$。在式 (2.1) 取 $f(x)=x^{-s}$，部分和为 $A(N)N^{-s}+s\int_1^N A(x)x^{-s-1}\,\mathrm dx$。若 $\sigma=\operatorname{Re}s>0$，首项趋于零，积分绝对收敛。对任一紧集 $K\subseteq\{\sigma>0\}$，取 $\delta=\min_{s\in K}\operatorname{Re}s>0$，首项至多为 $N^{-\delta}$，积分的余项至多为 $(\max_{s\in K}|s|)N^{-\delta}/\delta$，所以收敛局部一致。和函数 $\eta(s)$ 因此在 $s=1$ 连续。

对实 $s>1$，绝对收敛允许分开奇、偶项，给出 $\eta(s)=\zeta(s)-2\cdot 2^{-s}\zeta(s)=(1-2^{1-s})\zeta(s)$。因 $(s-1)\zeta(s)\to1$，且
$$
\frac{1-2^{1-s}}{s-1}
=\frac{1-\exp(-(s-1)\log2)}{s-1}\longrightarrow\log2,
$$
可由 $\eta$ 在 $1$ 处的连续性得到 $\eta(1)=\log2$，即交错调和级数的和。

</div>
