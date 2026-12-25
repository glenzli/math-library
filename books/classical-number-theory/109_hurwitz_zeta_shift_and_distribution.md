# 第一百零九章　Hurwitz zeta：把倒数和的起点从一挪到任意正数

有理分母序列的奇数部分可以用普通 zeta 值表示，但如果只保留模五余二的正整数，就不能只凭一个奇偶因子完成拆分。每条等差数列给出一个从不同分数开始的倒数和。为了在各种指数上统一处理它们，可以把前两章的周期积分方法应用到有位移的底数；下端点不再是一，这时所有 Bernoulli 多项式的取值都会自然出现。

## 109.1 将求和与积分作同一个位移

固定实数 $a>0$，定义 Hurwitz zeta 函数
$$
 \zeta(s,a)=\sum_{n=0}^\infty(n+a)^{-s},
 \qquad \operatorname{Re}s>1 .
$$
复幂按实对数定义。首项底数 $a$ 为正，其余部分在实部大于一的半平面绝对收敛。$a=1$ 时回到普通 $\zeta(s)$。

对整数 $m\ge1$，沿用周期 Bernoulli 函数 $\widetilde B_m$，设
$$
 I_m(s,a)=\int_0^\infty \widetilde B_m(x)(x+a)^{-s-m}\,\mathrm dx .
$$
其积分绝对收敛且全纯于 $\operatorname{Re}s>1-m$：在零附近 $x+a$ 有正下界，且 $\widetilde B_m$ 有界；在无穷远处使用第 107.1 节的幂函数积分及差商估计即可。

令 $f(x)=(x+a)^{-s}$，先在 $\operatorname{Re}s>1$ 考虑。对每个整数区间 $[n,n+1]$，在内部 $\widetilde B_1(x)=x-n-1/2$，故分部积分给
$$
 \int_n^{n+1}\widetilde B_1(x)f'(x)\,\mathrm dx
 =\frac{f(n+1)+f(n)}{2}-\int_n^{n+1}f(x)\,\mathrm dx.
$$
这里使用的是两个单侧端点值。对 $n=0,\ldots,K-1$ 求和，再令整数 $K\to\infty$，上端 $f(K)$ 趋零，得
$$
 \zeta(s,a)=\frac{a^{1-s}}{s-1}+\frac{a^{-s}}2-sI_1(s,a).
 \tag{109.1}
$$
第一项是从零到无穷的 $f$ 积分，第二项是下端点的半权重。这样位移已完全反映为积分中的 $x+a$ 与端点 $a$。

## 109.2 多项式取值从下端点留下来

像 (107.2) 一样，由 $\widetilde B_{m+1}'=(m+1)\widetilde B_m$ 在单位区间内成立且 $\widetilde B_{m+1}$ 在整数处连续，$I_m$ 逐区间分部积分给
$$
 I_m(s,a)=-\frac{B_{m+1}a^{-s-m}}{m+1}
       +\frac{s+m}{m+1}I_{m+1}(s,a)
 \qquad(\operatorname{Re}s>1-m).
$$
上端点趋零，因为 $(K+a)^{-\operatorname{Re}s-m}\to0$。下端点带来额外的 $a^{-s-m}$。

据此从 (109.1) 归纳（每次代换原末项），在 $\operatorname{Re}s>1-m$ 内有彼此一致的亚纯表示
$$
 \begin{aligned}
 \zeta(s,a)={}&\frac{a^{1-s}}{s-1}+\frac{a^{-s}}2
 +\sum_{j=2}^{m}\frac{B_j}{j!}(s)_{j-1}a^{1-j-s}\\
 &-\frac{(s)_m}{m!}I_m(s,a).
 \end{aligned}
 \tag{109.2}
$$
所以它延拓至整个复平面，唯一极点为一，留数一（因 $a^{1-s}$ 在该点等于一）；这里 $(s)_j$ 用第 107 章的上升乘积。

**定理 109.1（非正整数的值）。** 对任意整数 $r\ge0$ 及实数 $a>0$，
$$
 \zeta(-r,a)=-\frac{B_{r+1}(a)}{r+1}.
 \tag{109.3}
$$

**证明。** 在 (109.2) 取 $m=r+2,s=-r$。因 $(-r)_m=0$，积分余项消失，且有限和中 $j\ge r+2$ 的项也为零。留下
$$
 -\frac{a^{r+1}}{r+1}+\frac{a^r}{2}
 +\frac1{r+1}\sum_{j=2}^{r+1}
       (-1)^{j-1}\binom{r+1}j B_j a^{r+1-j}.
$$
所有奇数阶 $j\ge3$ 的 $B_j$ 为零，偶数阶符号为负；前两项恰对应 $-B_0a^{r+1}/(r+1)$、$-B_1 a^r$（$B_1=-1/2$）。由 (93.3) 这正是 $-B_{r+1}(a)/(r+1)$，包括 $r=0$ 时有限和为空的情形。证毕。

这里和普通 $\zeta$ 的 (107.4) 不冲突：取 $a=1$ 时 $B_{r+1}(1)=B_{r+1}(0)$ 对 $r\ge1$ 成立，但是 $B_1(1)=1/2$ 与 $B_1(0)=-1/2$ 不同，故参数 $s=0$ 处的值仍为 $-1/2$。

## 109.3 等差数列之间的分配

对 $a>0$，在 $\operatorname{Re}s>1$ 的绝对收敛范围内，移去第一项直接得
$$
 \zeta(s,a+1)=\zeta(s,a)-a^{-s}.
 \tag{109.4}
$$
给定正整数 $h$，将所有非负整数按模 $h$ 分组，则
$$
 \begin{aligned}
 \sum_{j=0}^{h-1}\zeta(s,(a+j)/h)
 &=h^s\sum_{j=0}^{h-1}\sum_{n\ge0}(hn+a+j)^{-s}\\
 &=h^s\zeta(s,a).
 \end{aligned}
 \tag{109.5}
$$
两式的左右边都在 $\mathbb C\setminus\{1\}$ 全纯，故由复分析的恒等定理（在连通域上全纯函数若在非空开子集相等，则处处相等）把等式传到整个该域。取 $s=1-n$ 并用 (109.3)，还立即得到整数 $n\ge1$ 的分配公式
$$
 \sum_{j=0}^{h-1}B_n((a+j)/h)=h^{1-n}B_n(a).
$$
例如 $h=2,a=1$ 给 $\zeta(s,1/2)+\zeta(s,1)=2^s\zeta(s,1)$，从而 $\zeta(s,1/2)=(2^s-1)\zeta(s)$，在 $s=-1$ 的值为 $(1/2-1)(-1/12)=1/24$。直接计算 $-B_2(1/2)/2$ 也得到同一个数。

## 习题

<div data-mb-exercise="ch109-ex01">

求 $\zeta(0,a)$ 与 $\zeta(-1,a)$ 的显式多项式。取 $a=1/2$，核对它们与 (109.5) 对奇数倒数和的关系。

</div>

<div data-mb-exercise="ch109-ex02">

在 $s=-2$ 时，用 (109.4) 求 $\zeta(-2,3/2)$ 与 $\zeta(-2,1/2)$ 的差，再用 $B_3$ 的多项式直接核对。

</div>

<div data-mb-exercise="ch109-ex03">

由 (109.5) 在 $s=-1$ 推出 Bernoulli 二次多项式的三分配关系，并在 $a=1,h=3$ 处逐项验算。

</div>

<div data-mb-exercise="ch109-ex04">

给定两个实数 $a,b>0$，说明 $\zeta(s,a)-\zeta(s,b)$ 的延拓是整函数。再证明直接差值级数 $\sum_{n\ge0}[(n+a)^{-s}-(n+b)^{-s}]$ 在 $\operatorname{Re}s>0$ 绝对且局部一致收敛，并与延拓相符。

</div>

<div data-mb-exercise="ch109-ex05">

记 $M_m=\max_{[0,1]}|B_m|$。对 $\sigma=\operatorname{Re}s>1-m$，给出 (109.2) 最后余项在参数 $a>0$ 下的显式绝对值上界；取 $a=1$ 核对与前两章的无位移估计一致。

</div>
