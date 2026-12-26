# 第一章　用正项级数计算靠近原点的一段积分

如果想知道 Gamma 积分有多少质量落在 $[0,x]$，可以直接积分这一段，也可以把总量减去余下的积分。当 $x$ 很小时，后一种方式要从两个接近的数中取差。把积分变量缩放到 $[0,1]$，再把指数函数换一种展开，就会得到逐项为正的公式。每加一项，积分近似向上移动多少、余下还可能移动多少，都可以用明确的不等式来读。

## 1.1 从 Gamma 积分截取一段

对 $a>0$、$x\ge0$，定义

$$
\Gamma(a)=\int_0^\infty t^{a-1}e^{-t}\,dt,\qquad
\gamma(a,x)=\int_0^x t^{a-1}e^{-t}\,dt,\qquad
\Gamma(a,x)=\int_x^\infty t^{a-1}e^{-t}\,dt.
$$

它们分别是完整 Gamma 积分、下不完全 Gamma 积分和上不完全 Gamma 积分。由于 $a>0$，$t^{a-1}$ 在零附近可积。在无穷端，取足够大的 $t$ 使 $(a-1)_+\log t\le t/2$，则被积函数至多 $e^{-t/2}$。三个积分因此有限，并满足 $\gamma(a,x)+\Gamma(a,x)=\Gamma(a)$。在 $x=0$，下积分为零。

对 $x>0$ 作换元 $t=xu$，得

$$
\gamma(a,x)=x^a e^{-x}\int_0^1 u^{a-1} e^{x(1-u)}\,du .
$$

这里在 $0\le u\le1$ 上，指数函数的自变量 $x(1-u)$ 非负。这使得展开后的各项都可以以同一符号累积。

<a id="lower-incomplete-gamma-positive-series"></a>

## 1.2 每个指数项都可以直接积掉

记 $(a)_{n+1}=a(a+1)\cdots(a+n)$，其中 $n\ge0$。

**定理 1.1（下不完全 Gamma 的正项级数）。** 对 $a>0,x>0$，

$$
\gamma(a,x)=x^a e^{-x}\sum_{n=0}^\infty\frac{x^n}{(a)_{n+1}}.
$$

若令 $b_n=x^n/(a)_{n+1}$，则 $b_0=1/a$、$b_{n+1}=b_n x/(a+n+1)$。

**证明。** 将 $e^{x(1-u)}$ 展成指数级数。各部分和在每个 $u\in[0,1]$ 上递增，故乘 $u^{a-1}$ 后可用单调收敛交换积分与求和。第 $n$ 项中需要计算

$$
I_n(a)=\int_0^1 u^{a-1}(1-u)^n\,du .
$$

$I_0(a)=1/a$。若 $n\ge1$，取 $u^a/a$ 为前一个因子的原函数，分部积分的两端项都为零，在 $u=0$ 处用到 $a>0$，在 $u=1$ 处用到 $n\ge1$。因而 $I_n(a)=(n/a) I_{n-1}(a+1)$。反复应用得 $I_n(a)=n!/(a)_{n+1}$。这恰好约去指数级数原来的 $n!$，得到所求式。相邻两项的递推由分母的乘积形式直接得出。$\square$

关于这种展开，还有从幂级数直接积分 $e^{-t}$ 再得到交错和的写法。此处改写 $e^{-t}=e^{-x}e^{x-t}$ 之后，$0\le t\le x$ 上剩下的指数展开全部非负。下面的误差估计利用的正是这个符号条件。[NIST DLMF 不完全 Gamma 函数的级数展开](https://dlmf.nist.gov/8.7)

<a id="lower-gamma-certified-remainder"></a>

## 1.3 怎样知道有限项已经够用

令 $S_N=\sum_{n=0}^N b_n$。若 $r_N=x/(a+N+2)<1$，则

$$
S_N\le\sum_{n=0}^\infty b_n
\le S_N+\frac{b_{N+1}}{1-r_N}.
$$

确实，对 $n\ge N+1$，相邻比值 $b_{n+1}/b_n\le r_N$。从第一项余项 $b_{N+1}$ 开始用等比级数控制其后所有项，便得到上界。乘 $x^ae^{-x}$ 即给出 $\gamma(a,x)$ 的一个包含区间。若需要相对误差不超过给定 $\eta>0$，只要尝试到

$$
\frac{b_{N+1}}{1-r_N}\le\eta S_N .
$$

因为 $S_N\ge1/a>0$ 且 $r_N\to0$、$b_{N+1}\to0$，这个条件最终会成立。最后的项趋零可直接由相邻比值最终小于 $1/2$ 得出。

例如取 $a=x=1$，保留 $n=0,1,2$，则 $S_2=1+\frac12+\frac16=\frac53$。第一项余项为 $1/24$，后面的相邻比值至多 $1/5$。所以

$$
e^{-1}\frac53\le\gamma(1,1)
\le e^{-1}\left(\frac53+\frac{5}{96}\right).
$$

直接积分得到 $\gamma(1,1)=1-e^{-1}$，它落在这个区间中。这一核对同时区分了所用的有限和、余项上界与精确值。

## 习题

<div data-mb-exercise="igamma-01-endpoints">

**1.1** 求 $\gamma(a,0)$、$\Gamma(a,0)$。在 $a=1$ 时直接计算两份不完全积分，并验证它们的和。

</div>

<div data-mb-exercise="igamma-01-computable-lower-bracket">

**1.2** 对 $a=2,x=1$，只保留正项级数的前两项。求下不完全 Gamma 积分的包含区间，再通过一次分部积分写出精确值。

</div>

<div data-mb-exercise="igamma-01-small-x">

**1.3** 直接用被积函数证明对 $x>0$，
$e^{-x}x^a/a\le\gamma(a,x)\le x^a/a$。说明 $x\downarrow0$ 时 $\gamma(a,x)/(x^a/a)$ 的极限，再证明 $e^x x^{-a}\gamma(a,x)$ 对 $x>0$ 严格递增。

</div>

<div data-mb-exercise="igamma-01-shift-parameter">

**1.4** 用分部积分推导 $\gamma(a+1,x)=a\gamma(a,x)-x^ae^{-x}$。对固定 $a>0$ 与 $x\downarrow0$，证明这个等式右边两项的比值趋于一，并解释为何正项公式在这里直接保留较小的结果。

</div>

<div data-mb-exercise="igamma-01-ratio-termination">

**1.5** 证明只要 $a+N+2\ge2x$，就能将余项界简化为 $2b_{N+1}$。对 $a=1/2,x=2$，找满足这个充分条件的最小非负整数 $N$，写出所得到的归一化余项上界。

</div>
