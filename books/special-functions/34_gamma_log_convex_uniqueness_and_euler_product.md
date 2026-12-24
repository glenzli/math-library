# 第三十四章　为什么阶乘延拓只有这一种：Gamma 的对数凸唯一性与乘积

递推 $f(x+1)=x f(x)$ 能从 $f(1)$ 算出所有正整数处的值，却不能单独识别介于两整数之间的函数值：乘上一个周期为 $1$ 的正函数，递推照样成立。本章证明加上对数凸性，就会把整个半直线上的值都固定下来。证明中的有限乘积也可以拿来计算，并且误差有直接的上界。

## 34.1 Beta 积分给出可控的阶乘比

对 $x>0$、整数 $n\ge1$，定义
$$
 G_n(x)=\frac{n!\,n^x}{x(x+1)\cdots(x+n)}.
$$
由 [Beta 积分](02_beta_integrals_and_symmetry.md)及其与 Gamma 函数的联系，
$$
 B(x,n+1)=\frac{\Gamma(x)\,n!}{\Gamma(x+n+1)}
         =\frac{n!}{x(x+1)\cdots(x+n)}.
$$
在 $n^x B(x,n+1)$ 中令 $u=nt$，得
$$
 G_n(x)=\int_0^n u^{x-1}(1-u/n)^n\,du.
 \tag{34.1}
$$
将被积函数在 $u>n$ 处补零。对固定 $u>0$，$(1-u/n)^n\mathbf1_{(0,n]}(u)\to e^{-u}$；并且由 $1-v\le e^{-v}$，它对所有 $n$ 不超过 $e^{-u}$。因此由支配收敛，
$$
 \lim_{n\to\infty}G_n(x)=\int_0^\infty u^{x-1}e^{-u}\,du=\Gamma(x).
 \tag{34.2}
$$
这个收敛对 $x$ 的任意正闭区间 $[\ell,r]$ 一致：可将被积函数的差逐点对 $x$ 取上确界，用 $(u^{\ell-1}+u^{r-1})e^{-u}$ 控制后再取积分。这个极限公式也说明，若能用同一个阶乘比夹住另一个候选函数，它就没有再选择非整数值的自由。

## 34.2 对数凸性给出唯一性

**定理 34.1（Bohr–Mollerup 型刻画）。** 设 $f:(0,\infty)\to(0,\infty)$ 满足 $f(1)=1$、$f(x+1)=x f(x)$，并且 $\log f$ 是凸函数。则 $f(x)=\Gamma(x)$ 对所有正实数成立。

**证明。** 整数处递推给 $f(n)=(n-1)!$。对 $0<x\le1$、整数 $n\ge2$，先比较凸函数 $\log f$ 在 $[n-1,n]$ 和 $[n,n+x]$ 上的割线斜率；再用 $n+x$ 是 $n$ 和 $n+1$ 的凸组合。于是
$$
 x\log(n-1)\le\log f(n+x)-\log f(n)\le x\log n .
$$
将 $f(n+x)=x(x+1)\cdots(x+n-1)f(x)$ 代入，得到
$$
 \left(1-\frac1n\right)^x U_n(x)\le f(x)\le U_n(x),
 \qquad U_n(x)=\frac{n^x(n-1)!}{x(x+1)\cdots(x+n-1)}.
 \tag{34.3}
$$
因为 $G_n(x)=\frac{n}{x+n}U_n(x)$，式（34.2）给 $U_n(x)\to\Gamma(x)$，而左端的额外因子趋于 $1$。故 $f=\Gamma$ 在 $(0,1]$ 上成立，再由递推得到所有正实数的值。反过来，Gamma 函数满足这三个条件，见[第三章](03_gamma_asymptotic_ratios_by_convexity.md)。

没有对数凸性时，$f(x)=\Gamma(x)p(x)$ 中的周期项 $p$ 可替换为很多函数；只要 $p$ 正、周期为 $1$ 且 $p(1)=1$，归一化和递推便不受影响。夹逼式（34.3）是排除这些替代方案的关键。

## 34.3 把有限乘积写出一个统一余量

记 $H_n=\sum_{k=1}^n1/k$。数列 $H_n-\log n$ 单调下降且有下界 $0$：单调性来自
$$
 H_n-\log n-H_{n+1}+\log(n+1)
 =\int_n^{n+1}\frac{dt}{t}-\frac1{n+1}>0,
$$
下界由积分比较得到。令其极限为 Euler 常数 $\gamma_{\mathrm E}$。同一个差值不超过 $1/n-1/(n+1)$，从 $n$ 求和到无穷给
$$
 0\le H_n-\log n-\gamma_{\mathrm E}\le 1/n .
$$

**命题 34.2（乘积与定量截断）。** 对 $x>0$，有
$$
 \frac1{\Gamma(x)}
 =x e^{\gamma_{\mathrm E}x}
   \prod_{k=1}^{\infty}(1+x/k)e^{-x/k},
 \tag{34.4}
$$
乘积在每个正实闭区间上一致收敛且为正。对于每个 $n\ge1$，
$$
 0\le\log\Gamma(x)-\log G_n(x)\le\frac{x+x^2/2}{n}.
 \tag{34.5}
$$

**证明。** 从有限乘积直接写成
$$
 \log(1/G_n(x))=\log x+x(H_n-\log n)
 +\sum_{k=1}^n\bigl(\log(1+x/k)-x/k\bigr).
$$
对 $t\ge0$，由 $t-\log(1+t)=\int_0^t u/(1+u)\,du$ 得 $0\le t-\log(1+t)\le t^2/2$。故级数在每个有界的正实区间上一致绝对收敛；取极限并用式（34.2），再取指数就得到式（34.4）。相减时，$\log\Gamma(x)-\log G_n(x)$ 等于
$$
 x(H_n-\log n-\gamma_{\mathrm E})
   +\sum_{k>n}\bigl(x/k-\log(1+x/k)\bigr),
$$
两项非负，分别不超过 $x/n$ 和 $(x^2/2)\sum_{k>n}k^{-2}\le x^2/(2n)$。这就给出式（34.5）。

下一章将对式（34.4）的对数逐项求导。因为已经把每项的一阶发散趋势 $x/k$ 消掉，我们会得到在正参数上可逐项求导的级数，而不是两个发散级数的形式相减。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1** 直接计算 $G_n(1)$ 和 $G_n(2)$。分别求 $n\log(\Gamma(x)/G_n(x))$ 在 $x=1,2$ 时的极限，并和式（34.5）的常数比较。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2** 对任意实数 $\varepsilon\ne0$，考虑 $f(x)=\Gamma(x)\exp(\varepsilon\sin(2\pi x))$。验证归一化与递推，并证明该函数不可能在 $(0,\infty)$ 上对数凸。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3** 在式（34.3）中取 $x=1/2,n=4$，给 $\Gamma(1/2)$ 一个用有理数与 $\sqrt3$ 表示的上下夹逼。解释为什么仅凭正整数处 $\Gamma(n)$ 的值不会排除夹逼区间里的其他数。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4** 证明对固定 $x>0$，$G_{n+1}(x)>G_n(x)$。可以计算两个有限乘积之比，再比较 $\log(1+1/n)$ 与 $1/(n+1)$。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5** 若要在整个 $[1/2,2]$ 上保证 $0\le\Gamma(x)/G_n(x)-1\le1\%$，不直接计算 Gamma 值，只用式（34.5）给一个充分的整数 $n$。不要求最小。

</div>

[本章习题解答](SOLUTIONS.md#第三十四章)
