# 第三十五章　Gamma 的对数导数：递推、正核与半步比值的第一项误差

比值 $\Gamma(x+s)/\Gamma(x)$ 的主项已经可以用对数凸性估出来。若要看它如何靠近主项，只比较函数值还不够，需要看对数比值的导数。上一章的乘积消掉了各项中不可求和的一阶部分，留下可以逐项求导的级数。再把级数改写成一个正积分核，就能同时读出符号、单调性和误差首项。

## 35.1 从乘积读出各阶对数导数

称 $\psi(x)=(\log\Gamma)'(x)$ 为 Gamma 的对数导数，也称 digamma 函数。由 [Gamma 乘积](34_gamma_log_convex_uniqueness_and_euler_product.md)取对数求导，可得
$$
 \psi(x)=-\gamma_{\mathrm E}
  +\sum_{k=0}^\infty\left(\frac1{k+1}-\frac1{k+x}\right),\qquad x>0.
 \tag{35.1}
$$
具体地，含对数的级数每项求导后，对 $k\ge1$ 是 $1/k-1/(x+k)$，绝对值至多为 $r/k^2$（当 $0<x\le r$）。因此其导数级数在每个正的闭区间上一致收敛，可以逐项求导。先分开 $-1/x$，再将调和项索引平移；在第 $n$ 次有限截断时多出的一项 $1/(n+1)$ 趋零，于是得到式（35.1）。

进一步，对每个整数 $m\ge1$，
$$
 \psi^{(m)}(x)=(-1)^{m+1}m!\sum_{k=0}^\infty (x+k)^{-m-1}.
 \tag{35.2}
$$
对 $x$ 的正闭区间，前一项有远离零的分母，而余项由常数乘 $k^{-m-1}$ 求和控制，所以这些逐项微分都合法。特别地 $\psi'>0$、$\psi''<0$；这也给出 $\log\Gamma$ 的严格凸性。由 Gamma 递推取导则有 $\psi(x+1)=\psi(x)+1/x$，和式（35.1）的逐项相减相容。

## 35.2 归一化比值为什么从下方升向 1

对 $0<s<1$ 固定，设
$$
 r_s(x)=\frac{\Gamma(x+s)}{x^s\Gamma(x)},\qquad x>0.
$$
[第三章](03_gamma_asymptotic_ratios_by_convexity.md)说明 $r_s(x)\le1$ 且 $r_s(x)\to1$。我们要证明它的逼近不只是一个夹逼界，而有严格方向，并且误差的各阶导数都有固定符号。

**定理 35.1（归一化比值的正核）。** 令 $R_s(t)=(1-e^{-st})/(1-e^{-t})$，$t>0$。则
$$
 \begin{aligned}
 (\log r_s)'(x)&=\int_0^\infty e^{-xt}\bigl(R_s(t)-s\bigr)\,dt,\\
 -\log r_s(x)&=\int_0^\infty e^{-xt}\frac{R_s(t)-s}{t}\,dt.
 \end{aligned}
 \tag{35.3}
$$
因此 $r_s$ 严格递增。在 $(0,\infty)$ 上，$-\log r_s$ 是完全单调的，即所有整数 $m\ge0$ 都有 $(-1)^m(-\log r_s)^{(m)}(x)\ge0$；这里各不等式实际上严格。

**证明。** 由式（35.1）相减，
$$
 \psi(x+s)-\psi(x)
 =\sum_{k=0}^\infty\left(\frac1{x+k}-\frac1{x+s+k}\right).
$$
把每项写成 $\int_0^\infty e^{-(x+k)t}(1-e^{-st})dt$，各项积分非负，可以用 Tonelli 定理交换求和和积分，再将 $\sum_{k=0}^\infty e^{-kt}=1/(1-e^{-t})$ 代入，得到左边等于 $\int_0^\infty e^{-xt}R_s(t)dt$。减去 $s/x=\int_0^\infty e^{-xt}s\,dt$，即得第一个公式。

对任意 $t>0$，函数 $z\mapsto1-e^{-zt}$ 在 $z\ge0$ 上严格凹且在 $0$ 处为零。故 $1-e^{-st}>s(1-e^{-t})$，即 $R_s(t)>s$。又因为 $s<1$，$R_s(t)<1$。所以第一个公式严格为正。对它从 $x$ 积到无穷，使用 $\log r_s(\infty)=0$（即 $\lim_{u\to\infty}\log r_s(u)=0$），并再次用非负积分交换次序，得到第二个公式。

在 $t=0$ 附近，Taylor 展开给 $R_s(t)-s=O(t)$；在无穷远处它有界。故式（35.3）的第二个核在零附近有界，且与任意固定幂次相乘后仍可被 $e^{-xt}$ 在无穷远压住。于是对 $x$ 在任何正闭区间均可逐阶在积分内求导。每求一次导数，就多一个因子 $-t$，核又严格为正，得到各阶导数的符号。

这里完全单调的是 $-\log r_s$，不应把结论误读成 $r_s$ 本身完全单调；事实上后者严格上升，不符合完全单调函数所需的非增性。

## 35.3 第一项修正来自哪个尺度

**命题 35.2（比值的首项修正）。** 对固定的 $0<s<1$，
$$
 \frac{\Gamma(x+s)}{x^s\Gamma(x)}
   =1-\frac{s(1-s)}{2x}+O(x^{-2}),\qquad x\to+\infty .
 \tag{35.4}
$$

**证明。** 分别展开分子和分母，
$$
 1-e^{-st}=st-\tfrac12s^2t^2+O(t^3),\qquad
 1-e^{-t}=t-\tfrac12t^2+O(t^3).
$$
相除便得
$$
 R_s(t)=s+\frac{s(1-s)}2 t+O(t^2).
$$
在式（35.3）的第二个积分中，将核写成 $s(1-s)/2+O(t)$ 于一个固定的小区间 $0<t<\varepsilon$。常数项的积分给 $s(1-s)/(2x)$ 加上指数小的误差，余项由 $\int_0^\infty e^{-xt}t\,dt=1/x^2$ 控制。在 $t\ge\varepsilon$ 上被积核至多为 $(1-s)/\varepsilon$，所以整段尾积分也是指数小。于是 $-\log r_s(x)=s(1-s)/(2x)+O(x^{-2})$，再指数化得到式（35.4）。

大 $x$ 时，指数因子把积分的有效尺度压到 $t$ 约为 $1/x$。因此第一项修正不是靠比较完整的两个 Gamma 积分得出，而是来自正核在零点附近的一个 Taylor 系数。

## 习题

<div data-mb-exercise="ch35-ex01">

**35.1** 对正整数 $n$，求 $\psi(n)$。再用式（35.2）把 $\psi'(1)$ 写成一个级数，并用积分比较给出不依赖 Basel 公式的严格界 $1<\psi'(1)<2$。

</div>

<div data-mb-exercise="ch35-ex02">

**35.2** 从式（35.1）求 $\psi(1/2)$。建议把和截成有限长后，分离偶数与奇数的倒数，再用 $H_n-\log n\to\gamma_{\mathrm E}$。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3** 证明 $1/x<\psi'(x)<1/x+1/x^2$ 对每个 $x>0$ 成立，并由此求 $\lim_{x\to\infty}x\psi'(x)$。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4** 取 $s=1/2$，用式（35.4）求 $\lim_{x\to\infty} x(1-r_{1/2}(x))$。再用 $\Gamma(1/2)=\sqrt\pi$ 及递推，将这一修正写成对二项式系数 $\binom{2n}{n}$ 的渐近式。

</div>

<div data-mb-exercise="ch35-ex05">

**35.5** 用式（35.3）的第一个积分证明，固定 $0<s<1$ 时，
$$
 \lim_{x\to\infty}x^2(\log r_s)'(x)=\frac{s(1-s)}2.
$$
请直接换元和估计积分，不要对式（35.4）的 $O(x^{-2})$ 余项作形式微分。

</div>

[本章习题解答](SOLUTIONS.md#第三十五章)
