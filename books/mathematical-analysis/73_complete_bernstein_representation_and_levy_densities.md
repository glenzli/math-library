# 第七十三章　完全 Bernstein 函数与 Lévy 密度的积分表示

完全 Bernstein 函数是 Lévy 测度具有完全单调密度的 Bernstein 函数。本章通过积分换序证明该性质等价于具有正有理核的积分表示，也等价于函数与自变量之商属于 Stieltjes 类，进而研究表示的唯一性、端点极限和基本闭性，并以分数幂、对数及反例说明该子类的范围。

## 73.1　有理核表示及 Lévy 密度

设 $F:(0,\infty)\to[0,\infty)$ 可以写为

$$
F(t)=a+bt+\int_{(0,\infty)}\frac{t}{t+s}\,d\rho(s),
$$

其中 $a,b\ge0$、$\rho$ 为正 Borel 测度，且 $\int (1+s)^{-1}d\rho(s)<\infty$。加权条件保证 $\rho((0,R])\le(1+R)\int(1+s)^{-1}\,d\rho(s)<\infty$（$R>0$），故 $\rho$ 是 $\sigma$-有限测度。积分对每个正参数有限，因为 $t/(t+s)\le\max(1,t)/(1+s)$。两边除以 $t$ 即知 $F(t)/t$ 正是 Stieltjes 函数；反之，将 Stieltjes 函数乘以 $t$ 即得到上述有理核表示。因此上述表示等价于商函数 $F(t)/t$ 属于 Stieltjes 类，且表示的唯一性由 Stieltjes 表示唯一性推出。

对每个固定 $s>0$ 及 $t>0$，

$$
\frac{t}{t+s}=\int_0^\infty (1-e^{-tu})\,s e^{-su}\,du.
$$

分别积分 $s e^{-su}$ 与 $s e^{-(s+t)u}$，二者之差为 $1-s/(s+t)$。由 Tonelli 定理，原积分改写为

$$
F(t)=a+bt+\int_0^\infty(1-e^{-tu})m(u)\,du,\qquad
m(u)=\int_{(0,\infty)}s e^{-su}\,d\rho(s).
$$

对每个 $u>0$，函数 $s(1+s)e^{-su}$ 在 $s>0$ 有界，因此 $m(u)$ 有限。该函数是正测度 $s\,d\rho(s)$ 的 Laplace 变换，故完全单调。又在 $t=1$ 处，$\int(1-e^{-u})m(u)\,du<\infty$，而 $1-e^{-u}$ 与 $\min(1,u)$ 在 $u>0$ 可通过固定正倍数相互控制：上界由 $1-e^{-u}\le u$ 与不超过一得到，下界由 $1-e^{-u}\ge(1-e^{-1})u$ 对 $0<u\le1$ 和 $1-e^{-u}\ge1-e^{-1}$ 对 $u\ge1$ 得到。故 Lévy 密度满足 $\int_0^\infty \min(1,u)m(u)\,du<\infty$。第69章的表示定理说明 $F$ 是 Bernstein 函数。

## 73.2　完全单调 Lévy 密度的反向表示

设 $F$ 已经是 Bernstein 函数，且其唯一 Lévy 测度可写为 $m(u)\,du$，其中 $m$ 取一个非负且完全单调的密度版本。由第69章，$m(u)=\int_{[0,\infty)}e^{-su}\,d\tau(s)$，$\tau$ 是各正 Laplace 参数处积分有限的正 Borel 测度，故局部有限且 $\sigma$-有限（69.1）。由于 Lévy 条件包含 $\int_1^\infty m(u)\,du<\infty$，而 $m(u)\ge\tau(\{0\})$，必有 $\tau(\{0\})=0$。

由非负性和 Tonelli，对任意 $t>0$ 有

$$
\begin{aligned}
\int_0^\infty(1-e^{-tu})m(u)\,du
&=\int_{(0,\infty)}\left(\int_0^\infty
(1-e^{-tu})e^{-su}\,du\right)d\tau(s)\\
&=\int_{(0,\infty)}\frac{t}{s(t+s)}\,d\tau(s).
\end{aligned}
$$

因 $\tau(\{0\})=0$，可在 $(0,\infty)$ 上定义正 Borel 测度 $d\rho(s)=s^{-1}d\tau(s)$，则恰得有理核表示。取 $t=1$，由积分有限性得到 $\int(1+s)^{-1}d\rho(s)<\infty$。

综上，对非负函数 $F$，下列三种条件等价：

1. $F$ 是 Bernstein 函数，且其 Lévy 测度具有完全单调密度。
2. $F(t)=a+bt+\int t/(t+s)\,d\rho(s)$，其中参数满足 73.1 的正性和积分条件。
3. $F(t)/t$ 是 Stieltjes 函数。

满足这些条件的 $F$ 称为完全 Bernstein 函数（complete Bernstein function）。术语“完全”指 Lévy 测度的密度完全单调，而非函数自身完全单调。非恒定 Bernstein 函数单调不减且不可能同时单调不增，因此不完全单调。

## 73.3　分数幂、对数与严格子类关系

取 $0<\alpha<1$，上一章证明 $t^{-(1-\alpha)}$ 是 Stieltjes 函数，所以 $F(t)=t^\alpha$ 是完全 Bernstein 函数。为求表示测度，令

$$
D_\alpha=\int_0^\infty\frac{v^{\alpha-1}}{1+v}\,dv
$$

（在零附近核渐近于 $v^{\alpha-1}$，在无穷远渐近于 $v^{\alpha-2}$，故收敛且严格正）。则

$$
t^\alpha=\frac1{D_\alpha}\int_0^\infty\frac{t}{t+s}s^{\alpha-1}\,ds.
$$

该式由变量代换 $s=tv$ 得到。它对应 Lévy 密度

$$
m(u)=\frac1{D_\alpha}\int_0^\infty s^\alpha e^{-su}\,ds
=\frac{\Gamma(1+\alpha)}{D_\alpha}\,u^{-1-\alpha}.
$$

在零点附近乘以权函数 $u$ 后可积（$\alpha<1$），在无穷远处密度本身可积（$\alpha>0$），由幂函数各阶导数的计算知 $m$ 完全单调。另外，第69章给出的同一函数 Lévy 密度为 $\alpha u^{-1-\alpha}/\Gamma(1-\alpha)$；由 Lévy 表示唯一性及两密度连续性可得 $\Gamma(1+\alpha)/D_\alpha=\alpha/\Gamma(1-\alpha)$，无须另用反射公式。

再考虑 $F(t)=\log(1+t)$。由初等积分

$$
\int_1^\infty\frac{t}{s(t+s)}\,ds
=\int_1^\infty\left(\frac1s-\frac1{s+t}\right)ds=\log(1+t),
$$

所以 $d\rho(s)=\mathbf1_{\{s\ge1\}}ds/s$。该测度的加权积分为 $\int_1^\infty [s(1+s)]^{-1}\,ds=\log2<\infty$，对应的 Lévy 密度为 $m(u)=\int_1^\infty e^{-su}\,ds=e^{-u}/u$，是完全单调的。

相反，$F(t)=1-e^{-t}$ 是 Bernstein 函数，因为它非负且导数 $e^{-t}$ 完全单调。它的 Lévy 表示是 $a=b=0,\nu=\delta_1$。该正测度满足 Lévy 条件，但不具有 Lebesgue 密度；由第69章表示唯一性，不存在具有完全单调密度的其他 Lévy 表示测度。故它不是完全 Bernstein 函数。因此完全 Bernstein 类严格包含于 Bernstein 类。

## 73.4　端点极限、导数与线性组合

对完全 Bernstein 函数的有理核表示，$F(0+)=a$ 与 $\lim_{t\to\infty}F(t)/t=b$ 由上一章 Stieltjes 端点极限直接推出。两个端点极限确定 $a,b$，唯一的 $\rho$ 确定其余积分项。对于任意 $k\ge1$，直接对有理核求导可得

$$
(-1)^{k-1}F^{(k)}(t)
=b\mathbf1_{\{k=1\}}+k!\int_{(0,\infty)}
\frac{s}{(t+s)^{k+1}}\,d\rho(s)\ge0.
$$

求导合法：在 $t$ 的任意紧正区间上，若 $t\ge t_0>0$，则 $s/(t+s)^{k+1}\le t_0^{1-k}(t+s)^{-1}\le t_0^{1-k}\max(1,t_0^{-1})(1+s)^{-1}$，故各阶核均由可积函数控制。除了一般 Bernstein 函数的递增与凹性，还得到 $F(t)/t$ 的完全单调性；例如 $F(t)/t$ 递减且凸。完全 Bernstein 类关于非负线性组合封闭：若 $F_1,F_2$ 完全 Bernstein 且 $\gamma_1,\gamma_2\ge0$，则将常数、漂移和正测度分别作相应的非负线性组合，仍满足加权可积条件。组合后的 Lévy 密度恰是原密度的对应非负线性组合。

## 73.5 习题

<div data-mb-exercise="ch73-ex01">

**习题 73.1（有理核与 Lévy 密度）。** 证明 $t/(t+s)=\int_0^\infty(1-e^{-tu})s e^{-su}\,du$，并从有理核表示导出 Lévy 密度及必要的 Lévy 积分条件。

</div>

<div data-mb-exercise="ch73-ex02">

**习题 73.2（完全单调密度的反向表示）。** 设 Bernstein 函数的 Lévy 测度具有完全单调密度 $m$，用 Bernstein–Widder 表示证明其有理核表示；说明为何 $m$ 的 Laplace 表示测度在零处没有原子。

</div>

<div data-mb-exercise="ch73-ex03">

**习题 73.3（平方根的两种表示）。** 对 $F(t)=\sqrt t$，求有理核表示测度和 Lévy 密度，核对两个归一化常数，并证明该密度满足 Lévy 条件。

</div>

<div data-mb-exercise="ch73-ex04">

**习题 73.4（严格子类的反例）。** 证明 $F(t)=1-e^{-t}$ 是 Bernstein 函数但不是完全 Bernstein 函数，说明表示唯一性在此反例中的作用。

</div>

<div data-mb-exercise="ch73-ex05">

**习题 73.5（有理与对数项的组合表示）。** 对 $F(t)=2+3t+4t/(t+2)+\log(1+t)$，求 $a,b,\rho,m$ 并核对两种积分表示和端点极限。

</div>

[本章习题解答](SOLUTIONS.md#第七十三章)
