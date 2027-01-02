# 第七十二章　Stieltjes 函数与完全单调的 Laplace 密度

Stieltjes 函数是完全单调函数的一类重要子类，其积分核为 $(t+s)^{-1}$。本章首先研究 Stieltjes 表示的加权可积条件、单调性及端点极限，再证明它与具有完全单调密度的 Laplace 表示等价，最后利用两层 Laplace 表示的唯一性建立 Stieltjes 表示唯一性并讨论典型例子。

## 72.1　Stieltjes 函数的定义与性质

称 $f:(0,\infty)\to[0,\infty)$ 为 Stieltjes 函数，若存在常数 $a,b\ge0$ 及定义在 $(0,\infty)$ 上的正 Borel 测度 $\sigma$，满足

$$
\int_{(0,\infty)}\frac{d\sigma(s)}{1+s}<\infty,
$$

且

$$
f(t)=\frac a t+b+\int_{(0,\infty)}\frac{d\sigma(s)}{t+s},\qquad t>0.
$$

加权条件还保证 $\sigma((0,R])\le(1+R)\int(1+s)^{-1}\,d\sigma(s)<\infty$（$R>0$），故 $\sigma$ 是 $\sigma$-有限测度。积分对每个 $t>0$ 都有限，因为 $(1+s)/(t+s)\le\max(1,t^{-1})$。对固定紧区间 $[t_0,t_1]\subset(0,\infty)$ 内的 $t$，各阶导数核的绝对值可用 $\sigma$ 下可积的函数控制，因为 $(t+s)^{-k-1}\le t_0^{-k}\max(1,t_0^{-1})(1+s)^{-1}$。所以可逐阶在积分号下求导，对 $k\ge1$ 有

$$
(-1)^k f^{(k)}(t)=k!\left(\frac a{t^{k+1}}+
\int\frac{d\sigma(s)}{(t+s)^{k+1}}\right)\ge0.
$$

再由零阶非负性，任何 Stieltjes 函数都是完全单调函数。另一方面，

$$
t f(t)=a+bt+\int\frac{t}{t+s}\,d\sigma(s)
$$

单调不减，因为每个被积核 $t/(t+s)$ 随 $t$ 递增。这是 Stieltjes 函数的另一必要性质，但并非一般完全单调函数所具有的性质。例如 $e^{-t}$ 完全单调，但 $te^{-t}$ 的导数为 $(1-t)e^{-t}$，当 $t>1$ 时为负。因此 $e^{-t}$ 不可能具有上述 Stieltjes 表示。

两个端点系数由函数的相应极限唯一确定。对 $t\ge1$ 应用支配收敛定理，$(t+s)^{-1}\le(1+s)^{-1}$ 且被积核逐点趋零，所以 $\lim_{t\to\infty}f(t)=b$。对于 $0<t\le1$，$t/(t+s)\le1/(1+s)$，且因为 $s>0$，当 $t\downarrow0$ 时核趋零，由支配收敛定理，$\lim_{t\downarrow0}t f(t)=a$。

## 72.2　完全单调密度的 Laplace 表示

使用初等积分恒等式

$$
\frac1{t+s}=\int_0^\infty e^{-(t+s)u}\,du
$$

与 Tonelli 定理，可以将 Stieltjes 积分表示改写为

$$
f(t)=b+\int_0^\infty e^{-tu}h(u)\,du,\qquad
h(u)=a+\int_{(0,\infty)}e^{-su}\,d\sigma(s).
$$

对每个 $u>0$，$h(u)$ 有限：函数 $(1+s)e^{-su}$ 在 $s\ge0$ 上有界，故由原加权可积条件得到所需有限性。由第69章的 Laplace 表示判据，$h$ 完全单调。它未必在 $u=0$ 具有有限连续延拓，因为 $\sigma$ 总质量可能无穷。

反过来，设 $b\ge0$、$h:(0,\infty)\to[0,\infty)$ 完全单调，并且对每个 $t>0$ 有 $\int_0^\infty e^{-tu}h(u)\,du<\infty$。第69章的 Bernstein–Widder 表示给出正测度 $\tau$ 于 $[0,\infty)$，使 $h(u)=\int e^{-su}\,d\tau(s)$，所有正参数下的积分有限，故 $\tau$ 局部有限且 $\sigma$-有限。分离零点原子 $a=\tau(\{0\})$（有限性由 69.1 的局部有限性保证）及限制测度 $\sigma=\tau|_{(0,\infty)}$，再由 Tonelli，

$$
\int_0^\infty e^{-tu}h(u)\,du=\frac a t+\int_{(0,\infty)}\frac{d\sigma(s)}{t+s}.
$$

在 $t=1$ 处，左侧有限，由此得到所需的加权可积条件。于是 $f=b+\int e^{-tu}h(u)\,du$ 是 Stieltjes 函数。

由此得到等价刻画：Stieltjes 函数是常量加上一个完全单调密度的 Laplace 变换。与一般正测度的 Laplace 表示相比，这里除 $b$ 所对应的零点原子之外，其余表示测度具有关于 Lebesgue 测度的密度 $h(u)$，且该密度须为完全单调函数。因为 $\int e^{-tu}h(u)\,du$ 对各 $t>0$ 有限，特别 $\int_0^R h(u)\,du\le e^R\int_0^\infty e^{-u}h(u)\,du<\infty$（$R>0$），故该密度在包括零点的有界区间上可积，定义局部有限测度；零点的唯一可能原子来自 $b\delta_0$。

## 72.3　表示的唯一性

若两个 Stieltjes 表示给出同一个函数，由端点极限确定 $a,b$。其次由上一节，两个 Laplace 表示测度均可写为 $b\delta_0+h_i(u)\,du$，且所有正参数 Laplace 积分有限。由第69章的唯一性，这两个 Borel 测度相等，故两个密度 $h_1,h_2$ 关于 Lebesgue 测度几乎处处相等。由两密度在 $(0,\infty)$ 上的连续性，知二者在该区间处处相等。再应用 Bernstein–Widder 表示的唯一性，$h_i$ 所对应的正测度 $a\delta_0+\sigma_i$ 也相等，故 $\sigma_1=\sigma_2$。由两次应用 Laplace 表示唯一性，即得 Stieltjes 表示的唯一性。

## 72.4　有理函数与分数幂的表示

对 $c>0$，$1/(t+c)$ 的表示测度为 $\sigma=\delta_c$，相应 Laplace 密度为 $h(u)=e^{-cu}$。有限非负组合仍然属于 Stieltjes 类，例如 $f(t)=2/t+1+3/(t+4)$ 对应 $a=2,b=1,\sigma=3\delta_4$，且 $h(u)=2+3e^{-4u}$。

再考虑具有非离散表示测度的例子 $f(t)=t^{-\alpha}$（$0<\alpha<1$）。令

$$
B_\alpha=\int_0^\infty \frac{v^{-\alpha}}{1+v}\,dv.
$$

该常数有限并严格正，因被积核在零点附近渐近等价于 $v^{-\alpha}$，在无穷远渐近等价于 $v^{-1-\alpha}$。换元 $s=tv$ 后，

$$
t^{-\alpha}=\frac1{B_\alpha}\int_0^\infty \frac{s^{-\alpha}}{t+s}\,ds.
$$

所以正测度 $d\sigma(s)=B_\alpha^{-1}s^{-\alpha}ds$ 给出 Stieltjes 表示。在 $\alpha=1/2$ 时，令 $v=w^2$ 可计算 $B_{1/2}=\int_0^\infty 2(1+w^2)^{-1}dw=\pi$，故 $t^{-1/2}=\pi^{-1}\int_0^\infty s^{-1/2}/(t+s)\,ds$。端点 $\alpha=1$ 由 $a/t$ 项直接表示，$\alpha=0$ 由常数项表示。若 $\alpha>1$，由 $(-1)^k(t^{-\alpha})^{(k)}=\alpha(\alpha+1)\cdots(\alpha+k-1)t^{-\alpha-k}>0$（$k\ge1$）及零阶正性知 $t^{-\alpha}$ 仍完全单调，但 $t f(t)=t^{1-\alpha}$ 严格递减，故不属于 Stieltjes 类。这给出了非负指数范围内幂函数的 Stieltjes 性质判别。

## 72.5 习题

<div data-mb-exercise="ch72-ex01">

**习题 72.1（完全单调性及 Stieltjes 的必要条件）。** 从 Stieltjes 的积分表示证明各阶交错导数非负及 $tf(t)$ 非减。以 $f(t)=(1+t)^{-2}$ 为例，说明完全单调性为何不能保证 Stieltjes 表示存在。

</div>

<div data-mb-exercise="ch72-ex02">

**习题 72.2（端点极限及表示密度）。** 证明端点极限恢复 $a,b$，并求 $f(t)=2/t+3+4/(t+5)$ 的 Stieltjes 测度和对应的完全单调 Laplace 密度。

</div>

<div data-mb-exercise="ch72-ex03">

**习题 72.3（两种表示的等价与唯一性）。** 用两次 Laplace 积分及 Tonelli，证明 Stieltjes 表示与完全单调密度表示等价，并证明表示唯一性。

</div>

<div data-mb-exercise="ch72-ex04">

**习题 72.4（平方根倒数的 Stieltjes 表示）。** 计算 $f(t)=t^{-1/2}$ 的 Stieltjes 表示，利用初等换元验证 $B_{1/2}=\pi$，并说明 $t^{-3/2}$ 不属于 Stieltjes 类。

</div>

<div data-mb-exercise="ch72-ex05">

**习题 72.5（有限指数混合的 Stieltjes 表示）。** 设 $h(u)=1+2e^{-u}+3e^{-2u}$，定义 $f(t)=4+\int_0^\infty e^{-tu}h(u)\,du$。求 $f$ 的显式式子、Stieltjes 测度、两个端点系数，并验证 $tf(t)$ 的导数非负。

</div>

[本章习题解答](SOLUTIONS.md#第七十二章)
