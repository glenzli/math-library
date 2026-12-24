# 第四十三章　零平衡超几何函数的对数、有限项与过渡尺度

当 $c=a+b$ 时，Gauss 函数在 $z=1$ 附近不再是两个次幂层级分明的函数：两个指标合为零，连接系数又各自发散。若把两个发散项分别取极限，既得不到对数，也看不到对数之外的有限常数。把它们在同一个式子里展开，极点会相消，乘在第二项上的 $(1-z)^\delta$ 留下对数。这个机制还能回答一个两参数问题：参数离零平衡很近时，需要走到离端点多近，才看见从有限值到临界发散的过渡？

## 43.1 两个 Gamma 极点怎样相消

固定实数 $a,b>0$，令 $c=a+b+\delta$、$t=1-z$、$C=\Gamma(a+b)/[\Gamma(a)\Gamma(b)]$，并记 $\psi(x)=\Gamma'(x)/\Gamma(x)$。把 [连接公式](42_gauss_hypergeometric_connection_at_one.md) 的两条规则因子写成 $U_\delta(t),W_\delta(t)$，即

$$
F(a,b;a+b+\delta;1-t)
 =A_\delta U_\delta(t)+B_\delta\, t^\delta W_\delta(t).
$$

其中两条规则因子在 $\delta=0$ 都成为 $H(t)=F(a,b;1;t)$。用 $\Gamma(\delta)=1/\delta+\psi(1)+O(\delta)$ 和 $\Gamma(-\delta)=-1/\delta+\psi(1)+O(\delta)$，以及正参数的 Gamma 线性展开，得到

$$
\begin{aligned}
A_\delta/C&=\delta^{-1}+\psi(a+b)-\psi(a)-\psi(b)+\psi(1)+O(\delta),\\
B_\delta/C&=-\delta^{-1}-\psi(a+b)+\psi(1)+O(\delta).
\end{aligned}
$$

对固定 $t>0$，再用 $t^\delta=1+\delta\log t+O_t(\delta^2)$。$H(t)/\delta$ 在两边抵消，留下

$$
F(a,b;a+b;1-t)=C[-H(t)\log t+D(t)],
$$

其中

$$
D(t)=\bigl(2\psi(1)-\psi(a)-\psi(b)\bigr)H(t)
              +\left.\partial_\delta(U_\delta(t)-W_\delta(t))\right|_{\delta=0}.
$$

$D$ 在 $t=0$ 附近解析。后一项在 $t=0$ 为零（两个级数常数项始终为一），所以 $D(0)=2\psi(1)-\psi(a)-\psi(b)$。连同 $H(0)=1$ 得

$$
F(a,b;a+b;1-t)
=C\left[-\log t+2\psi(1)-\psi(a)-\psi(b)\right]
 +O(t|\log t|).
$$

这一结果比只宣布“有对数发散”多给了可检验的有限部分，并保留了可以继续微分的解析因子。

## 43.2 例子：第一类完全椭圆积分

以参数 $z$（不是模数 $\sqrt z$）写第一类完全椭圆积分

$$
K(z)=\int_0^{\pi/2}\frac{d\theta}{\sqrt{1-z\sin^2\theta}}
    =\frac\pi2 F(\tfrac12,\tfrac12;1;z).
$$

第二式由 $u=\sin^2\theta$ 与 Euler 积分相接。Gamma 倍增公式的对数导数给出 $\psi(1/2)=\psi(1)-2\log2$，于是

$$
K(1-t)=\log4-\tfrac12\log t+O(t|\log t|).
$$

这里的 $\log4$ 是有限部分，不能仅用近端的 $1/\sqrt{t+\theta^2}$ 型估计就直接读出来。

## 43.3 参数与端点一起逼近

在实 $\delta>0$ 时，$F(a,b;a+b+\delta;1)$ 有有限值 $A_\delta$，但当 $\delta\downarrow0$，这个有限值的尺度为 $C/\delta$。若令 $t=e^{-u/\delta}$，其中 $u>0$ 固定，则 $t^\delta=e^{-u}$，不是趋零。由连接公式和规则因子在 $(\delta,t)=(0,0)$ 附近的共同一致展开 $U_\delta(t),W_\delta(t)=1+O(t)$，

$$
\lim_{\delta\downarrow0}
\delta F(a,b;a+b+\delta;1-e^{-u/\delta})
=C(1-e^{-u}).
$$

对 $u$ 在 $(0,\infty)$ 的任意紧区间内，上式一致成立。这里不在两参数问题中使用 $t^\delta=1+\delta\log t+O_t(\delta^2)$，因为 $\delta\log t=-u$ 并不小。在固定 $t$ 的极限可见对数；在指数小的 $t$ 上，保留完整的 $t^\delta$ 才能读到过渡。

## 43.4 习题

<div data-mb-exercise="ch43-ex01">

**1. 对数项可以精确写出。** 用 Euler 积分求 $F(1,1;2;1-t)$，核对临界展开的对数系数和有限常数。

</div>

<div data-mb-exercise="ch43-ex02">

**2. 检验一个非零有限部分。** 对 $F(1,1/2;3/2;1-t)$，用公式给出对数系数与有限常数；再从 Euler 积分令积分变量为平方，独立验算。

</div>

<div data-mb-exercise="ch43-ex03">

**3. 别混淆椭圆积分的两个参数。** 将 43.2 改用模数 $k$，即 $\mathcal K(k)=K(k^2)$。用 $1-k$ 写出 $\mathcal K(k)$ 在 $k\uparrow1$ 时的对数项与有限常数。

</div>

<div data-mb-exercise="ch43-ex04">

**4. 从参数的另一侧靠近。** 令 $\delta=-\eta<0$、$t=e^{-u/\eta}$，固定 $u>0$，计算 $\eta F(a,b;a+b-\eta;1-t)$ 在 $\eta\downarrow0$ 时的极限。

</div>

<div data-mb-exercise="ch43-ex05">

**5. 为什么现在可以微分？** 利用 $F(a,b;a+b;1-t)=C[-H(t)\log t+D(t)]$，证明 $dF/dz=C/t+O(\log(1/t))$（$z=1-t$），并说明直接对一个无结构的 $O(t|\log t|)$ 余项求导并不合法。

</div>

[本章习题解答](SOLUTIONS.md#第四十三章)
