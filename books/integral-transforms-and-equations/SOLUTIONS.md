# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 例 1.7 的估计取 $\delta=2$ 得 $t\le e^{2t}/2$；另有 $1\le e^{2t}$。因此 $f,g$ 可共同取增长指数 $2$。当 $s>2$ 时，由命题 1.5 和例 1.3、1.6、1.7，
$$
(\mathcal L f)(s)=\frac{1}{s-2}+\frac1{s^2},
\qquad
(\mathcal L g)(s)=\frac{1}{s-2}-\frac1s.
$$
若 $s\le 2$，则 $e^{-st}f(t)\ge e^{(2-s)t}\ge 1$。对 $g$，当 $t\ge (\log 2)/2$ 时，$e^{2t}-1\ge e^{2t}/2$，从而 $e^{-st}g(t)\ge e^{(2-s)t}/2\ge 1/2$。这两个积分都发散到 $+\infty$，故各自的收敛范围恰为 $s>2$。

先在时间变量中相减则得到 $(f-g)(t)=t+1$。给定 $s>0$，对 $t$ 项取例 1.7 中的指数 $s/2$，对常数项取指数 $0$，于是命题 1.5 给出
$$
(\mathcal L(f-g))(s)=\frac{1}{s^2}+\frac1s.
$$
当 $s\le 0$ 时，$(t+1)e^{-st}\ge 1$，故积分发散，差函数的收敛范围恰为 $s>0$。在 $0<s\le 2$ 时，抵消发生在截断积分取极限之前；此时两个原变换都不是有限的数，不能把它们相减。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 因为 $0<h(t)\le e^{at}$，所以 $M=1$、指数 $a$ 可用。要排除更小的指数，先注意：对任意 $\delta>0$ 和 $t\ge 1$，利用例 1.7 中的 $e^x\ge x$，
$$
\frac{e^{\delta t}}{(1+t)^2}
=\frac{(e^{\delta t/3})^3}{(1+t)^2}
\ge \frac{(\delta t/3)^3}{4t^2}
=\frac{\delta^3t}{108}.
$$
若 $b<a$，取 $\delta=a-b$，就得到 $e^{-bt}h(t)\ge (a-b)^3t/108$ 对 $t\ge 1$ 成立。这个比值没有有限上界，故不存在 $M>0$ 使 $h(t)\le Me^{bt}$ 对所有 $t\ge 0$ 成立。

当 $s>a$ 时，由命题 1.2，积分绝对收敛。当 $s=a$ 时，
$$
\int_0^R e^{-at}h(t)\,dt
=\int_0^R \frac{dt}{(1+t)^2}
=1-\frac1{1+R}\longrightarrow 1.
$$
当 $s<a$ 时，在前面的不等式中取 $\delta=a-s$，可知被积函数在 $[1,\infty)$ 上不小于 $(a-s)^3t/108$，故积分发散。原积分的收敛范围是 $s\ge a$，且在端点处也绝对收敛。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 两函数都是 $C^1$ 的，绝对值不超过 $1$。由 $u'=\omega v$、$v'=-\omega u$，两个导数的绝对值不超过 $|\omega|$，所以四个函数都可用指数 $0$ 控制。任取 $s>0$，记 $S=(\mathcal L u)(s)$、$C=(\mathcal L v)(s)$。由命题 1.8 和命题 1.5，结合 $u(0)=0$、$v(0)=1$，得
$$
sS=\omega C,\qquad sC-1=-\omega S.
$$
将第一式乘以 $s$，再代入 $sC=1-\omega S$，得到 $(s^2+\omega^2)S=\omega$。因为 $s>0$，所以 $s$ 和 $s^2+\omega^2$ 都不为零，进而
$$
(\mathcal L u)(s)=\frac{\omega}{s^2+\omega^2},
\qquad
(\mathcal L v)(s)=\frac{s}{s^2+\omega^2}.
$$
推导没有除以 $\omega$。当 $\omega=0$ 时，两式分别为 $0$ 和 $1/s$，与例 1.6 对零函数和常数 $1$ 的计算一致。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 同一表达式在整个实轴上都是连续可微的，限制到 $[0,\infty)$ 后满足零点处的右导数要求。又有 $|f(t)|\le 1$，所以按定义 1.1，$f$ 可取 $M=1$、指数 $0$。链式法则给出
$$
f'(t)=2t e^{t^2}\cos(e^{t^2}).
$$
对正整数 $n$，取 $t_n=\sqrt{\log(2\pi n)}$。此时余弦等于 $1$，且 $t_n\to\infty$。对任意 $b\in\mathbb R$，
$$
\frac{|f'(t_n)|}{e^{bt_n}}
=2t_n e^{t_n^2-bt_n}\longrightarrow+\infty,
$$
因为当 $t_n\ge 2|b|$ 时，$t_n^2-bt_n\ge t_n^2/2$。因此，无论选什么 $b$，都没有有限的常数能控制这个比值，$f'$ 不具有指数阶。这说明命题 1.8 中对 $f'$ 的增长假设不能从 $f$ 的有界性推出。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 用乘积法则将方程改写成 $(e^{-\lambda t}y(t))'=1$。从 $0$ 积到 $t$ 得 $e^{-\lambda t}y(t)-c=t$，所以
$$
y(t)=(c+t)e^{\lambda t}.
$$
这个函数为 $C^1$，初值为 $c$，且乘以 $e^{-\lambda t}$ 后的导数等于 $1$，故确实满足原方程。反过来，每个解都必须满足刚才的积分等式。

任取 $s>\lambda$，令 $\delta=(s-\lambda)/2$，$K=|c|+\delta^{-1}$。由例 1.7 的估计以及 $e^{\delta t}\ge 1$，对所有 $t\ge 0$ 都有
$$
|y(t)|\le K e^{(\lambda+\delta)t},\qquad
|y'(t)|\le (|\lambda|K+1)e^{(\lambda+\delta)t}.
$$
第二个界用到了 $y'=\lambda y+e^{\lambda t}$。因为 $\lambda+\delta<s$，命题 1.8 适用。记 $Y(s)=(\mathcal L y)(s)$，由命题 1.5、1.8 及例 1.3，从方程得到
$$
(s-\lambda)Y(s)-c=\frac{1}{s-\lambda},
\qquad
Y(s)=\frac{c}{s-\lambda}+\frac{1}{(s-\lambda)^2}.
$$

直接用显式解时，被积函数为 $(c+t)e^{-(s-\lambda)t}$。令 $\sigma=s-\lambda>0$，在有限区间上将积分拆成常数项和 $t$ 项，再由例 1.6、1.7 取极限，得到 $c/\sigma+1/\sigma^2$，与方程给出的结果相同。

若 $s\le\lambda$，则当 $t\ge |c|+1$ 时，$c+t\ge 1$ 且 $e^{(\lambda-s)t}\ge 1$。因此被积函数 $(c+t)e^{(\lambda-s)t}$ 在该半轴上不小于 $1$，尾积分趋于 $+\infty$。无论初值 $c$ 取什么实数，原积分都恰在 $s>\lambda$ 时收敛。

</div>
