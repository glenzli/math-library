# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 在 $0\le t\le2$，所引用的值 $x(t-2)$ 恒为 $1$，所以由 $x(0)=1$ 得 $x(t)=1-t$。特别地，$x(2)=-1$。在 $2\le t\le4$，令 $r=t-2$，上一段给出 $x(t-2)=1-r$。因此

$$
x(t)=-1+\int_0^r(-1+s)\,ds=-1-r+\frac{r^2}{2}.
$$

取 $r=2$ 得 $x(4)=-1$。在 $2$ 左侧导数为 $-1$，右侧导数为 $-1+r$ 在 $r=0$ 的值，同为 $-1$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 两份历史在 $\theta=0$ 都取 $0$，因此两解的初值都是 $0$。两份历史在 $\theta=-1$ 也都取 $0$，于是右导数都是 $0$。零历史产生零解。在 $0\le t\le1$，另一条解的导数是 $\psi(t-1)=t(1-t)$，故两解之差为

$$
x^\psi(t)-x^\phi(t)=\int_0^t s(1-s)\,ds=\frac{t^2}{2}-\frac{t^3}{3}.
$$

在 $t=1$ 该差为 $1/6$。即使同时指定当下读数和当下的右导数，两端之间的历史仍会改变后续轨迹。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 负时间部分的导数在 $0$ 的左极限为 $\phi'(0)$，非负时间部分的导数在 $0$ 的右极限为 $-a\phi(0)+g(\phi(-\tau))$。若解整体连续可微，两值必相等。反过来，若两值相等，解在 $0$ 的左右差商趋于同一极限，故导数存在，左右的连续导数也在此接合。其余正时间接缝已经由定理 1.2 处理。

对 $a=0$、$g(y)=e y$、$\tau=1$，取 $\phi(\theta)=e^\theta$，则 $\phi'(0)=1=e\phi(-1)$，相容。事实上延拓 $x(t)=e^t$ 满足方程。取 $\phi\equiv1$，则左导数为 $0$，而右导数为 $e$，故不相容。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 此时 $x'(t)=-a x(t)$，非负时间解为 $e^{-at}\phi(0)$。因此

$$
(T(t)\phi)(\theta)=
\begin{cases}
\phi(t+\theta),&t+\theta<0,\\
e^{-a(t+\theta)}\phi(0),&t+\theta\ge0.
\end{cases}
$$

对 $0\le t\le\tau$，两段的绝对值都至多为 $\|\phi\|_\infty$，而在 $\theta=-t$ 处取值 $\phi(0)$。选 $\phi\equiv1$ 得到算子范数恰为 $1$。对 $t\ge\tau$，整个窗落在非负时间，最大的指数因子在 $\theta=-\tau$ 取得，等于 $e^{-a(t-\tau)}$。仍取 $\phi\equiv1$ 可达这个上界，故这就是算子范数。在 $t=\tau$，后一个公式给出 $1$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 在 $[0,1]$ 上，右端读取全为 $0$ 的历史，故 $x'=0$，由 $x(0)=0$ 得 $x=0$。若解截至整数时刻 $k$ 仍全为 $0$，在 $[k,k+1]$ 上读到的值仍为零，因此此段的导数为 $0$。归纳得整体零解，定理 1.2 保证唯一性。

对无延迟的问题，恒零函数和 $y(t)=t^2/4$ 都满足初值，且后一函数在 $t\ge0$ 满足 $y'(t)=t/2=\sqrt{|y(t)|}$。此时积分的外力 $g(y(s))$ 依赖同段内尚未求出的 $y(s)$，所以不能从一条已知的前段轨迹递推出同段解。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 令 $h=\log 2$。这里 $a=3$、$L=1$，于是条件为 $3-\eta\ge e^{\eta h}$。在 $\eta=1$ 取等式，故由定理 2.1 的严格递减性，此为该估计允许的最大指数。设 $d=\|\phi\|_\infty$，把另一历史取成恒零。由 (2.2)，

$$
|x(2h)|\le e^{-2h}d=\frac14d,qquad
\|x_{2h}\|_\infty\le e^{-h}d=\frac12d.
$$

后一个上界由时间窗左端的最早时间 $h$ 决定。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 实变量的特征函数为 $\Delta(\lambda)=\lambda+2-3e^{-\lambda}$，导数 $1+3e^{-\lambda}$ 严格为正。又有 $\Delta(0)=-1$ 和 $\Delta(1)=3-3/e>0$，故存在唯一正实根 $\lambda_*$，且 $0<\lambda_*<1$。

对任意 $\varepsilon>0$，取历史 $\phi(\theta)=\varepsilon e^{\lambda_*\theta}$，其中 $-1\le\theta\le0$。由于 $\lambda_*>0$，范数恰为 $\varepsilon$。代入方程得到解 $x(t)=\varepsilon e^{\lambda_*t}$，因为 $\lambda_*=-2+3e^{-\lambda_*}$。该解振幅趋于无穷，尽管 $\varepsilon$ 可任意小。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 令 $\omega=\pi/2$。由 $\cos(\omega(t-1))=\sin(\omega t)$ 和 $\sin(\omega(t-1))=-\cos(\omega t)$，两条三角函数的导数分别等于方程要求的右端。它们在 $[-1,0]$ 上连续，因而分别是对应历史产生的唯一解。若两份历史的线性组合恒零，在 $\theta=0$ 求值得到余弦系数为零，再在 $\theta=-1$ 求值得到正弦系数为零。

任一非零线性组合可写成 $R\cos(\omega t-\alpha)$，其中 $R>0$。若 $P>0$ 是周期，取一个使 $\omega t-\alpha$ 为 $2\pi$ 整数倍的非负 $t$，得到 $\cos(\omega P)=1$，所以 $\omega P$ 必是 $2\pi$ 的正整数倍。最小这样的 $P$ 是 $4$，代入可见它确为周期。令 $R$ 任意小仍能得到不趋于零的解，故零解不指数稳定。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 对正延迟 $\tau$ 记 $f_\tau(\eta)=a-\eta-L e^{\tau\eta}$。若 $0<\tau_1<\tau_2$，由于 $L>0$ 且 $\eta_*(\tau_1)>0$，有 $f_{\tau_2}(\eta_*(\tau_1))<f_{\tau_1}(\eta_*(\tau_1))=0$。另一方面 $f_{\tau_2}(0)>0$，故其唯一零点严格小于 $\eta_*(\tau_1)$。

等式给出

$$
0<\tau\eta_*(\tau)=\log\left(\frac{a-\eta_*(\tau)}{L}\right)\le \log(a/L).
$$

所以 $\eta_*(\tau)\to0$。将此极限代入右侧的对数式，得 $\tau\eta_*(\tau)\to\log(a/L)$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 写 $f(u)=u/(1+|u|)$。当 $u\ne0$ 时，分 $u$ 的正负求导都给出 $f'(u)=1/(1+|u|)^2$，而从差商 $f(u)/u=1/(1+|u|)$ 得 $f'(0)=1$。所以由中值定理，$f$ 的 Lipschitz 常数可取 $1$，平移后的 $g$ 也一样。令 $c=1/2$，则 $g(c)=1=2c$，这是一个平衡。由于 $2>1$，定理 2.1 保证它唯一。

在 $\eta=1/2$ 时，$a-\eta=3/2>\sqrt 2=e^{\eta\tau}$，所以 (2.1) 成立。记 $\bar c(\theta)=1/2$，便有对所有 $t\ge0$ 的估计

$$
\|T(t)\phi-\bar c\|_\infty\le e^{-(t-\log 2)_+/2}\|\phi-\bar c\|_\infty.
$$

</div>
