# 第六章　实线上的 Fourier 变换与卷积

圆周上的函数用整数频率展开；离开周期条件，实线上的频率参数不再只取整数。还能保留什么？对可积函数，可以直接用每个实频率的复指数作积分。这样得到的频率函数一定连续，并且走到很远的频率时趋于零。实线上的局部平均也能转到频率一侧，此时积分卷积变成逐点相乘。

本章的积分与函数空间都使用实线上的 Lebesgue 测度 $dx$，不再用圆周上的归一化测度。函数可以取复值；$L^p$ 函数按几乎处处相等识别。

## 6.1 从平移连续性开始

记 $\tau_h f(x)=f(x-h)$，其中 $h\in\mathbb R$。换元表明 $\|\tau_h f\|_p=\|f\|_p$。下一步要说明的是，即使 $f$ 没有连续的代表，小平移在积分范数下仍只有小误差。

**引理 6.1（实线上的稠密性与平移连续性）。** 对 $1\le p<\infty$，连续紧支撑函数 $C_c(\mathbb R)$ 在 $L^p(\mathbb R)$ 中稠密。且对每个 $f\in L^p(\mathbb R)$，
$$
\lim_{h\to 0}\|\tau_h f-f\|_p=0 .
$$

**证明。** 先说明区间的指示函数为何足够。给定 $f\in L^p$，把它截断到 $[-R,R]$ 内且 $|f|\le R$ 的部分，其余取零。当 $R\to\infty$ 时，截断在 $L^p$ 中趋于 $f$，因为被舍去部分的 $p$ 次方由可积的 $|f|^p$ 控制。对所得的有界有限支撑函数，把实部、虚部在有界值域上分成宽度很小的区间，换成有限级台阶值。支撑在有限测度区间内，点态近似误差的统一上界因此给出任意小的 $L^p$ 误差。于是只需逼近可测有界集的指示函数。

设 $E$ 是这样的集合，给定 $\varepsilon>0$。由 Lebesgue 外测度的区间覆盖定义，可取可数开区间覆盖 $E$，总长度小于 $|E|+\varepsilon/2$。开并集 $O$ 满足 $|O\setminus E|<\varepsilon/2$。有限个最先的区间之并 $O_N$ 递增到 $O$，而 $O$ 测度有限，故可选 $N$ 使 $|O\setminus O_N|<\varepsilon/2$。于是 $|E\triangle O_N|<\varepsilon$，$L^p$ 误差为 $(|E\triangle O_N|)^{1/p}$。有限区间并的指示函数（不计端点）是若干互不重叠的有界区间指示函数之和。在每个区间的两个端点附近，用宽度趋零的连续线段把 $0$ 与 $1$ 接起来，得到紧支撑连续逼近：误差不超过 $1$，且只在总长度趋零的端点邻域内出现。有限线性组合保留任意精度，得所需稠密性。

若 $g\in C_c(\mathbb R)$，它在实线上一致连续，且对 $|h|\le1$，$\tau_h g-g$ 的支撑留在一个共同的有界区间中。所以一致误差趋零也使 $L^p$ 误差趋零。对一般 $f$，取这样的 $g$ 使 $\|f-g\|_p$ 任意小，再用
$$
\|\tau_h f-f\|_p\le 2\|f-g\|_p+\|\tau_h g-g\|_p
$$
即可。

## 6.2 从可积函数得到频率函数

**定义 6.2（实线 Fourier 变换）。** 对 $f\in L^1(\mathbb R)$，定义
$$
\widehat f(\xi)=\int_{\mathbb R} f(x)e^{-2\pi i x\xi}\,dx,\qquad \xi\in\mathbb R.
$$
每个 $\xi$ 的积分都绝对收敛，且只依赖 $f$ 的几乎处处等价类。下文反演时将使用符号相反的指数 $e^{2\pi i x\xi}$；两式的积分前都不再加归一化系数。

**命题 6.3（有界性与变换规则）。** 若 $f\in L^1$，则 $\widehat f$ 在 $\mathbb R$ 上连续，$\|\widehat f\|_\infty\le\|f\|_1$，且 $\widehat f(0)=\int f$。对 $h,b\in\mathbb R$ 和 $s>0$，
$$
\begin{aligned}
\widehat{\tau_h f}(\xi)&=e^{-2\pi i h\xi}\widehat f(\xi),\\
\widehat{e^{2\pi i b(\cdot)}f}(\xi)&=\widehat f(\xi-b),\\
\widehat{f(\,\cdot\,/s)}(\xi)&=s\,\widehat f(s\xi).
\end{aligned}
$$

**证明。** 指数因子的模为 $1$，直接给出范数界；取 $\xi=0$ 得积分。在 $\xi$ 变动时被积函数逐点连续，由同一个可积函数 $|f|$ 控制，故由支配收敛定理得到连续性。第一式用 $x=u+h$ 换元并提出不依赖 $u$ 的因子；第二式合并两个指数；第三式用 $x=su$ 换元，$dx=s\,du$。这三种输入都在 $L^1$ 内，由换元或指数模为 $1$ 可见。

**定理 6.4（Riemann–Lebesgue 引理）。** 若 $f\in L^1(\mathbb R)$，则 $\widehat f(\xi)\to0$ 当 $|\xi|\to\infty$。

**证明。** 对 $\xi\ne0$，令 $h=1/(2\xi)$，使 $e^{-2\pi i h\xi}=-1$。因此 $\widehat{f-\tau_h f}(\xi)=2\widehat f(\xi)$，而命题 6.3 给出
$$
2|\widehat f(\xi)|\le\|f-\tau_h f\|_1 .
$$
当 $|\xi|\to\infty$ 时 $h\to0$，右端由引理 6.1 趋零。证明用的是高频下半个振荡周期所对应的短平移，不需要 $f$ 可微或在某一点连续。

## 6.3 卷积的范数界与乘法公式

**定义 6.5（实线卷积）。** 对 $f\in L^p(\mathbb R)$、$k\in L^1(\mathbb R)$，其中 $1\le p<\infty$，在绝对可积的 $x$ 处定义
$$
(f*k)(x)=\int_{\mathbb R} f(x-y)k(y)\,dy .
$$
允许在例外零测集上任意取值。以下命题验证它确实几乎处处有定义，且不依赖所选代表。

**命题 6.6（$L^1$ 核的 Young 不等式与卷积定理）。** 对上述 $f,k$，卷积在几乎处处绝对收敛，并满足
$$
\|f*k\|_p\le \|f\|_p\|k\|_1 .
$$
若 $p=1$，则在每个 $\xi\in\mathbb R$ 都有
$$
\widehat{f*k}(\xi)=\widehat f(\xi)\widehat k(\xi).
$$

**证明。** 若 $\|k\|_1=0$，$k=0$ 几乎处处，卷积为零。否则，在 $y$ 上用概率测度 $d\mu(y)=|k(y)|\,dy/\|k\|_1$。由 Tonelli 定理及平移不变性，
$$
\int_{\mathbb R}\int_{\mathbb R}|f(x-y)|^p\,d\mu(y)\,dx=\|f\|_p^p.
$$
因此内层积分对几乎每个 $x$ 有限；在概率空间上，$\bigl(\int|f(x-y)|\,d\mu(y)\bigr)^p\le\int |f(x-y)|^p\,d\mu(y)$（$p=1$ 时为等式，$p>1$ 时由 Hölder）。故卷积绝对收敛，并且模的 $p$ 次方不超过 $\|k\|_1^p\int |f(x-y)|^p\,d\mu(y)$。对 $x$ 积分得到不等式。改变 $f$ 或 $k$ 的代表只产生一个在相应范数中为零的差，对该差使用同一估计即可；卷积的等价类因此不变。

若 $p=1$，二重积分的绝对值由 $|f(x-y)k(y)|$ 控制，其积分为 $\|f\|_1\|k\|_1$。用 Fubini 定理交换积分，再令 $u=x-y$，得
$$
\begin{aligned}
\widehat{f*k}(\xi)
&=\int_{\mathbb R} k(y)\int_{\mathbb R} f(x-y)e^{-2\pi i x\xi}\,dx\,dy\\
&=\int_{\mathbb R} k(y)e^{-2\pi i y\xi}\,dy
  \int_{\mathbb R} f(u)e^{-2\pi i u\xi}\,du.
\end{aligned}
$$

## 6.4 一个在两侧都能算出来的函数

**例 6.7（归一化的高斯函数）。** 令 $\varphi(x)=e^{-\pi x^2}$。则 $\int_{\mathbb R}\varphi(x)\,dx=1$，并且 $\widehat\varphi(\xi)=e^{-\pi \xi^2}$。

先用 Tonelli 定理把正积分的平方写成二维积分，再用极坐标（Jacobian 为 $r$）：
$$
\left(\int_{\mathbb R}e^{-\pi x^2}\,dx\right)^2
=2\pi\int_0^\infty e^{-\pi r^2}r\,dr=1.
$$
原积分为正，故取正根。在 Fourier 积分中对 $\xi$ 求导合法，因为差商的模由可积的 $2\pi |x|\varphi(x)$ 控制。用 $\varphi'(x)=-2\pi x\varphi(x)$，再用实变量积分分部，
$$
\frac{d}{d\xi}\widehat\varphi(\xi)
=i\int_{\mathbb R}\varphi'(x)e^{-2\pi i x\xi}\,dx
=-2\pi\xi\widehat\varphi(\xi).
$$
分部积分可先在有限区间上进行；其两端项因 $\varphi(x)\to0$ 而消失，被积项也都绝对收敛。乘以 $e^{\pi \xi^2}$ 后导数为零，而 $\widehat\varphi(0)=1$，因而得到所求。

对 $t>0$ 缩放，令 $\varphi_t(x)=t^{-1}\varphi(x/t)$。它非负、积分仍为 $1$，且 $\widehat{\varphi_t}(\xi)=e^{-\pi t^2\xi^2}$。当 $t$ 很小时，$\varphi_t$ 的质量集中在原点附近；在频率一侧，相应的高斯因子趋于 $1$。下一章将从这两件事推出反演公式。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1（可积的输入，变换未必可积）。** 固定 $a>0$，求 $f=\mathbf 1_{[-a,a]}$ 的 Fourier 变换，包含 $\xi=0$ 处的值。证明 $\widehat f$ 不属于 $L^1(\mathbb R)$，尽管它在无穷远趋于零。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2（两个方形脉冲卷成三角形）。** 令 $f=\mathbf 1_{[-1/2,1/2]}$。直接计算 $f*f$，再用卷积公式求这个卷积的 Fourier 变换，并注明 $\xi=0$ 处的值。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3（移动、缩放和乘复指数）。** 给定 $a,b\in\mathbb R$、$s>0$，令 $f(x)=e^{2\pi i bx}e^{-\pi((x-a)/s)^2}$。求 $\widehat f$，明确频率平移后相位因子中的自变量。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4（两个高斯核卷积后的宽度）。** 对 $s,t>0$，用配方直接证明 $\varphi_s*\varphi_t=\varphi_{\sqrt{s^2+t^2}}$。再比较两侧的 Fourier 变换；不要预先使用反演或变换的单射性。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5（一个导数换来一个衰减因子）。** 设 $f$ 在每个有界闭区间上绝对连续，且 $f,f'\in L^1(\mathbb R)$，其中 $f'$ 是几乎处处导数。先证明 $f(x)$ 在两端都趋于零，再证明 $\widehat{f'}(\xi)=2\pi i \xi\widehat f(\xi)$，并给出 $\xi\ne0$ 的显式衰减界。

</div>
