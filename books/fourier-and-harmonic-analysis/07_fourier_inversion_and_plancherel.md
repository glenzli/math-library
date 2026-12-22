# 第七章　Fourier 反演与 Plancherel 定理

上一章从函数算出频率函数。本章问两个不同的问题：已知全部频率，什么时候能用一个绝对收敛的积分找回原函数？没有这种绝对收敛时，能否至少在平方积分的意义下找回？

起点是同一个计算：先把频率函数乘上高斯因子再积分，所得结果恰是原函数的高斯平均。反演与 Plancherel 定理的区别，来自最后去掉高斯因子时所用的收敛方式不同。

## 7.1 去掉高斯权重之前，反变换总是可以算

沿用[第六章](06_real_line_fourier_transform_and_convolution.md)的 $\widehat f(\xi)=\int f(x)e^{-2\pi i x\xi}\,dx$ 和归一化高斯核
$$
\varphi_t(x)=t^{-1}e^{-\pi(x/t)^2},\qquad t>0 .
$$
对 $h\in L^1(\mathbb R)$，记 $\check h(x)=\int h(\xi)e^{2\pi i x\xi}\,d\xi$。它是正号指数给出的积分，尚未声称能反演所有 $\widehat f$。

**命题 7.1（高斯平均在 $L^p$ 中回到原函数）。** 若 $1\le p<\infty$、$f\in L^p(\mathbb R)$，则
$$
\|f*\varphi_t-f\|_p\longrightarrow0\qquad(t\downarrow0).
$$

**证明。** $\varphi_t(y)\,dy$ 是概率测度。由上一章的卷积存在性和 Young 不等式，对几乎处处的 $x$，可将 $f*\varphi_t-f$ 写成平均 $\int(f(x-y)-f(x))\varphi_t(y)\,dy$。对该平均运用概率测度上的 Hölder 不等式，再对 $x$ 积分并用 Tonelli，得到
$$
\|f*\varphi_t-f\|_p^p
\le \int_{\mathbb R}\varphi_t(y)\|\tau_yf-f\|_p^p\,dy .
$$
给定 $\varepsilon>0$，由平移连续性，可取 $\delta>0$ 使 $|y|<\delta$ 时右端待平均的量小于 $\varepsilon$。其余部分该量至多为 $(2\|f\|_p)^p$，而
$$
\int_{|y|\ge\delta}\varphi_t(y)\,dy
=\int_{|u|\ge\delta/t}e^{-\pi u^2}\,du\longrightarrow0 .
$$
所以右端上极限至多为 $\varepsilon$。令 $\varepsilon\downarrow0$ 即得结论。

**引理 7.2（在高斯权重下的反算）。** 若 $f\in L^1(\mathbb R)$、$t>0$，则每个 $x\in\mathbb R$ 都有
$$
\int_{\mathbb R}\widehat f(\xi)e^{-\pi t^2\xi^2}e^{2\pi i x\xi}\,d\xi
=(f*\varphi_t)(x).
$$
在这里取具体代表 $(f*\varphi_t)(x)=\int f(y)\varphi_t(x-y)\,dy$，它在每个 $x$ 都绝对收敛。

**证明。** 因 $\varphi_t$ 有界，右端逐点的绝对收敛由 $f\in L^1$ 得到。左端代入 $\widehat f$ 后，二重积分的可积主项为 $|f(y)|e^{-\pi t^2\xi^2}$，其积分等于 $\|f\|_1/t$，故 Fubini 定理适用。内层积分由上一章的高斯变换及换元 $u=t\xi$ 给出：
$$
\int_{\mathbb R} e^{-\pi t^2\xi^2}e^{2\pi i(x-y)\xi}\,d\xi
=t^{-1}e^{-\pi((x-y)/t)^2}=\varphi_t(x-y).
$$
于是交换积分后恰得到右端。

## 7.2 双方都可积时，原函数由绝对收敛积分给出

**定理 7.3（$L^1$ Fourier 反演）。** 设 $f\in L^1(\mathbb R)$，且 $\widehat f\in L^1(\mathbb R)$。则
$$
g(x)=\int_{\mathbb R}\widehat f(\xi)e^{2\pi i x\xi}\,d\xi
$$
定义连续函数 $g$，并且 $g=f$ 几乎处处。若给定的 $f$ 的代表在某个 $x_0$ 连续，则还有 $g(x_0)=f(x_0)$。

**证明。** 连续性来自带正号的 Fourier 积分中的支配收敛。由引理 7.2，
$$
\sup_{x\in\mathbb R}|(f*\varphi_t)(x)-g(x)|
\le \int_{\mathbb R}|\widehat f(\xi)|\,|e^{-\pi t^2\xi^2}-1|\,d\xi\longrightarrow0 .
$$
这里使用 $\widehat f\in L^1$，而右端与 $x$ 无关。另一方面，命题 7.1 给出 $f*\varphi_t\to f$ 于 $L^1$。任取有界闭区间 $I$，得到
$$
\int_I|f-g|
\le\|f-f*\varphi_t\|_1+|I|\sup_x|f*\varphi_t-g|\longrightarrow0 .
$$
所以 $f=g$ 在每个这样区间上几乎处处成立，取整数端点的递增区间可覆盖实线。若 $f$ 在 $x_0$ 连续，则可取趋于 $x_0$ 且每一点都满足 $f=g$ 的数列（全测集与每个非空区间相交）；由两函数在 $x_0$ 的连续性，得点态等式。

特别地，若两个 $L^1$ 函数的变换相同，则其差的 Fourier 变换是零，满足反演定理的可积条件，因此这两个函数几乎处处相等。反演定理并没有说任意 $L^1$ 输入的谱都可积；上一章的区间指示函数就是反例。

## 7.3 平方积分下的等距，不要求谱绝对可积

**引理 7.4（在 $L^1\cap L^2$ 上的能量恒等式）。** 若 $f\in L^1(\mathbb R)\cap L^2(\mathbb R)$，则 $\widehat f\in L^2(\mathbb R)$，并且 $\|\widehat f\|_2=\|f\|_2$。同一结论适用于正号积分 $\check f$。

**证明。** 固定 $t>0$。展开 $|\widehat f(\xi)|^2$ 的两个积分，再加上频率权重 $e^{-\pi t^2\xi^2}$。三重积分的绝对值由 $|f(x)||f(y)|e^{-\pi t^2\xi^2}$ 控制，积分有限（等于 $\|f\|_1^2/t$）。由 Fubini 与引理 7.2 中的高斯积分（更换指数符号不改变偶核），
$$
\begin{aligned}
\int_{\mathbb R}|\widehat f(\xi)|^2 e^{-\pi t^2\xi^2}\,d\xi
&=\int_{\mathbb R}\int_{\mathbb R} f(x)\overline{f(y)}\varphi_t(x-y)\,dy\,dx\\
&=\int_{\mathbb R} f(x)\overline{(f*\varphi_t)(x)}\,dx .
\end{aligned}
$$
命题 7.1 给出 $f*\varphi_t\to f$ 于 $L^2$；Cauchy–Schwarz 不等式使右端趋向 $\|f\|_2^2$。左端沿 $t\downarrow0$ 的序列由单调收敛定理趋于 $\int |\widehat f|^2$，先不预设这个极限有限。两端比较得它有限且等于 $\|f\|_2^2$。由于 $\check f(x)=\widehat f(-x)$，换元也给出正号积分的结论。

**定理 7.5（Plancherel 定理与 $L^2$ 反演）。** Fourier 积分在 $L^1\cap L^2$ 上的映射，唯一延拓为线性满射等距映射 $\mathcal F:L^2(\mathbb R)\to L^2(\mathbb R)$。它的逆 $\mathcal F^{-1}$ 是正号 Fourier 积分从 $L^1\cap L^2$ 的等距延拓。特别地，
$$
\|\mathcal F f\|_2=\|f\|_2,\qquad
\mathcal F^{-1}\mathcal Ff=\mathcal F\mathcal F^{-1}f=f
$$
对所有 $f\in L^2(\mathbb R)$ 成立；这些等式是在 $L^2$ 中的等式。

**证明。** $L^1\cap L^2$ 在 $L^2$ 中稠密：对任意 $f\in L^2$，截到 $[-n,n]$ 后由 Cauchy–Schwarz 可积，且这些截断在 $L^2$ 中趋于 $f$。由引理 7.4，任意趋向 $f$ 的 $L^1\cap L^2$ 逼近列的 Fourier 变换是 $L^2$ Cauchy 列。取其 $L^2$ 极限定义 $\mathcal F f$。两列的差在 $L^2$ 中趋零，其变换的差同样趋零，所以定义无关逼近列。极限保留线性和等距性，稠密性也保证延拓唯一。用相同方法延拓正号积分，记为 $\mathcal G$。

要证明 $\mathcal G\mathcal F=I$，先取 $f\in L^1\cap L^2$。设 $h_t(\xi)=\widehat f(\xi)e^{-\pi t^2\xi^2}$。它属于 $L^1\cap L^2$：$\widehat f$ 有界，乘上可积高斯后可积；而 $\widehat f\in L^2$，乘上模不超过 $1$ 的因子后仍平方可积。由支配收敛，$h_t\to\widehat f=\mathcal Ff$ 于 $L^2$。按引理 7.2，$\mathcal G h_t=\check h_t=f*\varphi_t$，又由命题 7.1，后者趋于 $f$ 于 $L^2$。因为 $\mathcal G$ 连续，得到 $\mathcal G\mathcal Ff=f$。再由稠密性，此等式延伸到整个 $L^2$。

令 $Rf(x)=f(-x)$。对 $L^1\cap L^2$ 输入直接换元可知正号变换等于先作负号变换再反射，也等于先反射再作负号变换。因 $R$ 连续，对 $L^2$ 延拓仍有 $\mathcal G=R\mathcal F=\mathcal FR$。因此 $\mathcal F\mathcal G=\mathcal G\mathcal F=I$。这证明了满射性与逆的表达；特别地也给出 $\mathcal F^2=R$。

**例 7.6（有 $L^2$ 变换，不意味着每个频率都有积分值）。** 取 $f(x)=(1+|x|)^{-3/4}$，则 $f\in L^2$ 而 $f\notin L^1$，由比较实幂积分即知。在 $\xi=0$ 处，原始 Fourier 积分的对称截断为
$$
\int_{-N}^N f(x)\,dx=8\bigl((1+N)^{1/4}-1\bigr),
$$
随 $N\to\infty$ 发散。但截断函数 $f_N=f\mathbf 1_{[-N,N]}$ 在 $L^2$ 中收敛，因此 $\widehat f_N$ 在 $L^2$ 中收敛到 $\mathcal F f$。两种说法不矛盾：$L^2$ 给出的是几乎处处等价类，并不为单个频率指定数值。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1（双侧指数函数的反演）。** 设 $a>0$，$f(x)=e^{-2\pi a|x|}$。分别积分正、负半轴，求 $\widehat f$，再用反演定理计算
$$
\int_{\mathbb R}\frac{a}{\pi(a^2+\xi^2)}e^{2\pi i x\xi}\,d\xi
$$
对各 $x\in\mathbb R$ 的值。指出为何这里可断言每一点的等式。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2（方波谱的平方积分）。** 对 $a>0$，取 $f=\mathbf 1_{[-a,a]}$。用 Plancherel 计算 $\|\widehat f\|_2^2$，进而求
$$
\int_{\mathbb R}\left(\frac{\sin u}{u}\right)^2du,
$$
其中被积函数在 $u=0$ 取连续延拓值。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3（跳点附近的高斯平均）。** 设 $a<b$，$f=\mathbf 1_{[a,b]}$。计算命题 7.1 中 $f*\varphi_t$ 在 $t\downarrow0$ 时的逐点极限：分别处理 $x\in(a,b)$、$x\notin[a,b]$、$x=a$ 或 $x=b$。为什么端点处的极限不依赖规定的 $f(a),f(b)$？

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4（卷积算子的精确范数）。** 设 $k\in L^1(\mathbb R)$。证明对任意 $f\in L^2(\mathbb R)$，有 $\mathcal F(f*k)=\widehat k\,\mathcal Ff$（在 $L^2$ 中）。进一步求 $T_k:f\mapsto f*k$ 作为 $L^2$ 上线性算子的算子范数，用 $\widehat k$ 表示，并说明如何逼近这个范数。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5（频率截断有强收敛，却没有算子范数收敛）。** 对 $R>0$，令
$$
P_R f=\mathcal F^{-1}\bigl(\mathbf 1_{[-R,R]}\mathcal Ff\bigr),\qquad f\in L^2(\mathbb R).
$$
证明 $P_R$ 是到子空间 $\{f\in L^2:\mathcal Ff=0\text{ 在 }[-R,R]\text{ 之外几乎处处}\}$ 的正交投影，并证明 $P_R f\to f$ 于 $L^2$ 对每个 $f$ 成立，但 $\|I-P_R\|_{L^2\to L^2}=1$ 对每个 $R>0$ 都成立。

</div>
