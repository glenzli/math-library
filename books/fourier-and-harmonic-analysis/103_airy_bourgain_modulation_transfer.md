# 第一百零三章 Airy 的调制分解、Bourgain 空间转移与低正则度时空界

前一章得到的是线性 Airy 波在完整整数周期上的六范数估计；在非线性色散问题中，经时间截断或外力驱动的函数并不精确停留在曲线 $\tau=n^3$ 上，而是在该曲线附近包含连续的调制。为了让线性时空估计适用于这样的函数，需要控制不同调制频率的叠加。本章定义与色散曲线匹配的 Bourgain 型 Hilbert 空间，从连续调制的叠加公式证明转移原则，并清楚地区分空间正则度损失、时间调制指数及其端点限制。

## 103.1 空间频率与连续时间的调制

空间 $\mathbb T$ 仍取归一测度 $dx/(2\pi)$，$u_n(t)=\int_{\mathbb T}u(x,t)e^{-inx}dx/(2\pi)$。时间变量 $t\in\mathbb R$，其 Fourier 采用酉规范
$$
\widetilde u(n,\tau)=\frac1{\sqrt{2\pi}}\int_\mathbb R e^{-it\tau}u_n(t)dt.
$$
记 $\langle r\rangle=(1+|r|^2)^{1/2}$。定义 Airy 的 Bourgain 型范数（用 $s,b$ 表示实指数）
$$
\boxed{\|u\|_{X^{s,b}}^2=
\sum_{n\in\mathbb Z}\int_{\mathbb R}
\langle n\rangle^{2s}\langle\tau-n^3\rangle^{2b}
|\widetilde u(n,\tau)|^2d\tau.}
$$
先对有限空间 Fourier 支撑且时间 Fourier 光滑紧支撑的测试类定义，再以它完成得到 Hilbert 空间。等价地用加权 $\ell^2_n L^2_\tau$ 描述 Fourier 数据：该测试类在加权空间稠密，可先截断有限空间频率及时间频率，再在紧频率区间光滑逼近（权在每个截断区间有界且有严格正下界）。

其中 $\sigma=\tau-n^3$ 称调制频率。线性波在连续时间 Fourier 意义下集中在 $\sigma=0$，但在全实时间上非零线性波一般不属于上述平方积分空间；我们使用加权范数控制具有连续调制的函数，而不把单条无限时长线性波当成 $X^{s,b}$ 元素。观察时间区间 $J$ 的时空六范数取 $dx\,dt/(2\pi)^2$ 的限制测度；当 $|J|=2\pi$ 时与上一章归一时空周期一致。

## 103.2 从线性波到调制叠加

对测试类使用时间反演并取 $\tau=n^3+\sigma$，写
$$
u(x,t)=\frac1{\sqrt{2\pi}}\int_\mathbb R e^{it\sigma}
\left(\sum_{n\in\mathbb Z} a_n(\sigma)e^{i(nx+n^3t)}\right)d\sigma,\qquad
a_n(\sigma)=\widetilde u(n,n^3+\sigma).
$$
当 $u$ 具有 $|n|\le N$ 的空间频率支撑时，每个固定 $\sigma$ 的括号内就是上一章的线性 Airy 波 $V_{a(\sigma)}$。因其时空波在 $t$ 的周期为 $2\pi$，对任意长度不超过 $2\pi$ 的区间 $J$，六范数不超过完整周期范数（非负六次幂积分）；额外因子 $e^{it\sigma}$ 为单位模，不改变六范数。于是由 Minkowski 积分不等式（$L^6$ 是 Banach 空间），
$$
\|u\|_{L^6(\mathbb T\times J)}
\le\frac{C_\epsilon N^\epsilon}{\sqrt{2\pi}}
\int_\mathbb R\left(\sum_n|a_n(\sigma)|^2\right)^{1/2}d\sigma.
$$
若 $b>1/2$，则 $\int\langle\sigma\rangle^{-2b}d\sigma<\infty$。对调制积分用 Cauchy–Schwarz，
$$
\int\|a(\sigma)\|_{\ell^2}d\sigma
\le\left(\int\langle\sigma\rangle^{-2b}d\sigma\right)^{1/2}
\left(\sum_n\int\langle\sigma\rangle^{2b}|a_n(\sigma)|^2d\sigma\right)^{1/2}.
$$
后半项恰为 $\|u\|_{X^{0,b}}$。所以
$$
\boxed{\|u\|_{L^6(\mathbb T\times J)}\le C_{\epsilon,b}N^\epsilon
\|u\|_{X^{0,b}},\qquad |J|\le2\pi,\quad b>1/2.}
$$
该转移常数不依赖于时间区间的起点；这得益于整数 Airy 波的完整周期估计以及调制因子的单位模，而不是假设截断时间本身是周期函数。

## 103.3 去掉空间频率截断

令 $s>0$，选择 $0<\epsilon<s$。将任意测试函数按空间 Fourier 频率正交拆分 $u=\sum_{j\ge0}u_j$：$j=0$ 为 $|n|\le1$，$j\ge1$ 为 $2^{j-1}<|n|\le2^j$。对每个 $u_j$ 使用上一节的 $N=2^j$ 界，并由 $L^6$ 三角不等式和 Cauchy–Schwarz，
$$
\begin{aligned}
\|u\|_{L^6(\mathbb T\times J)}
&\le C_{\epsilon,b}\sum_{j\ge0}2^{\epsilon j}\|u_j\|_{X^{0,b}}\\
&\le C_{\epsilon,b}\left(\sum_{j\ge0}2^{-2(s-\epsilon)j}\right)^{1/2}
\left(\sum_{j\ge0}2^{2sj}\|u_j\|_{X^{0,b}}^2\right)^{1/2}.
\end{aligned}
$$
最后一个加权平方和与 $X^{s,b}$ 范数平方相比较，因为每个频段上 $\langle n\rangle^{2s}$ 与 $2^{2sj}$ 只差依赖 $s$ 的固定乘法常数；频段互不交叠。几何级数有限，得到
$$
\boxed{\|u\|_{L^6(\mathbb T\times J)}\le C_{s,b}\|u\|_{X^{s,b}},
\qquad s>0,\quad b>1/2,\quad |J|\le2\pi .}
$$
由稠密性，此估计将测试类连续延拓到整个 $X^{s,b}$，并在 $J$ 上定义一致的 $L^6$ 代表（不同区间的重叠部分因取同一测试逼近列，极限一致）。这里仅消除了频率截断，用少量空间正则度吸收了上一章的 $N^\epsilon$ 损失。它没有证明 $s=0$ 的无截断六范数界。

例如对三个函数 $u,v,w\in X^{s,b}$，Hölder 给
$$
\|uvw\|_{L^2(\mathbb T\times J)}
\le C_{s,b}^3\|u\|_{X^{s,b}}\|v\|_{X^{s,b}}\|w\|_{X^{s,b}}.
$$
但若非线性项还含空间导数，导数损失必须单独控制；该乘积估计没有直接给出任意非线性色散方程的解存在性。

## 103.4 连续时间迹及 $b=1/2$ 的限制

上述调制分解还提供一个独立有用的时间迹定理。对于任意实 $s$，设 $H^s(\mathbb T)$ 的范数平方为 $\sum_n\langle n\rangle^{2s}|\widehat v(n)|^2$。每个时间因子 $e^{it(n^3+\sigma)}$ 不改变空间加权 $\ell^2$ 范数，所以对测试函数逐项积分得
$$
\sup_t\|u(\cdot,t)\|_{H^s}\le
\frac1{\sqrt{2\pi}}\int
\left(\sum_n\langle n\rangle^{2s}|a_n(\sigma)|^2\right)^{1/2}d\sigma
\le C_b\|u\|_{X^{s,b}}\quad(b>1/2).
$$
测试类的时间曲线连续；通过范数估计作一致时间逼近，得到连续嵌入 $X^{s,b}\hookrightarrow C_b(\mathbb R;H^s(\mathbb T))$。这一步使用了 $\ell^2$ 中的 Minkowski 与调制 Cauchy–Schwarz，未借用六范数界。

对于这一时间迹嵌入，临界 $b=1/2$ 的确失败。仅取空间频率 $n=0$，令 $0\le\chi\le1$ 光滑截断、$|r|\le1$ 时取一、$|r|\ge2$ 时为零，定义
$$
\widetilde u_N(0,\tau)=(1+\tau^2)^{-1/2}\chi(\tau/N)
$$
且其他频率为零。记 $K_N=\int(1+\tau^2)^{-1/2}\chi(\tau/N)d\tau$，则 $K_N\to\infty$（至少对数发散）。其 $X^{s,1/2}$ 范数平方
$$
\int (1+\tau^2)^{-1/2}\chi(\tau/N)^2d\tau\le K_N,
$$
但 $u_N(\cdot,0)$ 是常数 $K_N/\sqrt{2\pi}$，$H^s$ 范数平方为 $K_N^2/(2\pi)$。所以迹范数比至少 $\sqrt{K_N/(2\pi)}\to\infty$，不可能存在临界时间迹的统一有界映射。这说明本章从调制 $L^1$ 控制得到的时间连续性条件具有真正的端点障碍；至于六范数转移能否以其他方法在更低 $b$ 范围获得加强，不由此反例决定。

## 习题

<div data-mb-exercise="ch103-ex01">

写出连续调制分解，说明对于任意长度不超过 $2\pi$ 的时间窗，线性 Airy 的完整周期六范数界如何仍适用。

</div>
<div data-mb-exercise="ch103-ex02">

用 Minkowski 与调制 Cauchy–Schwarz 证明带频率截断的 $X^{0,b}$ 六范数转移原则。

</div>
<div data-mb-exercise="ch103-ex03">

利用二进频段和平方和控制去掉空间频率截断，明确空间指数 $s>0$ 怎样吸收 $N^\epsilon$。

</div>
<div data-mb-exercise="ch103-ex04">

证明 $b>1/2$ 时从 $X^{s,b}$ 到连续时间 $H^s$ 轨道的嵌入，说明如何通过稠密试验类定义一般轨道。

</div>
<div data-mb-exercise="ch103-ex05">

构造 $b=1/2$ 的时间迹反例，说明它为什么并不自动否定某个更精细的临界六范数估计。

</div>

[本章习题解答](SOLUTIONS.md#第一百零三章)
