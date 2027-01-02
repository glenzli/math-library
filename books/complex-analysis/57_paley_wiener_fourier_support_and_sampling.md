# 第五十七章　Paley–Wiener 有限频带与等距采样

Paley–Wiener 定理给出 Fourier 频谱的紧支撑与整函数指数型之间的对应关系。有限频带上的 Fourier 逆变换可直接延拓为指数型整函数；反过来，须利用整函数在复平面中的增长控制，并结合分布配对与积分路径平移来证明频谱支撑条件。有限频带上的正交 Fourier 展开进一步导出等距采样公式和相应的 Parseval 恒等式。

## 57.1 实轴有界整函数的频谱支集

在本章采用 $\widehat u(\xi)=\int_{\mathbb R}e^{-ix\xi}u(x)\,dx$ 和逆变换的因子 $1/(2\pi)$，于是 $\|u\|_2^2=(2\pi)^{-1}\|\widehat u\|_2^2$。沿用上一章的指数型至多 $A$ 的定义。

**引理 57.1（频谱支集的分布配对判据）。** 若整函数 $f$ 的指数型至多 $A$、实轴限制同时在 $L^\infty\cap L^2$，则其 Fourier 变换在 $[-A,A]$ 外几乎处处为零。

**证明。** 设 $\psi\in C_c^\infty((A,\infty))$，选取 $a>A$ 使得其支集包含于 $[a,\infty)$。Fourier 配对可表示为
$$
 \int_{\mathbb R}\widehat f(\xi)\psi(\xi)\,d\xi
  =\int_{\mathbb R}f(x)\widehat\psi(x)\,dx,
 \qquad
 \widehat\psi(z)=\int_{\mathbb R}e^{-iz\xi}\psi(\xi)\,d\xi .
$$
此处采用不含复共轭的分布配对。上述等式可先对 Schwartz 函数验证，再由 $L^2$ 连续性延拓到此处。测试函数具有紧支集，故 $\widehat\psi(z)$ 为整函数。对 $y\ge0$，
$$
 \widehat\psi(x-iy)=\int e^{-ix\xi}e^{-y\xi}\psi(\xi)\,d\xi .
$$
当 $|x|$ 较大时，对 $\xi$ 分部积分 $N$ 次；每次微分作用于 $e^{-y\xi}$ 时产生一个因子 $y$，而支集上的指数因子不超过 $e^{-ay}$。当 $|x|$ 较小时，直接估计积分。合并两部分得到
$$
 |\widehat\psi(x-iy)|\le C_{\psi,N}(1+y)^N e^{-ay}(1+|x|)^{-N}.
$$
另一方面，由定理 56.3 得 $|f(x-iy)|\le M e^{Ay}$，其中 $M$ 是实轴模界。固定 $y$，在顶点为 $-R,R,R-iy,-R-iy$ 的矩形上，对整函数 $f(z)\widehat\psi(z)$ 应用 Cauchy 定理。两条竖直边界的积分在 $R\to\infty$ 时趋于零，因为上述两个估计在 $0\le -\operatorname{Im}z\le y$ 内一致控制 $\operatorname{Re}z=\pm R$ 上的衰减。因此原积分等于下方水平直线上的积分：
$$
 \int f(x)\widehat\psi(x)\,dx=\int f(x-iy)\widehat\psi(x-iy)\,dx .
$$
当 $N>1$ 时，右侧积分的绝对值至多为 $C'M(1+y)^N e^{-(a-A)y}$。令 $y\to\infty$，得到该配对为零。对支集包含于 $(-\infty,-A)$ 的测试函数，将积分直线向上平移，负频率对应的指数因子亦衰减。由 $L^2$ 函数作为分布在开集上的唯一性，即得所述频谱支集结论。

## 57.2 平方可积的 Paley–Wiener 定理

**定理 57.2（有限频带与指数型整函数）。** 给定 $A\ge0$。对 $u\in L^2(\mathbb R)$，下列两条等价：

1. $\widehat u$ 在 $[-A,A]$ 外几乎处处为零。
2. 存在指数型至多 $A$ 的整函数 $F$，其在实轴的限制几乎处处等于 $u$。

若存在这样的整函数，它唯一，并可用下式写出：
$$
 F(z)=\frac1{2\pi}\int_{-A}^A e^{iz\xi}\widehat u(\xi)\,d\xi .
$$
这是 Paley–Wiener 理论的一维平方可积形式，早期系统来源见 [Paley 和 Wiener 的著作](https://books.google.com/books?id=lF2X-lgODlQC)。此处的指数型定义允许任意小的指数余量，不预先要求复平面的精确竖直增长界。

**证明。** 先设频谱条件成立。当 $A>0$ 时，有限区间上的平方可积函数亦绝对可积。由于频率变量有界，逆变换积分可在复平面任意紧集上关于 $z$ 逐次微分任意阶，从而定义整函数。由 Cauchy–Schwarz 不等式得
$$
 |F(x+iy)|\le \frac{\sqrt{2A}}{2\pi}\|\widehat u\|_2 e^{A|y|}.
$$
Fourier 逆变换的 $L^2$ 唯一性说明其实轴限制等于 $u$；因此满足第二条。当 $A=0$，所谓频谱只能支撑在零测集 $\{0\}$ 上，$u=0$，取零整函数即可。若两个整函数在实轴几乎处处一致，则连续性使它们在实轴上处处一致，再由恒等定理得唯一性。

反设第二条条件成立。连续且平方可积的实轴限制不必有界，因此先在实变量上进行光滑化。取支集包含于 $[-1,1]$ 的非负函数 $\chi\in C_c^\infty(\mathbb R)$，且其积分为一，定义 $\chi_\delta(t)=\delta^{-1}\chi(t/\delta)$ 及
$$
 F_\delta(z)=\int \chi_\delta(t)F(z-t)\,dt .
$$
积分区域紧，局部可逐项微分，所以 $F_\delta$ 仍为整函数。对任何指数余量 $\eta>0$，有 $|z-t|\le |z|+|t|$，故
$$
 |F_\delta(z)|\le C_\eta e^{(A+\eta)|z|}
                 \int|\chi_\delta(t)|e^{(A+\eta)|t|}\,dt .
$$
故每个固定的 $\delta$ 均保持原有指数型。在实轴上，$F_\delta$ 是 $u$ 与光滑核的卷积，Young 不等式保证其平方可积；Cauchy–Schwarz 不等式给出全局模界 $\|\chi_\delta\|_2\|u\|_2$。由引理 57.1，$\widehat F_\delta$ 在所给区间外几乎处处为零。令 $\delta\downarrow0$，由近似恒等式性质得 $F_\delta\to u$ 于 $L^2$；应用 Plancherel 定理，Fourier 变换亦在 $L^2$ 中收敛。频谱支集包含于固定闭区间的 $L^2$ 子空间是闭子空间，故 $\widehat u$ 在该区间外亦几乎处处为零。

## 57.3 有限频带空间的正交展开与采样

记 $\mathrm{PW}_A$ 为满足上一节等价条件的 Hilbert 空间，取实轴平方可积范数，并利用唯一整延拓定义各元素的点值。以下设 $A>0$。定义
$$
 K_w(z)=\frac1{2\pi}\int_{-A}^A e^{i(z-\bar w)\xi}\,d\xi
       =\frac{\sin(A(z-\bar w))}{\pi(z-\bar w)}
$$
并在分母为零处取解析极限。因为实轴上的 $K_w$ 的 Fourier 变换是 $1_{[-A,A]}(\xi)e^{-i\bar w\xi}$，所以 Plancherel 给出 $\langle F,K_w\rangle=F(w)$（内积对第一项线性）。因此
$$
 \|K_w\|_2^2=\frac1{2\pi}\int_{-A}^A e^{-2\operatorname{Im}(w)\xi}\,d\xi ,
$$
这是点值泛函范数的平方，且 Cauchy–Schwarz 的等号由 $K_w$ 自身取得。

**定理 57.3（等间距采样及 Parseval 等式）。** 令 $x_k=k\pi/A$、$k\in\mathbb Z$。对 $F\in\mathrm{PW}_A$，
$$
 F(z)=\sum_{k\in\mathbb Z}F(x_k)\frac{\sin(A(z-x_k))}{A(z-x_k)},
 \qquad
 \|F\|_2^2=\frac{\pi}{A}\sum_k|F(x_k)|^2 .
$$
级数按有限对称部分和取极限，在实轴 $L^2$、整个实轴上的一致范数以及复平面每个紧集上的一致范数中都收敛。

**证明。** 在频带 $[-A,A]$ 上，正交归一 Fourier 基可取
$$
 e_k(\xi)=(2A)^{-1/2}e^{-ik\pi\xi/A},\qquad k\in\mathbb Z .
$$
对频谱 $\widehat F$，其第 $k$ 个系数为
$$
 c_k=(2A)^{-1/2}\int_{-A}^A\widehat F(\xi)e^{ix_k\xi}\,d\xi
      =\frac{2\pi}{\sqrt{2A}}F(x_k).
$$
对该正交基的有限部分和逐项作 Fourier 逆变换，即得采样公式的有限部分和。由基的完备性及 Fourier 级数的 Parseval 等式，频谱的部分和在 $L^2$ 中收敛，且 $\|\widehat F\|_2^2=\sum|c_k|^2$；再由 Plancherel 定理得实轴范数恒等式及 $L^2$ 收敛。对任一平方可积的误差项 $G$，若其仍属于 $\mathrm{PW}_A$，则由点值估计得 $|G(z)|\le\|G\|_2\|K_z\|_2$。核范数 $\|K_z\|_2$ 在复平面每个紧集上一致有界，且在全实轴上恒为 $\sqrt{A/\pi}$，故 $L^2$ 收敛同时蕴含所述两种一致收敛。

由于本章采用角频率，采样间距为 $\pi/A$，而非 $1/A$。应用本定理时必须验证频谱具有固定的有限支撑区间；实轴平方可积性本身并不充分。

## 习题

<div data-mb-exercise="ch57-ex01">

**57.1　一个采样基函数的能量。** 对 $A>0$，令 $F(z)=\sin(Az)/(Az)$，在原点取连续极限。求实轴 Fourier 变换、$L^2$ 范数平方与全部 $k\pi/A$ 上的采样值。

</div>

<div data-mb-exercise="ch57-ex02">

**57.2　点值泛函的范数。** 对 $w=x+iy$，求 $\mathrm{PW}_A$ 中点值泛函的精确范数，给出达到上界的非零函数，并计算 $y\to0$ 时的极限。

</div>

<div data-mb-exercise="ch57-ex03">

**57.3　调制与最小指数型。** 对 $F(z)=\sin(Az)/(Az)$ 及实数 $b$，令 $G(z)=e^{ibz}F(z)$。确定其频谱支集，并证明其最小非负指数型为 $A+|b|$。

</div>

<div data-mb-exercise="ch57-ex04">

**57.4　欠采样与非唯一性。** 给定 $\Delta>\pi/A$，构造非零的 $\mathrm{PW}_A$ 函数，使其在所有 $k\Delta$（$k\in\mathbb Z$）处均为零。说明仅凭这些样值无法唯一恢复一般有限频带函数的原因。

</div>

<div data-mb-exercise="ch57-ex05">

**57.5　过采样的范数恒等式与重建。** 若 $0<\Delta<\pi/A$，证明每个 $F\in\mathrm{PW}_A$ 仍满足 $\|F\|_2^2=\Delta\sum_k|F(k\Delta)|^2$。给出一种由较密样值重建函数的收敛级数，并说明扩大表示频带的依据。

</div>

[本章习题解答](SOLUTIONS.md#第五十七章)
