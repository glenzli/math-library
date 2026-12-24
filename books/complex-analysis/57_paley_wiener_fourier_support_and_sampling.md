# 第五十七章　频谱被关在有限区间，为什么整条实轴能从离散点恢复

假设一个复函数在实轴上的平方能量有限。如果它的 Fourier 频谱只有某个有限区间那么宽，把 Fourier 逆变换中的实变量换成复变量就仍然可以积分，所得整函数的指数增长也因此受控。更困难的是反过来：仅从整函数在复平面里的增长，怎样证明它的频谱不可能伸到区间之外？上一章的竖直增长界正提供这样的工具；把一条积分直线不断平移即可擦掉指定频率。此后，一副连续的函数图便能用有限频带上的 Fourier 级数表示，从而得到精确的等间距采样公式。

## 57.1 从有界整函数排除不允许的频率

在本章采用 $\widehat u(\xi)=\int_{\mathbb R}e^{-ix\xi}u(x)\,dx$ 和逆变换的因子 $1/(2\pi)$，于是 $\|u\|_2^2=(2\pi)^{-1}\|\widehat u\|_2^2$。沿用上一章的指数型至多 $A$ 的定义。

**引理 57.1（平移测试读数）。** 若整函数 $f$ 的指数型至多 $A$、实轴限制同时在 $L^\infty\cap L^2$，则其 Fourier 变换在 $[-A,A]$ 外几乎处处为零。

**证明。** 设 $\psi\in C_c^\infty((A,\infty))$，选 $a>A$ 使该测试函数的支集位于 $[a,\infty)$。把 Fourier 配对写为
$$
 \int_{\mathbb R}\widehat f(\xi)\psi(\xi)\,d\xi
  =\int_{\mathbb R}f(x)\widehat\psi(x)\,dx,
 \qquad
 \widehat\psi(z)=\int_{\mathbb R}e^{-iz\xi}\psi(\xi)\,d\xi .
$$
这是不带复共轭的分布配对，可先在 Schwartz 函数中验证，再由 $L^2$ 连续性得到这里的等式。测试函数紧支，所以 $\widehat\psi(z)$ 是整函数。对 $y\ge0$，
$$
 \widehat\psi(x-iy)=\int e^{-ix\xi}e^{-y\xi}\psi(\xi)\,d\xi .
$$
对大的 $|x|$，在 $\xi$ 上分部积分 $N$ 次；每个导数落在 $e^{-y\xi}$ 时至多多出一个因子 $y$，支集上的指数则不超过 $e^{-ay}$。对小的 $|x|$ 用直接积分，二者给出
$$
 |\widehat\psi(x-iy)|\le C_{\psi,N}(1+y)^N e^{-ay}(1+|x|)^{-N}.
$$
另一方面定理 56.3 给 $|f(x-iy)|\le M e^{Ay}$，其中 $M$ 是实轴模界。固定 $y$，用以 $-R,R,R-iy,-R-iy$ 为顶点的矩形，对整函数 $f(z)\widehat\psi(z)$ 用 Cauchy 定理。两条垂直边的积分在 $R\to\infty$ 时趋零，因为刚才两个界对 $0\le -\operatorname{Im}z\le y$ 一致控制 $\operatorname{Re}z=\pm R$ 上的衰减。于是原来的积分等于下方直线上的积分：
$$
 \int f(x)\widehat\psi(x)\,dx=\int f(x-iy)\widehat\psi(x-iy)\,dx .
$$
后者的绝对值在 $N>1$ 时至多为 $C'M(1+y)^N e^{-(a-A)y}$。令 $y\to\infty$ 即知配对为零。对支撑在 $(-\infty,-A)$ 的测试函数则把直线向上移动，负频率的指数同样衰减。由 $L^2$ 函数在开集上的分布配对唯一性，得到所称支集结论。

## 57.2 平方可积的 Paley–Wiener 定理

**定理 57.2（有限频带与指数型整函数）。** 给定 $A\ge0$。对 $u\in L^2(\mathbb R)$，下列两条等价：

1. $\widehat u$ 在 $[-A,A]$ 外几乎处处为零。
2. 存在指数型至多 $A$ 的整函数 $F$，其在实轴的限制几乎处处等于 $u$。

若存在这样的整函数，它唯一，并可用下式写出：
$$
 F(z)=\frac1{2\pi}\int_{-A}^A e^{iz\xi}\widehat u(\xi)\,d\xi .
$$
这是 Paley–Wiener 理论的一维平方可积形式，早期系统来源见 [Paley 和 Wiener 的著作](https://books.google.com/books?id=lF2X-lgODlQC)。此处的指数型定义允许任意小的指数余量，不预先要求复平面的精确竖直增长界。

**证明。** 先设频谱条件成立。当 $A>0$ 时，有限区间上的平方可积函数也绝对可积。逆变换积分对每个紧复平面集合都可按 $z$ 任意多次微分（每次只多出有界频率的幂），因而给出整函数。而 Cauchy–Schwarz 不等式立即得到
$$
 |F(x+iy)|\le \frac{\sqrt{2A}}{2\pi}\|\widehat u\|_2 e^{A|y|}.
$$
Fourier 逆变换的 $L^2$ 唯一性说明其实轴限制等于 $u$；因此满足第二条。当 $A=0$，所谓频谱只能支撑在零测集 $\{0\}$ 上，$u=0$，取零整函数即可。若两个整函数在实轴几乎处处一致，则连续性使它们在实轴上处处一致，再由恒等定理得唯一性。

反过来设第二条成立。不能直接假定连续的平方可积实轴限制在整个实轴都一致有界，因此还要先做一次实变量磨光。取支撑于 $[-1,1]$ 的非负 $\chi\in C_c^\infty(\mathbb R)$，积分为一，令 $\chi_\delta(t)=\delta^{-1}\chi(t/\delta)$ 以及
$$
 F_\delta(z)=\int \chi_\delta(t)F(z-t)\,dt .
$$
积分区域紧，局部可逐项微分，所以 $F_\delta$ 仍为整函数。对任何指数余量 $\eta>0$，有 $|z-t|\le |z|+|t|$，故
$$
 |F_\delta(z)|\le C_\eta e^{(A+\eta)|z|}
                 \int|\chi_\delta(t)|e^{(A+\eta)|t|}\,dt .
$$
每个固定的 $\delta$ 因而保留原指数型。实轴上，$F_\delta$ 是 $u$ 的卷积，Young 不等式保证平方可积；Cauchy–Schwarz 给其全局模界 $\|\chi_\delta\|_2\|u\|_2$。于是引理 57.1 适用，即 $\widehat F_\delta$ 在所需区间外为零。令 $\delta\downarrow0$，近似恒等式给 $F_\delta\to u$ 于 $L^2$；Plancherel 给其 Fourier 变换同样在 $L^2$ 收敛。频率支撑在固定闭区间的 $L^2$ 子空间是闭的，故 $\widehat u$ 同样在区间外为零。全证。

## 57.3 从频带上的正交展开得到采样

记 $\mathrm{PW}_A$ 为上一节的等价条件所定义的 Hilbert 空间，范数取实轴平方可积范数；用唯一整延拓为每个元素指定点值。以下假定 $A>0$。令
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
把该基的有限部分和逐项 Fourier 逆变换，得所需采样表达的有限和。基的完备性和 Fourier 级数的 Parseval 等式给出频率部分和的 $L^2$ 收敛与 $\|\widehat F\|_2^2=\sum|c_k|^2$；通过 Plancherel 便得到实轴上的范数等式与 $L^2$ 收敛。对任何实轴平方可积的误差项 $G$，只要它同样属于 $\mathrm{PW}_A$，上面的点值估计给出 $|G(z)|\le\|G\|_2\|K_z\|_2$。$\|K_z\|_2$ 在复平面每个紧集上一致有界，且在全实轴上恒等于 $\sqrt{A/\pi}$。因此 $L^2$ 误差趋零还保证了所述两个一致收敛结论。

采样间距是 $\pi/A$，不是 $1/A$，因为此处频率变量采用角频率。该定理要求整体频谱固定在有限频带；不能把它应用到任意只在实轴有限能量的整函数。

## 习题

<div data-mb-exercise="ch57-ex01">

**57.1　一个采样基函数的能量。** 对 $A>0$，令 $F(z)=\sin(Az)/(Az)$，在原点取连续极限。求实轴 Fourier 变换、$L^2$ 范数平方与全部 $k\pi/A$ 上的采样值。

</div>

<div data-mb-exercise="ch57-ex02">

**57.2　不在实轴上取值要付出多少代价。** 对 $w=x+iy$，求 $\mathrm{PW}_A$ 中点值泛函的精确范数；给出使上界达到的非零函数，并计算 $y\to0$ 时的极限。

</div>

<div data-mb-exercise="ch57-ex03">

**57.3　调制怎样改变区间。** 对 $F(z)=\sin(Az)/(Az)$ 及实数 $b$，令 $G(z)=e^{ibz}F(z)$。写出其频率支集，并证明它的最小非负指数型为 $A+|b|$。

</div>

<div data-mb-exercise="ch57-ex04">

**57.4　采样间隔再放宽会怎样。** 给定 $\Delta>\pi/A$，构造非零的 $\mathrm{PW}_A$ 函数，其在所有 $k\Delta$（$k\in\mathbb Z$）上的值均为零。说明为何仅凭这些样值已不能唯一恢复。

</div>

<div data-mb-exercise="ch57-ex05">

**57.5　更密的采样有什么范数公式。** 若 $0<\Delta<\pi/A$，证明每个 $F\in\mathrm{PW}_A$ 仍满足 $\|F\|_2^2=\Delta\sum_k|F(k\Delta)|^2$。写出一种由这些更密样值恢复的收敛级数，并说明所选频带为什么可以扩大。

</div>

[本章习题解答](SOLUTIONS.md#第五十七章)
