# 第四十三章　Bochner 表示：实轴上的正定函数，怎样变回一份频谱

圆周上的正定序列已经可以由一个正测度表示。换到整条实轴，有限二次型仍能检验正性，但频谱不再天然落在紧空间上。先乘一个高斯因子，可以得到真正可积分的函数和非负频谱；还需要证明逐渐去掉高斯时，频谱的质量不会逃到无穷。这一步把原函数在零点的连续性变成了频率尾部的统一上界。

## 43.1 从积分二次型看 Fourier 变换的符号

称函数 $\phi:\mathbb R\to\mathbb C$ 正定，若对任意有限实数族 $x_j$ 和复数族 $c_j$，
$$
                   \sum_{j,k}c_j\overline{c_k}\,\phi(x_j-x_k)\ge0 .
 \tag{43.1}
$$
和 [上一章](42_herglotz_positive_definite_sequences_and_fejer_measures.md) 一样，$2\times2$ 检验给 $\phi(-x)=\overline{\phi(x)}$、$|\phi(x)|\le\phi(0)$。假定 $\phi$ 连续。采用实线 Fourier 变换
$$
                  \widehat g(\xi)=\int_{\mathbb R}e^{-i x\xi}g(x)\,dx .
$$

**引理 43.1（可积正定函数的非负变换）。** 若连续正定函数 $g$ 还属于 $L^1(\mathbb R)$，则 $\widehat g(\xi)\ge0$ 对每个 $\xi$ 成立，并有 $\int\widehat g(\xi)\,d\xi=2\pi g(0)$。

**证明。** 对 $R>0$，式（43.1）在 $[-R,R]^2$ 的 Riemann 和极限给
$$
 0\le\frac1{2R}\int_{-R}^{R}\!\int_{-R}^{R}
              g(s-t)e^{-i\xi(s-t)}\,ds\,dt
  =\int_{-2R}^{2R}
        g(x)e^{-i\xi x}\left(1-\frac{|x|}{2R}\right)\,dx .
 \tag{43.2}
$$
二次型对应的系数只需取网格权重乘 $e^{-i\xi s}$。等式来自固定 $s-t=x$ 时可配对的重叠长度 $2R-|x|$。令 $R\to\infty$，可积的 $|g|$ 支配右侧，得到 $\widehat g(\xi)\ge0$。

为控制频谱总质量，先在 $\xi$ 端乘 $e^{-\delta \xi^2/2}$，由 Fubini 和高斯变换，
$$
 \frac1{2\pi}\int e^{-\delta \xi^2/2}\widehat g(\xi)\,d\xi
    =\int g(x)\frac{e^{-x^2/(2\delta)}}{\sqrt{2\pi\delta}}\,dx.
$$
右侧通过高斯近似恒等趋于 $g(0)$；左侧的核在 $\delta\downarrow0$ 时单调增至一，且 $\widehat g\ge0$，因此得到总质量公式。这样证明了 $\widehat g$ 可积，而不是预先假定可使用通常的逐点反演。

## 43.2 去掉高斯之前，先保存频率的总质量

**定理 43.2（实线 Bochner 定理）。** 连续函数 $\phi$ 满足式（43.1），当且仅当存在唯一有限正 Borel 测度 $\mu$，使
$$
                         \phi(x)=\int_{\mathbb R}e^{ix\xi}\,d\mu(\xi).
 \tag{43.3}
$$

**证明存在性。** 若 $\phi(0)=0$，由 $2\times2$ 界 $\phi$ 恒零，可以用零测度。以下归一化到 $\phi(0)=1$。令
$$
                  g_\varepsilon(x)=\phi(x)e^{-\varepsilon x^2/2},
                  \qquad 0<\varepsilon\le1 .
$$
高斯因子是一个高斯概率测度的特征函数。乘它以后仍正定：对每个高斯频率 $\eta$，把式（43.1）的系数改成 $c_j e^{ix_j\eta}$，再对 $\eta$ 积分即可。又 $|g_\varepsilon(x)|\le e^{-\varepsilon x^2/2}$，故可积。由引理，$d\mu_\varepsilon=\widehat g_\varepsilon(\xi)d\xi/(2\pi)$ 是概率测度，并由 [第七章](07_fourier_inversion_and_plancherel.md) 的 Fourier 反演，$g_\varepsilon(x)=\int e^{ix\xi}d\mu_\varepsilon(\xi)$。

为了截住尾部，给定 $a>0$，将实部取平均：
$$
 \frac1{2a}\int_{-a}^a (1-\operatorname{Re}g_\varepsilon(x))\,dx
 =\int_{\mathbb R}\left(1-\frac{\sin(a\xi)}{a\xi}\right)d\mu_\varepsilon(\xi).
 \tag{43.4}
$$
零处分数取 $1$。当 $|\xi|\ge2/a$，括号中的量至少为 $1/2$，在别处也非负。因此
$$
 \mu_\varepsilon(|\xi|\ge2/a)
       \le2\sup_{|x|\le a}\bigl(1-\operatorname{Re}g_\varepsilon(x)\bigr).
$$
而当 $a\downarrow0$，右侧由 $\phi$ 在零点的连续性和高斯因子对 $\varepsilon\le1$ 的一致控制而一致趋零。因而 $(\mu_\varepsilon)$ 一致紧。取 $\varepsilon\downarrow0$ 的弱收敛子列（实线上的 Helly 抽取），极限仍为概率测度 $\mu$。对每个固定 $x$，$e^{ix\xi}$ 是有界连续测试，所以该子列的特征函数趋于 $\mu$ 的特征函数；同时 $g_\varepsilon(x)\to\phi(x)$，即得式（43.3）。恢复未归一化的情况，只需把测度乘原来的 $\phi(0)$。

**证明必要性和唯一性。** 若已有式（43.3），有限二次型等于 $\int|\sum_j c_j e^{ix_j\xi}|^2d\mu(\xi)$，故非负，而连续性由支配收敛给出。若两份测度有相同的 $\phi$，将二者都与方差 $\sigma>0$ 的高斯密度卷积。卷积密度由绝对收敛的反演积分
$$
                    \frac1{2\pi}\int
                    e^{-ix\xi}e^{-\sigma x^2/2}\phi(x)\,dx
$$
给出；这也可以直接把高斯的 Fourier 表达式代入卷积后用 Fubini 验证。两份平滑测度因此相同。令 $\sigma\downarrow0$，对紧支撑连续函数的读数按近似恒等回到原测度，于是原测度也相同。

## 习题

<div data-mb-exercise="ch43-ex01">

**43.1** 对实数 $a$，求 $\phi(x)=\cos(ax)$ 的表示测度。再求 $g_\varepsilon(x)=\cos(ax)e^{-\varepsilon x^2/2}$ 的频谱，描述去掉高斯时这些密度的弱极限。

</div>

<div data-mb-exercise="ch43-ex02">

**43.2** 设 $h=\mathbf1_{[-1/2,1/2]}$，$\phi(x)=\int h(t)h(t-x)\,dt$。先通过重叠长度算 $\phi$，再由一个平方积分证明正定。求 Bochner 测度的密度并写出在频率零点的连续延拓值。

</div>

<div data-mb-exercise="ch43-ex03">

**43.3** 定义 $\phi(0)=1$，而 $x\ne0$ 时 $\phi(x)=0$。证明它仍满足式（43.1），即使有限指标中有重复点也是如此。为什么它不是任何有限正 Borel 测度的特征函数？

</div>

<div data-mb-exercise="ch43-ex04">

**43.4** 若 $\phi$ 是概率测度 $\mu$ 的特征函数，且在零点附近 $1-\operatorname{Re}\phi(x)\le Cx^2$，证明 $\int \xi^2d\mu(\xi)\le2C$。将 $1-\cos(x\xi)$ 除以 $x^2$ 后用 Fatou 引理。

</div>

<div data-mb-exercise="ch43-ex05">

**43.5** 对 $\phi_n(x)=\cos(nx)$，求其表示测度。说明对应测度族为什么不一致紧，并指出 $\phi_n$ 在零点没有哪一项能统一适用的连续性控制。

</div>

[本章习题解答](SOLUTIONS.md#第四十三章)
