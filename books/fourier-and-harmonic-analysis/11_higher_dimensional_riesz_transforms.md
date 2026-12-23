# 第十一章　Riesz 变换用方向抵消不可积的核

上一章的势核虽然在原点很大，局部总质量仍然有限。这一章的核在原点的绝对积分多出一个对数发散；要定义它，必须让对称的正负方向相消。我们先在频率空间选择一个模长不超过一的方向乘子，再用热核把它还原为显式奇异核。最后回到第九章的好坏分解，检验哪些结论从区间推广到立方体，哪些 $L^1$ 极限仍然不能得到。

## 11.1 先定方向乘子，再找物理空间的核

沿用[第六章](06_real_line_fourier_transform_and_convolution.md)的归一化 $\widehat f(\xi)=\int e^{-2\pi i x\cdot\xi}f(x)\,dx$。第七章的 Plancherel 定理在 $\mathbb R^d$ 仍成立：先对各坐标可分的 Schwartz 函数逐次应用一维定理，由 Fubini 给出乘积，再在这些张量的有限和所成的稠密子空间上延拓；反向 Fourier 变换以同样方式延拓并互逆。对 $1\le j\le d$，定义 $L^2$ 上的 Riesz 变换为
$$
\widehat{R_j f}(\xi)=-i\,\frac{\xi_j}{|\xi|}\widehat f(\xi)\qquad(\xi\ne0).
$$
零频取何值不影响 $L^2$ 分布。它的 $L^2$ 范数不超过 $1$，符号为纯虚，所以在 $L^2$ 上斜自伴。$d=1$ 就得到第九章的 Hilbert 变换。

**定理 11.1（热表示、核与主值）。** 设 $G_t(x)=(4\pi t)^{-d/2}e^{-|x|^2/(4t)}$。对 $f\in L^2(\mathbb R^d)$，有 $L^2$ 收敛的表示
$$
R_j f=\frac1{\sqrt\pi}\lim_{\varepsilon\downarrow0,\ A\uparrow\infty}
          \int_\varepsilon^A t^{-1/2}(-\partial_j G_t)*f\,dt.
$$
若 $f\in L^2$ 有紧支撑，则在支撑外几乎处处等于普通积分 $\int K_j(x-y)f(y)\,dy$，其中
$$
K_j(x)=c_d\frac{x_j}{|x|^{d+1}},\qquad
c_d=\frac{\Gamma((d+1)/2)}{\pi^{(d+1)/2}}\qquad(x\ne0).
$$
若 $f\in C_c^\infty$，则球截断主值在每个位置存在，并给出 $R_jf$ 的一个代表。

**证明。** Gaussian 变换为 $\widehat G_t(\xi)=e^{-4\pi^2t|\xi|^2}$。积分在截断区间定义良好，因为 $\|\partial_jG_t\|_1$ 在任一紧正时段有界。其乘子为
$$
-\frac{2\pi i\xi_j}{\sqrt\pi}\int_\varepsilon^A t^{-1/2}e^{-4\pi^2t|\xi|^2}\,dt.
$$
对 $\xi\ne0$，积分上下限扩展后恰给 $-i\xi_j/|\xi|$，这是 $\Gamma(1/2)=\sqrt\pi$ 的积分。截断乘子绝对值亦不超过 $1$，故由 Plancherel 与受控收敛得 $L^2$ 极限。

当 $x\ne0$，$-\partial_jG_t(x)=x_jG_t(x)/(2t)$，随 $t$ 不变号。用代换 $r=|x|^2/(4t)$ 对 $t$ 从零积到无穷，得 $K_j(x)$ 的常数。对紧支撑 $f\in L^2$，它也属 $L^1$，所以在离支撑有正距离的固定 $x$ 上，$|K_j(x-y)||f(y)|$ 可积。借助不变号的逐 $t$ 核积分，可用 Fubini 及受控收敛直接取极限，得到支撑外所述表达；和 $L^2$ 极限一致。

若 $f$ 光滑紧支撑，在近区 $|z|<1$ 将 $f(x-z)$ 换为 $f(x-z)-f(x)$。对应 $t$-截断核及极限核在对称球上都为奇函数，故该换法对截断积分和球主值都不改变结果。在近区，差不超过 $C|z|$，绝对乘积由 $C|z|^{1-d}$ 控制，可积；在远区用 $f$ 的紧支撑。截断核逐点不超过 $|K_j|$，故受控收敛表明用热截断与用球主值得到的是同一个函数代表。

这个证明没有主张对一般 $L^p$ 输入球主值都逐点存在。后面的 $L^p$ 有界性来自稠密性与算子范数，而不是单靠光滑输入的逐点公式。

## 11.2 为什么坏块可以移到立方体外估计

$K_j$ 是奇函数，满足 $|K_j(x)|\le C_d |x|^{-d}$，而直接微分其分子与分母得 $|\nabla K_j(x)|\le C_d |x|^{-d-1}$。第二个估计是关键：无均值的坏块在远处可以用核差，不必留下一个不可积的 $|x|^{-d}$ 尾巴。

**定理 11.2（弱 $L^1$ 与强 $L^p$）。** 对 $f\in L^1\cap L^2$，
$$
|\{|R_j f|>\lambda\}|\le C_d\|f\|_1/\lambda
\qquad(\lambda>0).
$$
对 $1<p<\infty$，$R_j$ 唯一延拓为 $L^p(\mathbb R^d)$ 上的有界算子，并与 $L^2$ 定义在交集上一致。

**证明。** 取二进立方体相对于 $|f|$ 平均超过 $\lambda$ 的极大者 $Q_\ell$。它们两两不交，每个父立方体平均不超过 $\lambda$（逐级放大时因 $f\in L^1$ 平均趋零），所以 $\lambda<\mathop{\rm avg}_{Q_\ell}|f|\le 2^d\lambda$，且 $\sum |Q_\ell|\le\|f\|_1/\lambda$。立方体收缩到点时也有微分定理：含 $x$ 的小立方体被一个以 $x$ 为中心、半径为其直径的球包住，体积比有固定上界，故[第十章](10_ball_maximal_functions_and_fractional_integrals.md)推论 10.2 适用。于是这些立方体外几乎处处有 $|f|\le\lambda$。

在 $Q_\ell$ 上把 $f$ 换成其平均得到好函数 $g$，外面令 $g=f$。坏块 $b_\ell=(f-g)\mathbf1_{Q_\ell}$ 积分为零，且 $\sum_\ell\|b_\ell\|_1\le2\|f\|_1$；好函数满足 $\|g\|_2^2\le 2^d\lambda\|f\|_1$，因 $\|g\|_\infty\le2^d\lambda$、$\|g\|_1\le\|f\|_1$。$L^2$ 范数界已足够给出 $|\{|R_jg|>\lambda/2\}|\le C_d\|f\|_1/\lambda$。

以 $a_\ell$ 为中心、边长 $\ell_\ell$ 的 $Q_\ell$ 配上半径 $2\sqrt d\,\ell_\ell$ 的球 $B_\ell^*$。这些球的并测度至多为 $C_d\sum|Q_\ell|$。在 $B_\ell^*$ 外，定理 11.1 给出坏块的普通积分；由 $\int b_\ell=0$，可在核中减去 $K_j(x-a_\ell)$。连接 $x-a_\ell$ 到 $x-y$ 的线段保持离原点至少 $|x-a_\ell|/2$，所以
$$
|R_j b_\ell(x)|\le C_d\frac{\ell_\ell}{|x-a_\ell|^{d+1}}\|b_\ell\|_1.
$$
此上界在 $B_\ell^*$ 之外关于 $x$ 的积分不超过 $C_d\|b_\ell\|_1$：径向幂积分为常数乘 $\ell_\ell\int_{2\sqrt d\,\ell_\ell}^\infty r^{-2}dr$。由于坏块支撑不交，它们的和在 $L^2$ 收敛到 $f-g$；先对有限和估计，再取 $L^2$ 收敛的像的几乎处处收敛子列，用 Fatou，得到在所有坏球并之外 $\int |R_j(f-g)|\le C_d\|f\|_1$。用 Markov 界、加回坏球的测度和好函数的坏点，得到弱 $L^1$。

为推出强 $L^p$，先令 $1<p<2$，在稠密的 $L^p\cap L^2$ 上对每个 $s>0$ 按 $|f|>s$ 与否拆分 $f=f_>+f_\le$。其中 $f_>\in L^1\cap L^2$。对 $R_j f_>$ 用弱型，对 $R_j f_\le$ 用 $L^2$ 界，得
$$
|\{|R_jf|>2s\}|\le C_d \|f_>\|_1/s+\|f_\le\|_2^2/s^2.
$$
按 $s^{p-1}$ 对两项积分，应用 Tonelli，分别出现 $\int_0^{|f(x)|}s^{p-2}\,ds$ 与 $\int_{|f(x)|}^\infty s^{p-3}\,ds$；在 $f(x)\ne0$ 处乘回 $|f(x)|$ 与 $|f(x)|^2$，各为常数乘 $|f(x)|^p$，零值处相关输入皆为零。故 $\|R_j f\|_p\le C_{d,p}\|f\|_p$。

当 $p>2$ 时，在 $L^p\cap L^2$ 上对任意 $h\in L^{p'}\cap L^2$，由斜自伴与刚得到的 $p'<2$ 界，
$$
|\langle R_jf,h\rangle|=|\langle f,R_jh\rangle|
\le C_{d,p'}\|f\|_p\|h\|_{p'}.
$$
由 $L^{p'}$ 稠密性和对偶性，$R_j f$ 可视为 $L^p$ 函数，其范数受同一上界控制。最后各 $p$ 都由稠密性作唯一有界延拓，且定义在原交集上已一致。

更一般的奇异积分体系源于 [Calderón 与 Zygmund 的原论文](https://doi.org/10.1007/BF02392130)。此处的证明专门利用平移不变的奇核；它与上章的正分数积分在端点上都只有弱界，但原因不同：这里在远处靠坏块消去常数项，而上章靠近远区的尺度平衡。

## 习题

<div data-mb-exercise="ch11-ex01">

**习题 11.1。** 用乘子直接证明 $\sum_{j=1}^d\|R_j f\|_2^2=\|f\|_2^2$ 及 $\sum_{j=1}^d R_j^2 f=-f$。解释为什么这不要求每个单独分量等距。

</div>

<div data-mb-exercise="ch11-ex02">

**习题 11.2。** 令 $O$ 为实正交矩阵、$f_O(x)=f(O^{-1}x)$，并写 $Rf=(R_1 f,\ldots,R_d f)^\mathsf T$。证明 $R f_O(x)=O(Rf)(O^{-1}x)$（在 $L^2$ 意义下）。

</div>

<div data-mb-exercise="ch11-ex03">

**习题 11.3。** 令 $f=\mathbf1_{B(0,1)}$；取定理 11.1 在球外的积分代表。对 $x=r e_1,r>1$，判断各分量 $R_j f(x)$ 的符号或是否为零，求 $\lim_{r\to\infty} r^d R_1 f(r e_1)$，并写出 $d=3$ 时的数值。

</div>

<div data-mb-exercise="ch11-ex04">

**习题 11.4。** 仍取单位球指示函数。在锥 $\{x:x_1>|x|/2,\ |x|\ge4\}$ 上，证明积分核给 $R_1 f(x)\ge c|x|^{-d}$（$c>0$），从而 $R_1 f\notin L^1$。

</div>

<div data-mb-exercise="ch11-ex05">

**习题 11.5。** 对 $u\in C_c^\infty(\mathbb R^d)$ 与 $1<p<\infty$，证明 $\partial_i\partial_j u=R_iR_j(-\Delta u)$，并推导 $\|\partial_i\partial_j u\|_p\le C_{d,p}\|\Delta u\|_p$。

</div>
