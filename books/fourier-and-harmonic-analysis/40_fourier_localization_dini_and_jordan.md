# 第四十章　普通 Fourier 部分和何时收敛：局部化、Dini 与 Jordan

Fejér 平均的核为正，容易看出它如何从附近读取函数；普通 Fourier 部分和却使用会正负振荡的 Dirichlet 核。远处的取值会不会破坏近处的收敛？在跳点处，应该读左边、右边，还是两者的平均？本章先把远处的贡献化成普通的振荡积分，再分别用对称差的可积性与局部有界变差处理剩下的近处部分。最后把实线半轴投影转到圆周，衡量整个周期上的积分误差。

## 40.1 离开求值点，振荡会消掉贡献

角变量周期为 $2\pi$，以下先讨论实值函数。对 $f\in L^1(\mathbb T)$，记 $S_N f$ 为保留 $|k|\le N$ 的 Fourier 部分和。由 [第二章](02_dirichlet_and_fejer_kernels.md)，
$$
 S_N f(x)=\frac1{2\pi}\int_{-\pi}^{\pi}f(x+t)D_N(t)\,dt,\qquad
 D_N(t)=\frac{\sin((N+1/2)t)}{\sin(t/2)} .
 \tag{40.1}
$$
核函数为偶函数，全周期积分为 $2\pi$。在有限区间上，任何可积函数 $g$ 都满足 $\int g(t)\sin(\lambda t)\,dt\to0$ 当 $\lambda\to\infty$。证明是先用阶梯函数作 $L^1$ 逼近，然后对每个阶梯区间直接积分正弦，得到至多 $2/\lambda$ 的幅度；而换函数时的误差至多为 $L^1$ 距离。

**命题 40.1（Riemann 局部化）。** 若 $f_1,f_2$ 在 $x$ 附近几乎处处相同，则 $S_N f_1(x)-S_N f_2(x)\to0$。

**证明。** 对差 $f_1-f_2$，式（40.1）分母 $\sin(t/2)$ 的唯一可能问题在 $t=0$，但此处附近分子中的函数差几乎处处为零。补成零后，商是可积函数，再乘振荡的正弦即得结论。局部化说明远处不影响是否收敛及其极限，不意味着每个有限的部分和都只用附近数据。

## 40.2 Dini 判据读的是对称差

**定理 40.2（局部对称 Dini 判据）。** 若有实数 $L$ 及 $\delta>0$ 使
$$
 \int_0^\delta
     \frac{|f(x+t)+f(x-t)-2L|}{t}\,dt<\infty ,
 \tag{40.2}
$$
则 $S_N f(x)\to L$。

**证明。** 用偶性将式（40.1）配对，再利用 $\int_0^\pi D_N(t)\,dt=\pi$，得
$$
 S_N f(x)-L
 =\frac1{2\pi}\int_0^\pi
 \frac{f(x+t)+f(x-t)-2L}{\sin(t/2)}\,\sin((N+1/2)t)\,dt .
 \tag{40.3}
$$
在 $0<t\le\pi$，$\sin(t/2)\ge t/\pi$；所以在零附近该商由式（40.2）保证可积，在其余部分分母远离零，也可积。用上一节的正弦积分极限即可。

若左右极限分别为 $L_-,L_+$，并在左右各有某个正指数的 Hölder 误差，式（40.2）就成立，$L=(L_-+L_+)/2$。更一般地，只需要左右误差的**和**满足条件。反对称的局部奇性有时可以互相抵消，即使左右函数各自没有有限极限。

## 40.3 有界变差能控制未必满足 Dini 条件的慢变化

记 $\operatorname{Var}_J g$ 为区间 $J$ 上的总变差，即对其有限递增分割求函数绝对增量和的上确界。给出一个常用的补充结果：若 $f$ 在 $x$ 两边的一小段上分别有界变差，则左右极限存在，且 $S_N f(x)$ 收敛到二者平均。不假设跳点本身的取值等于平均数。

先说明 Dirichlet 核的原函数有统一界：
$$
 \left|\int_0^v D_N(t)\,dt\right|\le3\pi
 \qquad (0\le v\le\pi,\ N\ge0).
 \tag{40.4}
$$
令 $\lambda=N+1/2$。在 $0<t\le1/\lambda$，用 $|\sin(\lambda t)|\le\lambda t$、$\sin(t/2)\ge t/\pi$，积分绝对值至多 $\pi$。若 $v>1/\lambda$，在 $[1/\lambda,v]$ 上令 $\phi(t)=1/\sin(t/2)$，它非增。正弦在此区间从左端出发的原函数以 $2/\lambda$ 为统一上界。分部积分给这一段的积分绝对值至多 $(2/\lambda)\phi(1/\lambda)\le2\pi$。两段相加得式（40.4）。

**定理 40.3（局部 Dirichlet–Jordan）。** 设 $f$ 在 $x$ 两边的小开区间上分别有界变差。则
$$
                  S_N f(x)\longrightarrow \frac{L_-+L_+}{2},
 \tag{40.5}
$$
其中 $L_\pm$ 是左右极限。

**证明。** 单侧有界变差使其为两个有界单调函数之差，因此单侧极限存在。右侧令 $g(t)=f(x+t)-L_+$，取 $g(0)=0$；左侧对 $f(x-t)-L_-$ 同样处理。对每个足够小的 $\delta>0$，令 $H_N(t)=\int_0^t D_N(s)\,ds$。有界变差的分部积分给
$$
 \left|\int_0^\delta g(t)D_N(t)\,dt\right|
 \le 3\pi\bigl(|g(\delta)|+\operatorname{Var}_{[0,\delta]}g\bigr).
$$
把 $g(0)$ 取为单侧极限后，靠近零的变差随 $\delta\downarrow0$ 趋零：远离零的分割可逐步逼近全段变差，且没有在零点额外插入一次跳跃。于是上式右侧可任意小，与 $N$ 无关。剩下的 $\delta\le t\le\pi$ 没有分母奇性，其振荡积分趋零。两边分别减去单侧极限后对照式（40.3），即得结论。

这里 Dini 与 Jordan 采用不同的近点条件。Dini 量的是偏差除以距离的积分，Jordan 量的是沿函数曲线累积的振幅变化；慢慢趋向极限的单调函数可能满足后者而不满足前者。

## 40.4 从实线半轴投影到圆周的积分收敛

前面各节固定了一个求值点。圆周上仍取归一化长度测度 $dm=dx/(2\pi)$。若要控制整段周期上的 $L^p$ 误差，可以把普通部分和看成两个频率半轴投影之差。在实线上已有这样的半轴投影界，只需让它读出圆周上的整数频率。

**引理 40.4（圆周的 Riesz 投影）。** 对 $1<p<\infty$，把三角多项式 $P(x)=\sum_n c_ne^{inx}$ 送到 $R_+P(x)=\sum_{n\ge0}c_ne^{inx}$ 的算子满足
$$
\|R_+P\|_{L^p(\mathbb T)}\le C_p\|P\|_{L^p(\mathbb T)} .
$$
因此它唯一延拓为 $L^p(\mathbb T)$ 上的有界投影。

**证明。** 实线上用[第三十章](30_mikhlin_multipliers_and_annular_kernel_bounds.md)的角频率约定 $\widehat g(\xi)=\int_{\mathbb R}g(x)e^{-ix\xi}\,dx$。取非零 Schwartz 函数 $h$，使 $\widehat h$ 光滑且紧支撑在 $(-1/4,1/4)$ 内。对 $0<\varepsilon\le1$ 考察 $h(\varepsilon x)P(x)$。其中第 $n$ 个模对应的实线频谱是
$$
c_n\varepsilon^{-1}\widehat h((\xi-n)/\varepsilon),
$$
支撑在 $(n-\varepsilon/4,n+\varepsilon/4)$。若 $n\ge0$，整个频带都在 $-1/2$ 的右边。若 $n\le-1$，整个频带都在左边。令 $Q$ 为实线上符号 $\mathbf1_{(-1/2,\infty)}$ 的乘子。由[第三十一章第 31.2 节](31_marcinkiewicz_multipliers_and_interval_projections.md)的调制公式，$Q=M_{-1/2}P_+M_{1/2}$，所以 $Q$ 在 $L^p(\mathbb R)$ 上有界。逐项检查有限频谱得到
$$
Q\big(h(\varepsilon\,\cdot)P\big)(x)=h(\varepsilon x)R_+P(x).
\tag{40.6}
$$

为传递范数，对任意连续的 $2\pi$ 周期函数 $w$，有
$$
\lim_{\varepsilon\downarrow0}\varepsilon\int_{\mathbb R}|h(\varepsilon x)|^p w(x)\,dx
=\|h\|_{L^p(\mathbb R)}^p\int_{\mathbb T}w\,dm .
\tag{40.7}
$$
换元 $u=\varepsilon x$ 后，对 $w=e^{ikx}$，左边在 $k=0$ 时等于 $\|h\|_{L^p(\mathbb R)}^p$。在 $k\ne0$ 时，它是可积函数 $|h|^p$ 在角频率 $-k/\varepsilon$ 处的 Fourier 值，由[第六章定理 6.4](06_real_line_fourier_transform_and_convolution.md)趋于零。于是 (40.7) 对三角多项式成立。用[第五章定理 5.5](05_fejer_sums_and_uniform_convergence.md)一致逼近 $w$，两边的逼近误差均由 $\|h\|_{L^p(\mathbb R)}^p$ 乘以一致误差控制，故 (40.7) 对一般 $w$ 成立。

对 (40.6) 取实线 $L^p$ 估计，再将两边取 $p$ 次幂并乘以 $\varepsilon$。分别令 $w=|R_+P|^p$ 和 $w=|P|^p$，由 (40.7) 取极限，消去正因子 $\|h\|_{L^p(\mathbb R)}^p$ 即得所需界。由[第三章命题 3.11](03_l2_parseval_and_projections.md)的稠密性，$R_+$ 唯一有界延拓。在三角多项式上 $R_+^2=R_+$，连续延拓保留这一等式。

**定理 40.5（普通部分和的 $L^p$ 收敛）。** 对每个 $1<p<\infty$，有 $\sup_{N\ge0}\|S_N\|_{L^p\to L^p}<\infty$，且对每个 $f\in L^p(\mathbb T)$ 有 $\|S_Nf-f\|_p\to0$。

**证明。** 在圆周上，对 $k\in\mathbb Z$ 记 $M_kf(x)=e^{ikx}f(x)$，它是 $L^p$ 等距算子。由逐项比较 Fourier 模，$R_{\ge k}=M_kR_+M_{-k}$ 保留 $n\ge k$ 的频率，且
$$
S_N=R_{\ge -N}-R_{\ge N+1}.
$$
该等式先对三角多项式成立。对每个固定 $N$，由有限 Fourier 系数公式及 $|\widehat f(n)|\le\|f\|_1\le\|f\|_p$，$S_N$ 在 $L^p$ 上有界，故等式由稠密性推广。引理 40.4 因而给出 $\|S_N\|_{L^p\to L^p}\le2C_p$，与 $N$ 无关。

给定 $f\in L^p$，取三角多项式 $P$ 使 $\|f-P\|_p$ 任意小。对所有充分大的 $N$ 有 $S_NP=P$，因此 $\|S_Nf-f\|_p\le(2C_p+1)\|f-P\|_p$。这给出全周期范数收敛。第40.1至40.3节处理的是在各自的局部条件下可逐点确定的极限。

**命题 40.6（端点部分和的范数）。** 对 $p=1,\infty$，有 $\|S_N\|_{L^p\to L^p}=\|D_N\|_{L^1(\mathbb T)}$，且该范数随 $N$ 无界。

**证明。** 在 (40.1) 对核取绝对值，由平移不变性得到两个端点的上界。令 $f(t)=\operatorname{sgn}D_N(t)$，则 $\|f\|_\infty\le1$ 且 $(S_N f)(0)=\|D_N\|_1$。$S_N f$ 是连续三角多项式，故它的本质上确界也至少为该值。核 $D_N$ 为实偶函数，对 $u\in L^1$、$v\in L^\infty$ 用 Fubini 得 $\langle S_N u,v\rangle=\langle u,S_N v\rangle$，于是 $L^1$ 和 $L^\infty$ 上的算子范数相同。[第五章反例 5.6](05_fejer_sums_and_uniform_convergence.md) 中的测试 $g_N$ 满足 $\|g_N\|_\infty\le1$，给出 $S_Ng_N(0)\ge\pi^{-1}\sum_{r=1}^N r^{-1}$，故端点范数无界。

由[《泛函分析》定理 7.5](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/07_baire_category_and_uniform_boundedness.md) 的一致有界原理，存在 $f\in L^1(\mathbb T)$ 使 $\sup_N\|S_N f\|_1=\infty$。在 $L^\infty$ 端点，第五章反例 5.6 直接给出连续函数 $f$，使 $S_Nf(0)$ 无界。各部分和连续，其本质上确界等于上确界，因而 $\sup_N\|S_Nf\|_\infty=\infty$。

## 习题

<div data-mb-exercise="ch40-ex01">

**40.1** 对 $0<\alpha<1$，设 $f(t)=\operatorname{sgn}(t)|t|^{-\alpha}$ 在零附近几乎处处成立，圆周其余处可任意给可积的值。证明 $S_N f(0)\to0$。需要 $f(0)$ 有意义，或需要左右极限有限吗？

</div>

<div data-mb-exercise="ch40-ex02">

**40.2** 若 $|f(x+t)-L_+|\le C_+t^\alpha$、$|f(x-t)-L_-|\le C_-t^\beta$，其中 $\alpha,\beta>0$、$0<t<\delta$，用式（40.2）证明极限，并写出该 Dini 积分在 $[0,\delta]$ 的上界。

</div>

<div data-mb-exercise="ch40-ex03">

**40.3** 在零附近令 $f(t)=(\log(e/|t|))^{-\gamma}$，$\gamma>0$，并令 $f(0)=0$。计算对 $L=0$ 的 Dini 条件当且仅当何时成立。判据失败是否就说明部分和不收敛？

</div>

<div data-mb-exercise="ch40-ex04">

**40.4** 对上一题 $\gamma=1$，用定理 40.3 决定 $S_N f(0)$ 的极限。说明为什么这里不受远处函数可能有无穷变差的影响。

</div>

<div data-mb-exercise="ch40-ex05">

**40.5** 设 $f=2$ 在 $x$ 左边一小段成立，而 $f=-1$ 在右边一小段成立。求 $S_N f(x)$ 的极限。若将 $f(x)$ 单独改成 $99$，或重写小段之外的可积数据，答案有没有变化？有限的部分和对这两种修改都会不变吗？

</div>

<div data-mb-exercise="ch40-ex06">

**40.6　区间内再按整数余类筛选。** 固定整数 $a\le b$、$q\ge1$ 和 $c$。考虑只保留 $a\le k\le b$ 且 $k\equiv c\pmod q$ 的 Fourier 投影。用第40.4节的半轴投影和 $q$ 次圆周平移的加权平均，证明对每个 $1<p<\infty$，其 $L^p$ 范数有只依赖于 $p$ 的上界。求它的 $L^2$ 算子范数。

</div>

<div data-mb-exercise="ch40-ex07">

**40.7　圆周 Hilbert 变换的平方。** 令 $P_0f=\int_{\mathbb T}f\,dm$ 为取常数项的算子，定义 $H_{\mathbb T}=-i(2R_+-I-P_0)$。求它在 $\cos(nx)$ 和 $\sin(nx)$（$n\ge1$）上的值，并证明对 $1<p<\infty$，$H_{\mathbb T}^2f=-(f-P_0f)$ 在 $L^p$ 中成立。

</div>

[本章习题解答](SOLUTIONS.md#第四十章)
