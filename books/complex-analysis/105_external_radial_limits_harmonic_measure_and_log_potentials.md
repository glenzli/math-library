# 第一百零五章　外径向极限、不变调和测度与对数位势

上一章把连通填充 Julia 集的外域共形映成外单位圆盘，并将多项式迭代化成幂映射。在显式模型中，我们已经直接从单位圆的均匀角度构造了 Julia 集的不变测度；现在希望对所有具有连通填充 Julia 集的首一多项式完成同样的构造，而不假定其边界是一条光滑曲线或局部连通。关键工具是有界解析函数的几乎处处径向极限。

## 105.1 从外圆周到 Julia 边界

保持第104章的设定：$p$ 首一、次数 $d\ge2$，$K=K_p$ 连通，$\Phi$ 为标准外域共形映射，$\Psi=\Phi^{-1}$。于是

$$
\Psi(w)=w+b_0+O(1/w),\qquad
p(\Psi(w))=\Psi(w^d)\quad(|w|>1).
$$

定义圆盘解析函数

$$
H(\zeta)=\Psi(1/\zeta)-1/\zeta\qquad(0<|\zeta|<1),
$$

在 $\zeta=0$ 用 Laurent 展开去掉可去奇点。它在单位圆盘上有界。理由是靠近 $\zeta=0$ 时由展开有界；对于 $1<|w|\le2$，$\Psi(w)$ 也一致有界，因为若存在趋于无穷的 $\Psi(w_n)$，则 $w_n=\Phi(\Psi(w_n))\to\infty$，与 $|w_n|\le2$ 矛盾；其余的有限封闭环带由连续性有界。

由第20、22章中有界解析函数的径向边界值结论（有界解析函数属于 $H^2$，其 Poisson 边界表示及几乎处处径向极限成立），$H$ 在圆周的几乎每个点有有限径向极限。故存在满 Lebesgue 角度测度集合 $E\subseteq[0,2\pi)$，使

$$
\ell(\theta)=\lim_{r\downarrow1}\Psi(re^{i\theta})
$$

对 $\theta\in E$ 存在且有限。映射 $\ell$ 是可测的：可由 $r=1+1/n$ 的连续函数序列的极限定义（实际径向极限存在的集合可以用连续性及可数有理半径检验取 Borel 版本），在例外零集上任选一个固定 $J_p$ 中的点。

对 $\theta\in E$，极限属于 $J=\partial K$。因为 $\Psi(re^{i\theta})$ 在 $A_\infty$，其极限不可能落入 $K$ 的内部；若极限仍在 $A_\infty$，由 $\Phi$ 连续性将有 $\Phi(\ell(\theta))=e^{i\theta}$，与 $|\Phi|>1$ 矛盾。故它落在边界。以上只证明了几乎处处落点，而不需要、也没有宣称所有角度都存在径向极限。

## 105.2 外等势线测度的弱极限及不变性

记 $m$ 为圆周的归一均匀角度概率，定义

$$
\mu_r=(\theta\mapsto\Psi(re^{i\theta}))_*m,\qquad
\mu=\ell_*m.
$$

由于外等势线在 $1<r\le2$ 时一致有界，对有界连续 $h:\mathbb C\to\mathbb R$，几乎处处径向收敛与支配收敛给

$$
\int h\,d\mu_r\longrightarrow\int h\,d\mu.
$$

所以 $\mu_r$ 弱收敛到支撑于 Julia 边界的概率 $\mu$。这个由标准外共形坐标推前的边界分布，也称为外域从无穷远点观察的调和测度（即映射到圆盘后从中心观察的均匀圆周测度）。

设 $T(\theta)=d\theta$（模 $2\pi$）。圆周均匀测度在 $T$ 下不变，证明与第102章的倍增变换相同：将角度积分放大 $d$ 倍后分成 $d$ 个等周期积分。因此 $E\cap T^{-1}E$ 也有满测度。对其中每个 $\theta$，让 $r\downarrow1$ 并使用

$$
p(\Psi(re^{i\theta}))=\Psi(r^d e^{id\theta}),
$$

以及 $p$ 的连续性，可得 $p(\ell(\theta))=\ell(T\theta)$。这是一条几乎处处的半共轭关系。故对有界 Borel 函数 $h$，

$$
\int h(p(z))d\mu(z)=\int h(\ell(T\theta))dm(\theta)=\int h(\ell(\theta))dm(\theta)=\int h\,d\mu.
$$

即 $p_*\mu=\mu$。同样通过满测度集合的有限或可数个原像交，可使所有迭代半共轭关系同时几乎处处成立。

## 105.3 角度混合性传给边界测度

在圆周上，对任意复数值 $G,H\in L^2(m)$，角度幂映射满足

$$
\int G(T^n\theta)H(\theta)\,dm(\theta)
\longrightarrow\int G\,dm\int H\,dm.
$$

此结论先对三角多项式成立：每个指数项的组合为 $e^{i(kd^n+\ell)\theta}$，其角度积分仅当 $kd^n+\ell=0$ 时为一。对于固定有限频率集合，当 $n$ 足够大，非零 $k$ 不可能满足该等式；于是仅剩两个常数项的乘积。一般 $G,H$ 用三角多项式在 $L^2(m)$ 下逼近。由于不变性，$\|G\circ T^n\|_2=\|G\|_2$，Cauchy–Schwarz 使逼近的相关误差对 $n$ 一致小。例如用 $G_0,H_0$ 逼近，误差不超过 $\|G-G_0\|_2\|H\|_2+\|G_0\|_2\|H-H_0\|_2$；平均值的误差也由 $L^2$ 误差控制，令逼近趋准即得一般结论。

取任意有界 Borel 函数 $g,h$ 定义在 $J$ 上，并令 $G=g\circ\ell,H=h\circ\ell$，二者均属于 $L^2(m)$。由几乎处处半共轭及 $\mu$ 的定义，

$$
\int_Jg(p^{\circ n}(z))h(z)\,d\mu(z)
\longrightarrow\int_J g\,d\mu\int_J h\,d\mu.
$$

这说明 Julia 边界的不变概率在有界观测意义下混合。不同外角可能有相同径向落点，然而证明只用了保持测度的角度模型与半共轭，并没有依赖角度落点映射一一对应。

## 105.4 外域的对数位势

对固定 $z\in\mathbb C$，定义 $\Psi$ 的一个辅助解析函数

$$
L_z(\zeta)=\zeta\bigl(z-\Psi(1/\zeta)\bigr)\qquad(0<|\zeta|<1).
$$

在零点它解析延拓且 $L_z(0)=-1$。若 $z\in A_\infty$，由于 $\Psi$ 是外域双射，$L_z$ 在圆盘内恰有一个零点 $\zeta_0=1/\Phi(z)$（为单根，因为 $\Psi$ 共形）。对 $1<r<|\Phi(z)|$，令 $R=1/r>|\zeta_0|$，则在半径 $R$ 的圆周上没有零点。Jensen 公式给出

$$
\frac1{2\pi}\int_0^{2\pi}\log|L_z(Re^{i\theta})|d\theta
=\log|L_z(0)|+\log(R/|\zeta_0|)=\log(R/|\zeta_0|).
$$

因为 $|L_z(Re^{i\theta})|=R|z-\Psi(re^{-i\theta})|$，移去 $\log R$ 项后即得

$$
\int_{\mathbb C}\log|z-\xi|d\mu_r(\xi)=\log|\Phi(z)|.
$$

对于 $z\in A_\infty$，当 $r\downarrow1$，等势线与固定的 $z$ 保持一致的正距离：否则存在 $r_n\downarrow1,\theta_n$ 使 $\Psi(r_ne^{i\theta_n})\to z$，再由 $\Phi$ 连续性得 $|\Phi(z)|=1$，矛盾。加上等势线的一致有界性，故对数函数在这些数据点上一致有界。用径向极限与支配收敛即可在上式令 $r\downarrow1$，获得

$$
\boxed{\int_J\log|z-\xi|\,d\mu(\xi)=\log|\Phi(z)|=G_p(z),\quad z\in A_\infty.}
$$

若 $z$ 落在 $K$ 的内部，则 $L_z$ 在圆盘内无零点；Jensen 公式的右端为零，于是等势线位势等于 $-\log R=\log r$。又 $z$ 到外域有一致正距离，仍可支配收敛，得到 $\int_J\log|z-\xi|\,d\mu(\xi)=0$。这个论证不直接处理 $z$ 在 Julia 边界上时对数核的奇性，因此这里只在外域与内部陈述位势等式，不对边界所有点的积分收敛作额外断言。

## 105.5 习题

<div data-mb-exercise="ch105-ex01">

证明 $H(\zeta)=\Psi(1/\zeta)-1/\zeta$ 在单位圆盘解析且有界，并从径向极限定理导出 $\ell$ 几乎处处存在且落在 Julia 边界。

</div>

<div data-mb-exercise="ch105-ex02">

证明外等势线上的概率测度 $\mu_r$ 弱收敛于 $\mu=\ell_*m$，并证明 $\mu$ 是多项式的不变概率。

</div>

<div data-mb-exercise="ch105-ex03">

先对三角多项式证明角度 $d$ 倍增的混合性，再用 $L^2$ 逼近证明一般混合性，由半共轭推导 $\mu$ 下的有界观测混合性。

</div>

<div data-mb-exercise="ch105-ex04">

对固定 $z\in A_\infty$，核对 $L_z$ 的零点数和 Jensen 公式的常数，证明外等势线的对数位势等于 $\log|\Phi(z)|$ 并传到极限测度。

</div>

<div data-mb-exercise="ch105-ex05">

对固定 $z\in\operatorname{int}K$，用同一个 $L_z$ 的无零性质算出等势线位势及其极限。说明为何此论证不能未经修改就用于边界 $z\in J$。

</div>

[本章习题解答](SOLUTIONS.md#第一百零五章)
