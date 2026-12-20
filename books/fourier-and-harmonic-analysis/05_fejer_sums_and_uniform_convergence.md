# 第五章　Fejér 和与一致收敛

连续曲线用越来越多的频率来重画，在一个固定点上的误差甚至可能无界。同一条曲线，如果把历次重画取平均，整条曲线又能同时逼近。第二章已经证明了后一句；这一章用同一个核回答另外几个问题：截断怎样放大连续信号，离开跳点后允许函数多不规则，以及有定量的连续性信息时，平均能有多快。

## 5.1 平均怎样改变频率权重

本章的函数取复值或实值，周期为 $2\pi$。记 $dm(t)=dt/(2\pi)$。这里的可积取 Lebesgue 意义：$f$ 可测且 $\|f\|_1=\int_{-\pi}^{\pi}|f(t)|\,dm(t)<\infty$。对逐点有界的函数，记 $\|f\|_\infty=\sup_{x\in\mathbb R}|f(x)|$。系数 $\widehat f(k)=\int_{-\pi}^\pi f(t)e^{-ikt}\,dm(t)$ 沿用[第三章](03_l2_parseval_and_projections.md)定义 3.2 中的积分公式；保留频率 $|k|\le n$ 的部分和仍记作 $S_nf$。

**定义 5.1（回顾：Fejér 和）。** 沿用[第二章](02_dirichlet_and_fejer_kernels.md)定义 2.5 的下标。以 $N\ge1$ 表示所平均的项数，而不是最后一项的下标：
$$
\sigma_{N-1}f(x)=\frac1N\sum_{j=0}^{N-1}S_jf(x),\qquad
F_{N-1}(t)=\frac1N\sum_{j=0}^{N-1}D_j(t),\qquad
D_j(t)=\sum_{|k|\le j}e^{ikt}.
$$
特别地，$\sigma_0f=\widehat f(0)$。

**命题 5.2（Fejér 核的公式与 $L^1$ 卷积表示）。** 由命题 2.6，核本身满足
$$
F_{N-1}(t)=\sum_{|k|<N}\left(1-\frac{|k|}{N}\right)e^{ikt}
=\frac1N\left|\sum_{j=0}^{N-1}e^{ijt}\right|^2.
$$
对上述任意可积的 $f$ 及任意 $x\in\mathbb R$，有
$$
S_nf(x)=\int_{-\pi}^\pi f(x-t)D_n(t)\,dm(t),\qquad
\sigma_{N-1}f(x)=\int_{-\pi}^\pi f(x-t)F_{N-1}(t)\,dm(t).
$$
因此 $\sigma_{N-1}f$ 把频率 $|k|<N$ 的系数乘以 $1-|k|/N$，并删去 $|k|\ge N$ 的项。

**证明。** 核的有限和展开与 $f$ 的可积条件无关。将有限和逐项代入积分：令 $u=x-t$ 后，被积函数 $f(u)e^{-iku}$ 属于 $L^1$ 且为 $2\pi$ 周期，故在任意长度为 $2\pi$ 的区间上的积分相同。于是 $\int f(x-t)e^{ikt}\,dm(t)=e^{ikx}\widehat f(k)$，其中积分取遍一周期。代入两个核的有限和即得结论；这一步与[第四章](04_translation_continuity_and_approximate_identities.md)例题 4.9 一样，不要求 $f$ 有界。

## 5.2 一个非负的局部平均

**命题 5.3（回顾：正性、单位质量与区外尾界）。** 命题 2.6 给出 $F_{N-1}$ 是非负偶函数，$\int_{-\pi}^{\pi}F_{N-1}(t)\,dm(t)=1$。在 $t\in2\pi\mathbb Z$ 处，$F_{N-1}(t)=N$；在其他点，
$$
F_{N-1}(t)=\frac{\sin^2(Nt/2)}{N\sin^2(t/2)}.
$$
特别要保留的是逐点尾界：若 $0<\delta\le |t|\le\pi$，则
$$
F_{N-1}(t)\le \frac1{N\sin^2(\delta/2)}.
$$
**证明。** 命题 2.6 已证明核的公式、非负性与单位质量；上面的尾界在分式中将分子估为 1，并用 $|t|$ 的下界估分母。

如果 $f$ 只保证 $\int|f|$ 有限，这个逐点上界仍能控制远处积分，不必先给 $|f|$ 找一个全局上界。

这里的正性指非负，不是处处严格为正。重要的是，命题 5.2 的积分现在真的是一种加权平均：权重不为负，总质量为 $1$。而且，不论事先把原点附近的区间选得多窄，只要宽度固定，区间之外的权重就会趋于零。普通部分和不具备这种非负权重，例如 $D_1(\pi)=-1$。

**例题 5.4（截断可能把非负函数画成负的）。** 设 $p(x)=(1-\cos x)^2$。求 $S_1p$ 和 $\sigma_1p$，判断二者是否处处非负。

**解。** 由 $\cos^2x=(1+\cos 2x)/2$，
$$
p(x)=\frac32-2\cos x+\frac12\cos 2x.
$$
由[第一章](01_trigonometric_orthogonality_and_coefficients.md)的指数正交关系，$S_0p=3/2$，$S_1p=3/2-2\cos x$。故 $S_1p(0)=-1/2$，尽管原函数处处非负。按定义 5.1，$\sigma_1p(x)=3/2-\cos x\ge1/2$。这也符合命题 5.2 和 5.3：用非负核平均非负函数，结果不会变成负值。

## 5.3 近处和远处各需要什么

对连续的 $2\pi$ 周期函数 $f$，记 $\omega_f(\delta)=\sup_{x\in\mathbb R,\ |t|\le\delta}|f(x-t)-f(x)|$。第二章定理 2.7 的证明给出
$$
\|\sigma_{N-1}f-f\|_\infty\le
\omega_f(\delta)+\frac{2\|f\|_\infty}{N\sin^2(\delta/2)}
\qquad(0<\delta\le\pi).
$$
这里用正的核把近处误差限制在 $\omega_f(\delta)$，再用尾界限制远处。固定适当小的 $\delta$ 后让 $N$ 增大，就得到下一节用到的结论：

**定理 5.5（回顾：Fejér 一致收敛定理）。** 若 $f:\mathbb R\to\mathbb C$ 连续且为 $2\pi$ 周期函数，则 $\lim_{N\to\infty}\|\sigma_{N-1}f-f\|_\infty=0$。

**证明。** 在上式中先取小 $\delta$ 控制连续模，再取大 $N$ 控制尾项。

## 5.4 为什么不能去掉“平均”

普通收敛会推出同一极限的平均收敛。比如，若 $S_n f$ 一致趋于 $g$，则由定义 5.1，
$$
\|\sigma_{N-1} f-g\|_\infty
\le \frac1N\sum_{n=0}^{N-1}\|S_n f-g\|_\infty.
$$
给定 $\varepsilon>0$，从某一项起，每项误差都小于 $\varepsilon$，这些项对右端的总贡献至多为 $\varepsilon$。开头固定的有限项除以 $N$ 后趋于零。在一个固定点，把范数换成该点的绝对值，就得到逐点版本。反过来，即使原函数连续，平均收敛也不能保证普通收敛。

**反例 5.6（连续函数的普通部分和可以在一点无界）。** 存在实值连续的 $2\pi$ 周期函数 $f$，使得 $\sup_{n\ge0}|S_n f(0)|=\infty$，但 $\sigma_{N-1} f$ 一致收敛到 $f$。

**证明。** 先为每次截断找一条幅度不大、却会被这次截断明显放大的曲线。对 $n\ge1$，在 $[-\pi,\pi]$ 上取 $g_n(t)=\sin((n+\tfrac12)|t|)$，再作周期延拓。两端取值相同，所以 $g_n$ 连续，且 $\|g_n\|_\infty\le1$。由第二章命题 2.3 的正弦商公式，对 $0<|t|\le\pi$ 有 $D_n(t)=\sin((n+\tfrac12)t)/\sin(t/2)$。用命题 5.2 的积分公式和偶性，得
$$
S_n g_n(0)=\frac1\pi\int_0^\pi
\frac{\sin^2((n+\tfrac12)t)}{\sin(t/2)}\,dt
\ge\frac2\pi\int_0^{(n+\frac12)\pi}\frac{\sin^2u}{u}\,du
\ge\frac1\pi\sum_{r=1}^n\frac1r.
$$
第一个不等式用了 $\sin(t/2)\le t/2$，再换元 $u=(n+\tfrac12)t$。第二个不等式是在每段 $((r-1)\pi,r\pi]$ 上用 $1/u\ge1/(r\pi)$，而 $\sin^2u$ 在该段的积分为 $\pi/2$。所以 $S_n g_n(0)$ 随 $n$ 趋于无穷。

这些 $g_n$ 随 $n$ 改变，还不是所需的反例。为把它们合成一个函数，令 $f_0=0$、$n_0=0$、$a_1=1$。第 $j$ 步已有 $a_j>0$，选 $n_j>n_{j-1}$，使 $a_j S_{n_j}g_{n_j}(0)\ge j+1$。取符号 $s_j\in\{-1,1\}$，让新加的一项在这次截断下与 $S_{n_j}f_{j-1}(0)$ 同号；后者为零时取正号。这里的部分和值都是实数，因为 $D_n$ 为实值。于是
$$
f_j=f_{j-1}+s_j a_jg_{n_j},\qquad |S_{n_j}f_j(0)|\ge j+1.
$$
再取 $a_{j+1}=\min\{a_j/2,\ 1/[2(2n_j+1)]\}$。振幅至少逐步减半，故 $f_j$ 一致收敛到一个实值连续的周期函数 $f$，且 $\|f-f_j\|_\infty\le 2a_{j+1}$。对任意连续周期函数 $h$，每个 $|\widehat h(k)|\le\|h\|_\infty$，所以 $|S_n h(0)|\le(2n+1)\|h\|_\infty$。因此，后续改动对第 $n_j$ 次截断的影响至多为
$$
(2n_j+1)\|f-f_j\|_\infty\le1.
$$
所以 $|S_{n_j}f(0)|\ge j$。而 $f$ 连续且周期，定理 5.5 仍保证其 Fejér 和一致收敛。

## 5.5 跳跃处取左右极限的平均

若原曲线在一点跳跃，把核的质量集中到这一点附近，仍不能消除左右两边的差别。但核是偶函数，所以两边各分到一半质量。点本身填什么值，并不影响积分。

**定理 5.7（跳跃处的 $L^1$ Fejér 极限）。** 第二章练习 2.4 讨论了 Riemann 可积的情形。这里设 $f:\mathbb R\to\mathbb C$ 是 Lebesgue 可积的 $2\pi$ 周期函数，$x_0\in\mathbb R$，允许 $f$ 在 $x_0$ 的邻域之外无界。若有限的单侧极限
$$
a_-=\lim_{t\downarrow0}f(x_0-t),
\qquad a_+=\lim_{t\downarrow0}f(x_0+t)
$$
都存在，则 $\sigma_{N-1} f(x_0)\to(a_-+a_+)/2$。两个极限可以相同，不要求它们等于 $f(x_0)$。

**证明。** 由命题 5.3 的偶性和单位质量，$\int_0^\pi F_{N-1}(t)\,dm(t)=1/2$。将命题 5.2 的积分在原点分开，再把负半轴上的变量换成相反数，得到
$$
\sigma_{N-1} f(x_0)-\frac{a_-+a_+}{2}
=\int_0^\pi
\bigl[(f(x_0-t)-a_-)+(f(x_0+t)-a_+)\bigr]F_{N-1}(t)\,dm(t).
$$
给定 $\varepsilon>0$，由单侧极限取 $0<\delta<\pi$，使 $0<t<\delta$ 时括号里的两个差值各自的绝对值都小于 $\varepsilon$。这部分积分的绝对值至多为 $\varepsilon$，因为半个周期的核质量为 $1/2$。在 $\delta\le t\le\pi$ 上，用命题 5.3 的逐点尾界，积分的绝对值至多为
$$
\frac{\|f\|_1+(|a_-|+|a_+|)/2}{N\sin^2(\delta/2)}.
$$
此处两个平移后的 $|f|$ 积分合起来不超过一个整周期的积分，所以不需要假设 $f$ 在远处有界。固定 $\delta$ 后，后一项趋于零；再利用 $\varepsilon$ 的任意性，即得结论。

**反例 5.8（跳点填成中值也未必一致收敛）。** 令 $h(x)=\operatorname{sgn}(\sin x)$，其中 $\operatorname{sgn}(0)=0$。则 $\sigma_{N-1} h$ 逐点收敛到 $h$，但对每个 $N\ge1$ 都有 $\|\sigma_{N-1} h-h\|_\infty\ge1$。

**证明。** $h$ 有界可积。在 $x=k\pi$ 处，两个单侧极限为 $1$ 和 $-1$，平均值是 $0$；在其他点，两侧都等于附近的常值。故定理 5.7 给出逐点收敛。又因 $h$ 为奇函数、$F_{N-1}$ 为偶函数，命题 5.2 的积分给出 $\sigma_{N-1} h(0)=0$。每个 $\sigma_{N-1} h$ 都是连续的三角多项式，而 $x$ 从右侧趋于 $0$ 时，$h(x)=1$。所以误差的绝对值从右侧趋于 $1$，其上确界至少为 $1$。把跳点本身填对，并不能让跳点附近的误差一起变小。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1**　令 $p(x)=2+\cos x+2\cos(3x)$。求 $\sigma_0p$ 和 $\sigma_2p$。对每个 $N\ge4$，求 $\sigma_{N-1} p$ 与 $\|\sigma_{N-1} p-p\|_\infty$，并与同一批平均中的最后一项 $S_{N-1}p$ 比较。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2**　设 $f,g$ 是可积的 $2\pi$ 周期函数，且对每个非零整数 $k$ 都有 $\widehat f(k)=\widehat g(k)$。证明 $f-g$ 几乎处处等于常数 $\widehat f(0)-\widehat g(0)$。若只假设可积，这个结论能加强成逐点的吗？提示：先用有界截断把第四章的 $L^2$ 收敛扩展到 $L^1$。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3**　设 $f$ 为 $2\pi$ 周期函数，$0<\alpha<1$，且对某个 $L\ge0$ 及所有 $x,y\in\mathbb R$ 有 $|f(x)-f(y)|\le L|x-y|^\alpha$。证明对每个 $N\ge1$，
$$
\|\sigma_{N-1}f-f\|_\infty
\le \frac{L\pi^\alpha}{N^\alpha}\left[
\frac1{1+\alpha}+\frac{1-N^{\alpha-1}}{1-\alpha}\right].
$$
提示：在 $0<|t|\le\pi$ 上用 $F_{N-1}(t)\le\min(N,\pi^2/(Nt^2))$，在 $|t|=\pi/N$ 处分开积分。固定 $N$，令 $\alpha\uparrow1$，观察方括号怎样过渡到第二章练习 2.5 的 Lipschitz 误差项（不要求 $f$ 同时满足所有指数的假设）。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4**　设 $f$ 是可积的 $2\pi$ 周期函数，$U\subset\mathbb R$ 是开集，且 $f$ 在 $U$ 上连续。若 $K$ 是包含在 $U$ 中的非空紧集，证明 $\sigma_{N-1} f$ 在 $K$ 上一致收敛到 $f$。不额外假设 $f$ 在 $U$ 外有界。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5**　在 $[-\pi,\pi]$ 上令 $q(x)=|x|$，再作 $2\pi$ 周期延拓。第二章例题 2.8 已算出此函数的平均；此处只用核证明第二章练习 2.5 的对数在一般 Lipschitz 情形不能省略。先证明 $q$ 满足 Lipschitz 条件且可取 $L=1$，再证明对每个 $N\ge2$，
$$
\sigma_{N-1} q(0)\ge \frac{2}{\pi N}
\sum_{r=1}^{\lfloor N/2\rfloor}\frac1r.
$$
由此说明，即使对这个固定的函数，也不存在与 $N$ 无关的常数 $C$ 使 $\|\sigma_{N-1} q-q\|_\infty\le C/N$ 对所有 $N$ 成立。

</div>
