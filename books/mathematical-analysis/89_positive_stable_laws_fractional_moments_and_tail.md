# 第八十九章 正稳定分布的分数阶矩、精确尾与矩收敛

Laplace 变换 $e^{-\lambda^\alpha}$ 描述了内部正则变化指数对应的典型非负稳定极限。它的概率尾具有幂律，而靠近零点的概率则受到强得多的抑制。这两种行为可通过正阶与负阶分数矩精确表达，并利用上一章的尺度极限进一步研究哪些矩可以随极限传递。弱收敛本身并不保证矩收敛：少量逃向远处的质量可以令正矩发散，而零点处一个很小的原子也足以使负矩无穷。本章明确给出这些现象的例子。

## 89.1 缩放与正阶矩

设 $0<\alpha<1$，$S_\alpha$ 具有变换 $\mathbb E e^{-\lambda S_\alpha}=e^{-\lambda^\alpha}$。若 $S_\alpha'$ 是独立同分布复制，则对 $a,b>0$，

$$
aS_\alpha+bS_\alpha'\ \stackrel{d}{=}\
(a^\alpha+b^\alpha)^{1/\alpha}S_\alpha,
$$

因为两边 Laplace 变换均为 $\exp[-(a^\alpha+b^\alpha)\lambda^\alpha]$。这个恒等式解释了稳定性的命名。

对 $0<q<1$、$x\ge0$，有

$$
x^q=\frac q{\Gamma(1-q)}\int_0^\infty(1-e^{-\lambda x})\lambda^{-q-1}d\lambda,
$$

由换元及分部积分获得。Tonelli 应用于稳定变换，得到

$$
\mathbb E S_\alpha^q=\frac q{\Gamma(1-q)}
\int_0^\infty(1-e^{-\lambda^\alpha})\lambda^{-q-1}d\lambda.
$$

零端被积函数渐近 $\lambda^{\alpha-q-1}$，无穷端渐近 $\lambda^{-q-1}$，故积分有限恰当 $q<\alpha$。此时换元 $u=\lambda^\alpha$，再用前述 Gamma 积分：

$$
\mathbb E S_\alpha^q=\frac{\Gamma(1-q/\alpha)}{\Gamma(1-q)},\qquad 0<q<\alpha.
$$

当 $q\ge\alpha$，$q<1$ 时由积分已知发散，$q\ge1$ 时用 $x^q\ge x^\alpha$ 对 $x\ge1$ 成立，同样得到发散。于是所有有限正阶矩的范围完全确定。

## 89.2 负阶矩与小值界

因为 $\mathbb P(S_\alpha=0)=\lim_{\lambda\to\infty}\mathbb E e^{-\lambda S_\alpha}=0$，负矩有意义。对于 $p>0$，由 Gamma 积分的缩放，

$$
x^{-p}=\frac1{\Gamma(p)}\int_0^\infty\lambda^{p-1}e^{-\lambda x}d\lambda,\qquad x>0.
$$

Tonelli 和换元 $u=\lambda^\alpha$ 得

$$
\mathbb E S_\alpha^{-p}
=\frac{\Gamma(p/\alpha)}{\alpha\Gamma(p)}
=\frac{\Gamma(1+p/\alpha)}{\Gamma(1+p)}.
$$

所有负矩均有限；这与正阶矩只在 $q<\alpha$ 有限形成鲜明对比。使用 Laplace 变换还可直接界定小值概率，因为在 $S_\alpha\le x$ 时 $e^{-\lambda S_\alpha}\ge e^{-\lambda x}$，

$$
\mathbb P(S_\alpha\le x)\le \exp(\lambda x-\lambda^\alpha).
$$

对 $x>0$ 最优化取 $\lambda=(\alpha/x)^{1/(1-\alpha)}$，得到

$$
\mathbb P(S_\alpha\le x)\le
\exp[-(1-\alpha)\alpha^{\alpha/(1-\alpha)}x^{-\alpha/(1-\alpha)}].
$$

这是严格上界，不声称由它本身推出小值概率的精确等价。

## 89.3 大值尾的 Tauber 常数

记 $N(x)=\mathbb P(S_\alpha>x)$。利用 Tonelli 的尾积分公式，

$$
1-e^{-\lambda^\alpha}=
\lambda\int_0^\infty e^{-\lambda x}N(x)dx.
$$

由于左侧当 $\lambda\downarrow0$ 渐近 $\lambda^\alpha$，$N$ 非增且局部可积，应用第八十七章的 Laplace Tauber 反演及单调密度差商，得

$$
\mathbb P(S_\alpha>x)\sim\frac{x^{-\alpha}}{\Gamma(1-\alpha)},\qquad x\to\infty.
$$

更明确地，设 $A(x)=\int_0^xN(u)du$，则 Laplace Tauber 结论给 $A(x)\sim x^{1-\alpha}/\Gamma(2-\alpha)$。对 $c>1$，前后两个区间平均夹住 $N(x)$，再令 $c\downarrow1$，即 $xN(x)/A(x)\to1-\alpha$。常数就由 $\Gamma(2-\alpha)=(1-\alpha)\Gamma(1-\alpha)$ 得到。这是稳定分布本身的尾常数，不仅仅是它的 Lévy 测度尾常数；两者在此首项相同，但所依据的对象及证明不同。

## 89.4 小时间归一化负矩的传递

现在设上一章的 $\psi(0)=0$，$\psi$ 在无穷端正则变化且指数 $\alpha\in(0,1)$，令 $t\downarrow0$，$r_t=\psi^{-1}(1/t)$，$Y_t=r_tX_t$。对于任意 $p>0$，

$$
\mathbb E Y_t^{-p}=\frac1{\Gamma(p)}
\int_0^\infty\lambda^{p-1}
\exp[-\psi(\lambda r_t)/\psi(r_t)]d\lambda.
$$

由于 $\psi$ 无界，$Y_t$ 在零点无原子；公式来自 Tonelli，初始可允许积分无穷。要证明收敛，固定 $0<\gamma<\alpha$，由正则变化存在 $r_0$，当 $r\ge r_0$，$\psi(2r)/\psi(r)\ge 2^\gamma$。反复使用并利用单调性，对任意 $\lambda\ge1$ 及 $r\ge r_0$，取整数 $n$ 满足 $2^n\le\lambda<2^{n+1}$，得

$$
\frac{\psi(\lambda r)}{\psi(r)}\ge2^{n\gamma}\ge2^{-\gamma}\lambda^\gamma.
$$

因此在 $\lambda\ge1$ 时，积分被 $\lambda^{p-1}\exp[-2^{-\gamma}\lambda^\gamma]$ 控制；在 $(0,1)$ 上被 $\lambda^{p-1}$ 控制。两者可积，与充分小的 $t$ 无关。支配收敛证明

$$
\lim_{t\downarrow0}\mathbb E Y_t^{-p}
=\frac{\Gamma(1+p/\alpha)}{\Gamma(1+p)}.
$$

相反，正阶矩未必收敛。取 $\psi(\lambda)=\lambda^\alpha+\lambda^\beta$，$0<\beta<\alpha$。小时间缩放仍趋于 $S_\alpha$，但分布可写成独立稳定变量 $t^{1/\alpha}S_\alpha+t^{1/\beta}S_\beta$ 的和，因 Laplace 变换相同。对 $\beta\le q<\alpha$，每个正时间的 $q$ 阶矩均无穷，即使极限的 $q$ 阶矩有限。类似地，零端增长给出的长时间稳定极限也不能保证负矩收敛：例如 $\psi(\lambda)=(1-e^{-\lambda})^\alpha$ 是 Bernstein 函数（由复合封闭性），零端指数 $\alpha$，但无穷端 $\psi\to1$。故任意 $t>0$ 的 $X_t$ 在零点有质量 $e^{-t}$，负矩总无穷。

## 89.5 习题

<div data-mb-exercise="ch89-ex01">

利用变换唯一性证明 $n^{-1/\alpha}\sum_{j=1}^nS_{\alpha,j}$ 与 $S_\alpha$ 同分布，其中各变量独立同分布。

</div>

<div data-mb-exercise="ch89-ex02">

计算 $\alpha=1/2$ 时 $\mathbb E S_\alpha^{-1}$、$\mathbb E S_\alpha^{-2}$ 和 $\mathbb E S_\alpha^{1/4}$，并给出 $q=1/2$ 的矩是否存在。

</div>

<div data-mb-exercise="ch89-ex03">

对稳定分布的大值尾，使用尾积分公式再次推导有限正矩的临界指数，并解释为何等号点必发散。

</div>

<div data-mb-exercise="ch89-ex04">

对 $\alpha=1/2$ 写出小值概率的显式指数上界，并利用负矩公式独立给出两个多项式小值界，比较它们的量级。

</div>

<div data-mb-exercise="ch89-ex05">

设 $\psi(\lambda)=\lambda^{2/3}+\lambda^{1/3}$。证明短时间归一化变量的每个负阶矩收敛，然而 $1/2$ 阶正矩在每个正时间无穷，而极限的对应矩有限；计算极限的负一阶矩。

</div>

[本章习题解答](SOLUTIONS.md#第八十九章)
