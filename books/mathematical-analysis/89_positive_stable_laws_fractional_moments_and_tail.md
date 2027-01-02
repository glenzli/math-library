# 第八十九章　正稳定分布的分数阶矩、概率尾及矩收敛

Laplace 变换 $e^{-\lambda^\alpha}$ 确定内部指数下的正稳定分布。本章计算其正阶及负阶分数矩，证明大值尾的幂律渐近，并给出小值概率的指数上界。利用上一章的尺度极限研究矩收敛，说明弱收敛不足以推出正、负阶矩的收敛。

## 89.1　稳定性与正阶矩

设 $0<\alpha<1$，$S_\alpha$ 具有变换 $\mathbb E e^{-\lambda S_\alpha}=e^{-\lambda^\alpha}$。若 $S_\alpha'$ 与 $S_\alpha$ 独立且同分布，则对 $a,b>0$，

$$
aS_\alpha+bS_\alpha'\ \stackrel{d}{=}\
(a^\alpha+b^\alpha)^{1/\alpha}S_\alpha,
$$

因为两边 Laplace 变换均为 $\exp[-(a^\alpha+b^\alpha)\lambda^\alpha]$。该分布恒等式体现了稳定性。

对 $0<q<1$、$x\ge0$，有

$$
x^q=\frac q{\Gamma(1-q)}\int_0^\infty(1-e^{-\lambda x})\lambda^{-q-1}d\lambda,
$$

当 $x>0$ 时作变量代换 $u=\lambda x$ 并分部积分；边界项在零处为 $O(u^{1-q})$、在无穷处趋零。$x=0$ 时两边均为零。应用 Tonelli 定理并代入稳定分布的 Laplace 变换，得到

$$
\mathbb E S_\alpha^q=\frac q{\Gamma(1-q)}
\int_0^\infty(1-e^{-\lambda^\alpha})\lambda^{-q-1}d\lambda.
$$

零端被积函数渐近 $\lambda^{\alpha-q-1}$，无穷端渐近 $\lambda^{-q-1}$，故积分有限当且仅当 $q<\alpha$。此时换元 $u=\lambda^\alpha$，再用前述 Gamma 积分：

$$
\mathbb E S_\alpha^q=\frac{\Gamma(1-q/\alpha)}{\Gamma(1-q)},\qquad 0<q<\alpha.
$$

当 $q\ge\alpha$，$q<1$ 时由积分已知发散，$q\ge1$ 时，因 $0\le x^\alpha\le1$（$0\le x\le1$），已知的 $\alpha$ 阶矩发散来自 $x>1$；由 $x^q\ge x^\alpha$（$x\ge1$）知该矩也发散。于是所有得到全部有限正阶矩的范围。

## 89.2　负阶矩及小值概率上界

因为 $\mathbb P(S_\alpha=0)=\lim_{\lambda\to\infty}\mathbb E e^{-\lambda S_\alpha}=0$，负阶矩有定义。对于 $p>0$，由 Gamma 积分的缩放，

$$
x^{-p}=\frac1{\Gamma(p)}\int_0^\infty\lambda^{p-1}e^{-\lambda x}d\lambda,\qquad x>0.
$$

Tonelli 和换元 $u=\lambda^\alpha$ 得

$$
\mathbb E S_\alpha^{-p}
=\frac{\Gamma(p/\alpha)}{\alpha\Gamma(p)}
=\frac{\Gamma(1+p/\alpha)}{\Gamma(1+p)}.
$$

所有负阶矩均有限，而正阶矩只在 $q<\alpha$ 时有限。使用 Laplace 变换还可直接估计小值概率，因为对于 $x>0$、$\lambda>0$，在 $S_\alpha\le x$ 时 $e^{-\lambda S_\alpha}\ge e^{-\lambda x}$，

$$
\mathbb P(S_\alpha\le x)\le \exp(\lambda x-\lambda^\alpha).
$$

对于固定的 $x>0$，上述指数上界的对数 $\lambda x-\lambda^\alpha$ 对 $\lambda>0$ 严格凸（其二阶导数为 $\alpha(1-\alpha)\lambda^{\alpha-2}>0$），故唯一驻点 $\lambda=(\alpha/x)^{1/(1-\alpha)}$ 给出全局最小值，因此

$$
\mathbb P(S_\alpha\le x)\le
\exp[-(1-\alpha)\alpha^{\alpha/(1-\alpha)}x^{-\alpha/(1-\alpha)}].
$$

这是显式上界，尚不能由此推出小值概率的精确渐近等价。

## 89.3　大值概率尾的 Tauber 型渐近

记 $N(x)=\mathbb P(S_\alpha>x)$。利用 Tonelli 的尾积分公式，

$$
1-e^{-\lambda^\alpha}=
\lambda\int_0^\infty e^{-\lambda x}N(x)dx.
$$

由于左侧本身具有 Lévy 型积分表示 $\int(1-e^{-\lambda s})\,d\operatorname{Law}(S_\alpha)(s)$，其表示测度为原分布（非稳定过程的 Lévy 测度），且满足加权条件；又当 $\lambda\downarrow0$ 左侧渐近 $\lambda^\alpha$，$N$ 非增且局部可积，应用第八十七章的 Laplace Tauber 反演及单调密度差商，得

$$
\mathbb P(S_\alpha>x)\sim\frac{x^{-\alpha}}{\Gamma(1-\alpha)},\qquad x\to\infty.
$$

具体地，设 $A(x)=\int_0^xN(u)du$，则 Laplace Tauber 结论给 $A(x)\sim x^{1-\alpha}/\Gamma(2-\alpha)$。对 $c>1$，前后两个区间平均夹住 $N(x)$，再令 $c\downarrow1$，即 $xN(x)/A(x)\to1-\alpha$。渐近常数由 $\Gamma(2-\alpha)=(1-\alpha)\Gamma(1-\alpha)$ 得到。这是稳定分布的概率尾常数。虽然其首项与该分布的 Lévy 测度尾一致，但概率尾和 Lévy 尾属于不同测度，所用推导亦有区别。

## 89.4　短时间归一化的矩收敛与反例

设上一章的 $\psi(0)=0$，$\psi$ 在无穷端正则变化且指数 $\alpha\in(0,1)$，令 $t\downarrow0$，$r_t=\psi^{-1}(1/t)$，$Y_t=r_tX_t$。对于任意 $p>0$，

$$
\mathbb E Y_t^{-p}=\frac1{\Gamma(p)}
\int_0^\infty\lambda^{p-1}
\exp[-\psi(\lambda r_t)/\psi(r_t)]d\lambda.
$$

由于 $\psi$ 无界，$Y_t$ 在零点无原子；公式来自 Tonelli，在积分有限性得到证明前，可将其理解为扩展非负积分。要证明收敛，固定 $0<\gamma<\alpha$，由正则变化存在 $r_0$，当 $r\ge r_0$，$\psi(2r)/\psi(r)\ge 2^\gamma$。迭代该比值界并利用单调性，对任意 $\lambda\ge1$ 及 $r\ge r_0$，取整数 $n$ 满足 $2^n\le\lambda<2^{n+1}$，得

$$
\frac{\psi(\lambda r)}{\psi(r)}\ge2^{n\gamma}\ge2^{-\gamma}\lambda^\gamma.
$$

因此在 $\lambda\ge1$ 时，被积函数由 $\lambda^{p-1}\exp[-2^{-\gamma}\lambda^\gamma]$ 控制（仅需充分小的 $t$ 使 $r_t\ge r_0$）；在 $(0,1)$ 上被 $\lambda^{p-1}$ 控制。两者可积，与充分小的 $t$ 无关。支配收敛证明

$$
\lim_{t\downarrow0}\mathbb E Y_t^{-p}
=\frac{\Gamma(1+p/\alpha)}{\Gamma(1+p)}.
$$

但正阶矩未必收敛。取 $\psi(\lambda)=\lambda^\alpha+\lambda^\beta$，$0<\beta<\alpha$。小时间缩放仍趋于 $S_\alpha$，由 Laplace 变换唯一性知 $X_t$ 同分布于相互独立的稳定变量之和 $t^{1/\alpha}S_\alpha+t^{1/\beta}S_\beta$；乘以正的有限系数 $r_t$ 不改变矩的有限性。对 $\beta\le q<\alpha$，每个正时间的 $q$ 阶矩均无穷，尽管极限分布的 $q$ 阶矩有限。类似地，零端增长给出的长时间稳定极限也不能保证负矩收敛：例如 $\psi(\lambda)=(1-e^{-\lambda})^\alpha$ 是 Bernstein 函数（由第71.2节一般 Bernstein 函数的复合闭性），零端指数 $\alpha$，但无穷端 $\psi\to1$。故由 $\lim_{\lambda\to\infty}e^{-t\psi(\lambda)}=e^{-t}$ 知任意 $t>0$ 的 $X_t$ 在零点具有原子质量 $e^{-t}$，负矩总无穷。

## 89.5 习题

<div data-mb-exercise="ch89-ex01">

**习题 89.1（独立和的稳定缩放）。** 利用变换唯一性证明 $n^{-1/\alpha}\sum_{j=1}^nS_{\alpha,j}$ 与 $S_\alpha$ 同分布，其中各变量独立同分布。

</div>

<div data-mb-exercise="ch89-ex02">

**习题 89.2（分数阶矩的显式计算）。** 计算 $\alpha=1/2$ 时 $\mathbb E S_\alpha^{-1}$、$\mathbb E S_\alpha^{-2}$ 和 $\mathbb E S_\alpha^{1/4}$，并给出 $q=1/2$ 的矩是否存在。

</div>

<div data-mb-exercise="ch89-ex03">

**习题 89.3（有限正阶矩的临界指数）。** 对稳定分布的大值尾，使用尾积分公式再次推导有限正矩的临界指数，并解释为何等号点必发散。

</div>

<div data-mb-exercise="ch89-ex04">

**习题 89.4（指数上界与多项式上界）。** 对 $\alpha=1/2$ 写出小值概率的显式指数上界，并利用负矩公式独立给出两个多项式小值界，比较它们的量级。

</div>

<div data-mb-exercise="ch89-ex05">

**习题 89.5（正负阶矩收敛的差别）。** 设 $\psi(\lambda)=\lambda^{2/3}+\lambda^{1/3}$。证明短时间归一化变量的每个负阶矩收敛，然而 $1/2$ 阶正矩在每个正时间无穷，而极限的对应矩有限；计算极限的负一阶矩。

</div>

[本章习题解答](SOLUTIONS.md#第八十九章)
