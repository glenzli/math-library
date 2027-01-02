# 第七十八章　Wasserstein 收敛的弱收敛与一阶矩判据

上一章建立了具有有限一阶绝对矩的 Polish 空间上概率测度的 Wasserstein 对偶。本章证明，$W_1$ 收敛等价于概率测度的弱收敛与一阶距离矩收敛同时成立。关键是由矩收敛得到尾部积分的一致估计，再结合紧集上的等度连续性控制整个归一化 Lipschitz 势函数族。

## 78.1 Wasserstein 收敛蕴含弱收敛与矩收敛

设 $\mu_n,\mu\in\mathcal P_1(M)$，且 $W_1(\mu_n,\mu)\to0$。由上一章可取最优耦合 $\pi_n$，坐标 $(x,y)$ 的边缘分别为 $\mu_n,\mu$。对任意有界连续实函数 $h$，固定 $0<\epsilon<1$，由 $\mu$ 的紧性取紧集 $K$，使 $\mu(M\setminus K)<\epsilon$。

存在 $\eta>0$，使对所有 $y\in K$ 和任意 $x\in M$ 满足 $d(x,y)\le\eta$ 时，$|h(x)-h(y)|<\epsilon$。证明不需要 $h$ 在 $M$ 上一致连续：对每个 $y_0\in K$，取 $\delta_{y_0}>0$ 使 $d(v,y_0)<2\delta_{y_0}$ 时 $|h(v)-h(y_0)|<\epsilon/2$；取有限个 $B(y_0,\delta_{y_0})$ 覆盖 $K$，令 $\eta$ 为这些半径最小值的一半。若 $y$ 属于其中一个球，且 $d(x,y)\le\eta$，则两点到该中心均小于两倍半径，即可得到所需估计。

将积分按 $y\in K$ 且 $d(x,y)\le\eta$ 所确定的集合及其补集分解，由 Markov 不等式及第二边缘固定，补集的 $\pi_n$ 测度至多 $\epsilon+W_1(\mu_n,\mu)/\eta$。因此

$$
\left|\int h\,d(\mu_n-\mu)\right|
\le\epsilon+2\|h\|_\infty\left(\epsilon+\frac{W_1(\mu_n,\mu)}{\eta}\right).
$$

固定 $\epsilon,\eta$，先令 $n\to\infty$，最后令 $\epsilon\downarrow0$，便得 $\mu_n\Rightarrow\mu$。

与此同时 $r(x)=d(o,x)$ 是归一化 $1$-Lipschitz 势。一阶矩有限且由对偶式

$$
\left|\int r\,d\mu_n-\int r\,d\mu\right|
\le W_1(\mu_n,\mu).
$$

所以一阶距离矩也收敛至极限测度的一阶距离矩。

## 78.2 弱收敛与一阶矩收敛的尾部判据

反之，设 $\mu_n\Rightarrow\mu$，且 $\int r\,d\mu_n\to\int r\,d\mu<\infty$。对固定 $R>0$，$r\wedge R$ 连续有界，故

$$
\int(r-R)_+\,d\mu_n
=\int r\,d\mu_n-\int(r\wedge R)d\mu_n
\longrightarrow\int(r-R)_+\,d\mu.
$$

随 $R\to\infty$，由 $r$ 的可积性可知右端的积分趋于零。又因

$$
r\mathbf1_{\{r>2R\}}\le2(r-R)_+,
$$

便得到

$$
\lim_{R\to\infty}\sup_n\int_{\{r>R\}}r\,d\mu_n=0.
$$

具体而言，先为给定容差选择足够大的 $R$ 使极限测度上的 $(r-R)_+$ 积分任意小；按上述收敛，指标充分大的 $n$ 对应的积分均小于指定正数；对于余下有限个 $n$ 各自的一阶矩有限，再增大 $R$ 同时使相应尾部积分任意小。再用 $2R$ 为截尾阈值，即得一致尾部积分估计。反之，通过同样的截断论证可知，若已有弱收敛与统一矩尾，则一阶矩自动收敛。

## 78.3 归一化 Lipschitz 势的积分一致收敛

记 $\mathcal L_o$ 为上一章的归一化 $1$-Lipschitz 势族。下面由每个固定势函数的积分收敛推出全族积分的一致收敛。由于 $|f|\le r$，78.2 的统一矩尾先保证对任意固定 $f\in\mathcal L_o$，

$$
\int f\,d(\mu_n-\mu)\to0.
$$

证明：对截断 $f_R=\max(-R,\min(f,R))$，它连续有界，由弱收敛得相应积分差趋于零；而 $|f-f_R|\le r\mathbf1_{\{r>R\}}$，故 $R\to\infty$ 时两测度的截断积分误差一致趋于零。

进一步，给定 $\epsilon>0$，存在紧集 $K$，使同时

$$
\sup_n\int_{M\setminus K}r\,d\mu_n<\epsilon,\qquad
\int_{M\setminus K}r\,d\mu<\epsilon.
$$

事实上，由序列的统一矩尾及极限测度的一阶绝对矩可积性，选 $R\ge1$ 使 $r>R$ 的尾部积分小于 $\epsilon/2$；弱收敛的概率测度族在 Polish 空间上一致紧（Prokhorov 定理），可再取紧集 $K$，使 $\sup_n\mu_n(M\setminus K)<\epsilon/(2R)$，同时对 $\mu$ 也成立。于是 $r\le R$ 的在紧集补集上的相应积分同样小于 $\epsilon/2$，得到所求。

在此紧集 $K$ 上，$\mathcal L_o$ 的限制族一致有界（因为 $r$ 在 $K$ 上有界）且等度连续。Arzelà–Ascoli 定理说明限制函数族在一致范数下相对紧，因而全有界；因此可选取有限个原函数族中的势 $f_1,\ldots,f_m$，使任意 $f\in\mathcal L_o$ 存在某 $j$ 令 $\sup_K|f-f_j|\le\epsilon$。在 $M\setminus K$ 上则利用 $|f-f_j|\le2r$。于是

$$
\begin{aligned}
\left|\int f\,d(\mu_n-\mu)\right|
&\le \left|\int f_j\,d(\mu_n-\mu)\right|
+\int |f-f_j|\,d(\mu_n+\mu)\\
&\le\max_j\left|\int f_j\,d(\mu_n-\mu)\right|+2\epsilon+4\epsilon .
\end{aligned}
$$

第一项由有限性及各固定势函数的积分收敛而趋零。对全体势函数 $f$ 取上确界后，上一章对偶式及 $\epsilon$ 的任意性给出 $W_1(\mu_n,\mu)\to0$。

## 78.4 Wasserstein 收敛的等价判据

综上：

**定理 78.1。** 在 Polish 空间的 $\mathcal P_1(M)$ 上，以下三种条件等价：

1. $W_1(\mu_n,\mu)\to0$；
2. $\mu_n\Rightarrow\mu$ 且 $\int d(o,x)d\mu_n(x)\to\int d(o,x)d\mu(x)$；
3. $\mu_n\Rightarrow\mu$ 且 $\lim_{R\to\infty}\sup_n\int_{\{d(o,x)>R\}}d(o,x)d\mu_n(x)=0$。

**证明。** 第78.1节已由耦合和对偶证明条件1推出条件2；第78.2节由截断证明条件2与3等价；第78.3节由紧集上势族有限网及矩尾控制证明条件3推出条件1。上述论证使用了 Prokhorov 一致紧性及 Arzelà–Ascoli 的全有界性结论。

一阶矩或统一矩尾条件均不依赖所选基点，因为本定理适用于每个固定基点；亦可由两基点距离之差有界连续验证一阶矩收敛与基点选取无关。若 $M$ 紧，基点距离函数有界连续，两个附加条件由弱收敛自动满足，恢复第76章的结论。

作为非紧反例，在实线上考虑 $\mu_n=(1-n^{-1})\delta_0+n^{-1}\delta_{n}$，则有界连续测试的误差不超过 $2\|h\|_\infty/n$，确实弱收敛到 $\delta_0$；但当第二边缘为一个 Dirac 测度时，耦合唯一，所以 $W_1(\mu_n,\delta_0)=\int|x|d\mu_n=1$。若改为 $\nu_n=(1-n^{-2})\delta_0+n^{-2}\delta_n$，则同样弱收敛，但矩为 $1/n$，故 $W_1$ 距离也趋零。这两个例子表明弱收敛不足以控制一阶距离矩，必须同时考察概率质量与到基点距离的乘积。

## 78.5 习题

<div data-mb-exercise="ch78-ex01">

证明 $W_1$ 收敛推出弱收敛和一阶矩收敛。并说明连续函数在非紧空间上不必一致连续时如何利用极限测度的紧集。

</div>

<div data-mb-exercise="ch78-ex02">

在边缘及极限均属于 $\mathcal P_1(M)$ 且弱收敛的前提下证明一阶矩收敛等价于统一矩尾，并写出 $(r-R)_+$ 截断的关键不等式。

</div>

<div data-mb-exercise="ch78-ex03">

在弱收敛与统一矩尾的条件下，证明对每个固定 $f\in\mathcal L_o$ 的积分差趋零，并证明存在紧集，使全部测度在其补集上的一阶绝对矩积分一致任意小。

</div>

<div data-mb-exercise="ch78-ex04">

利用 Arzelà–Ascoli 定理和对偶公式由各固定 Lipschitz 势的积分收敛推出 $W_1$ 收敛，给出紧集补集上的积分误差估计。

</div>

<div data-mb-exercise="ch78-ex05">

在实线上对任意 $\theta>0$ 取 $\mu_n^{(\theta)}=(1-n^{-\theta})\delta_0+n^{-\theta}\delta_n$。证明其弱极限，并按 $\theta$ 的不同范围判定 $W_1(\mu_n^{(\theta)},\delta_0)$ 的极限与一阶矩尾的情形。

</div>

[本章习题解答](SOLUTIONS.md#第七十八章)
