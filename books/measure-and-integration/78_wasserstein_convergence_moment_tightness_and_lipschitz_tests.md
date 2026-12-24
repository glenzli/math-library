# 第七十八章　Wasserstein 收敛、一阶矩尾与一致 Lipschitz 测试

上一章把 Wasserstein 单势对偶推广到一阶可积的 Polish 空间。现在区分它的收敛与通常弱收敛：弱收敛只保留有界连续函数的测试读数，而 $W_1$ 还要控制增长到无穷远的 Lipschitz 势。一阶距离矩的收敛恰好弥补这一不足。本章给出两个方向的完整证明，既控制逃逸质量，也不将一般非紧空间中的连续函数错当成全局一致连续。

## 78.1 从 Wasserstein 到弱收敛

设 $\mu_n,\mu\in\mathcal P_1(M)$，且 $W_1(\mu_n,\mu)\to0$。由上一章可取最优耦合 $\pi_n$，坐标 $(x,y)$ 的边缘分别为 $\mu_n,\mu$。对任意有界连续实函数 $h$，固定 $\epsilon>0$，由 $\mu$ 的紧性取紧集 $K$，使 $\mu(M\setminus K)<\epsilon$。

存在 $\eta>0$，使对所有 $y\in K$ 和任意 $x\in M$ 满足 $d(x,y)\le\eta$ 的情形，$|h(x)-h(y)|<\epsilon$。证明不需要 $h$ 在 $M$ 上一致连续：对每个 $y_0\in K$，取 $\delta_{y_0}>0$ 使 $d(v,y_0)<2\delta_{y_0}$ 时 $|h(v)-h(y_0)|<\epsilon/2$；有限个 $B(y_0,\delta_{y_0})$ 覆盖 $K$，令 $\eta$ 为这些半径最小值的一半。若 $y$ 落在其中一球，且 $d(x,y)\le\eta$，则两点到该中心均小于两倍半径，故得到所求。

现在按 $y\in K$ 且 $d(x,y)\le\eta$ 的好集合与其补集分开，后者的 $\pi_n$ 质量至多 $\epsilon+W_1(\mu_n,\mu)/\eta$。因此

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

所以一阶距离矩也趋向正确极限。

## 78.2 弱收敛加矩收敛控制统一矩尾

现在反过来设 $\mu_n\Rightarrow\mu$，且 $\int r\,d\mu_n\to\int r\,d\mu<\infty$。对固定 $R>0$，$r\wedge R$ 连续有界，故

$$
\int(r-R)_+\,d\mu_n
=\int r\,d\mu_n-\int(r\wedge R)d\mu_n
\longrightarrow\int(r-R)_+\,d\mu.
$$

随 $R\to\infty$，最后的积分趋零，由 $r$ 的可积性。因同时有

$$
r\mathbf1_{\{r>2R\}}\le2(r-R)_+,
$$

便得到

$$
\lim_{R\to\infty}\sup_n\int_{\{r>R\}}r\,d\mu_n=0.
$$

具体说，先为给定容差选择足够大的 $R$ 使极限测度上的 $(r-R)_+$ 积分小；按上述收敛，充分大 $n$ 的同类积分一致小；对于余下有限个 $n$ 各自的一阶矩有限，再增大 $R$ 同时压低它们的尾部。最后替换阈值 $2R$ 得统一尾界。反向用同样截断也说明，若已有弱收敛与统一矩尾，则一阶矩自动收敛。

## 78.3 紧集上一致逼近全体势

记 $\mathcal L_o$ 为上一章的归一化 $1$-Lipschitz 势族。我们希望从逐个势的积分收敛推出全族一致收敛。由于 $|f|\le r$，78.2 的统一矩尾先保证对任意固定 $f\in\mathcal L_o$，

$$
\int f\,d(\mu_n-\mu)\to0.
$$

证明：对截断 $f_R=\max(-R,\min(f,R))$，它连续有界，弱收敛给积分差趋零；而 $|f-f_R|\le r\mathbf1_{\{r>R\}}$，所以将 $R\to\infty$ 时两测度的截断误差一致消失。

进一步，给定 $\epsilon>0$，存在紧集 $K$，使同时

$$
\sup_n\int_{M\setminus K}r\,d\mu_n<\epsilon,\qquad
\int_{M\setminus K}r\,d\mu<\epsilon.
$$

事实上，由统一矩尾，选 $R\ge1$ 使 $r>R$ 的部分积分小于 $\epsilon/2$；弱收敛的概率测度族在 Polish 空间上一致紧（Prokhorov 定理），可再取紧集 $K$，使 $\sup_n\mu_n(M\setminus K)<\epsilon/(2R)$，同时对 $\mu$ 也成立。于是 $r\le R$ 的剩余质量积分同样小于 $\epsilon/2$，得到所求。

在此紧集 $K$ 上，$\mathcal L_o$ 的限制族一致有界（因为 $r$ 在 $K$ 上有界）且等度连续。Arzelà–Ascoli 定理说明该族全有界；因此有有限多个来自原函数族的势 $f_1,\ldots,f_m$，使任意 $f\in\mathcal L_o$ 存在某 $j$ 令 $\sup_K|f-f_j|\le\epsilon$。在 $M\setminus K$ 上则用 $|f-f_j|\le2r$。于是

$$
\begin{aligned}
\left|\int f\,d(\mu_n-\mu)\right|
&\le \left|\int f_j\,d(\mu_n-\mu)\right|
+\int |f-f_j|\,d(\mu_n+\mu)\\
&\le\max_j\left|\int f_j\,d(\mu_n-\mu)\right|+2\epsilon+4\epsilon .
\end{aligned}
$$

第一项由有限性及单势逐个收敛而趋零。对全部 $f$ 取上确界后，上一章对偶式及 $\epsilon$ 的任意性给出 $W_1(\mu_n,\mu)\to0$。

## 78.4 等价收敛判据与反例

综上：

**定理 78.1。** 在 Polish 空间的 $\mathcal P_1(M)$ 上，以下三种条件等价：

1. $W_1(\mu_n,\mu)\to0$；
2. $\mu_n\Rightarrow\mu$ 且 $\int d(o,x)d\mu_n(x)\to\int d(o,x)d\mu(x)$；
3. $\mu_n\Rightarrow\mu$ 且 $\lim_{R\to\infty}\sup_n\int_{\{d(o,x)>R\}}d(o,x)d\mu_n(x)=0$。

**证明。** 第78.1节已由耦合和对偶证明条件1推出条件2；第78.2节由截断证明条件2与3等价；第78.3节由紧集上势族有限网及矩尾控制证明条件3推出条件1。这些论证全部在本章内给出，调用 Prokhorov 一致紧性及 Arzelà–Ascoli 全有界性。

一阶矩或统一矩尾条件均不依赖所选基点，因为本定理适用于每个固定基点；也可直接由两基点距离之差有界连续核对矩收敛的独立性。若 $M$ 紧，距离函数有界，两个附加条件由弱收敛自动满足，恢复第76章的结论。

作为非紧反例，在实线上取 $\mu_n=(1-n^{-1})\delta_0+n^{-1}\delta_{n}$，则有界连续测试的误差不超过 $2\|h\|_\infty/n$，确实弱收敛到 $\delta_0$；但目标边缘为单点的运输没有其他选择，所以 $W_1(\mu_n,\delta_0)=\int|x|d\mu_n=1$。若改为 $\nu_n=(1-n^{-2})\delta_0+n^{-2}\delta_n$，则同样弱收敛，但矩为 $1/n$，故 $W_1$ 距离也趋零。小概率质量出现在非常遥远之处时，质量本身不够，还必须计算运输距离与质量的乘积。

## 78.5 习题

<div data-mb-exercise="ch78-ex01">

证明 $W_1$ 收敛推出弱收敛和一阶矩收敛。尤其说明连续函数在非紧空间上不必一致连续时如何利用极限测度的紧集。

</div>

<div data-mb-exercise="ch78-ex02">

在弱收敛前提下证明一阶矩收敛等价于统一矩尾，并写出 $(r-R)_+$ 截断的关键不等式。

</div>

<div data-mb-exercise="ch78-ex03">

在弱收敛与统一矩尾的条件下，证明每个固定 $f\in\mathcal L_o$ 的积分差趋零，并证明存在使全族边缘的外部一阶矩同时很小的紧集。

</div>

<div data-mb-exercise="ch78-ex04">

利用 Arzelà–Ascoli 定理和对偶公式把逐个 Lipschitz 势收敛升级为 $W_1$ 收敛，核查紧集外的误差估计。

</div>

<div data-mb-exercise="ch78-ex05">

在实线上对任意 $\theta>0$ 取 $\mu_n^{(\theta)}=(1-n^{-\theta})\delta_0+n^{-\theta}\delta_n$。证明其弱极限，并按 $\theta$ 的不同范围判定 $W_1(\mu_n^{(\theta)},\delta_0)$ 的极限与一阶矩尾的情形。

</div>

[本章习题解答](SOLUTIONS.md#第七十八章)
