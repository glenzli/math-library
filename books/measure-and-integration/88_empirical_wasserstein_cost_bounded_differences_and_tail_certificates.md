# 第八十八章　经验运输成本的有界差分、集中不等式与截断界

此前的经验 Wasserstein 速率都是期望意义下的结果。如果需要说一次实际抽样以多大概率达到某种误差容限，还必须控制期望附近的随机波动。关键是将 Wasserstein 距离的 $p$ 次方本身当作样本函数，而非先对距离应用有界差分：修改一个样本只需重新安排质量 $1/n$ 的运输，因此成本的变化具有比直接使用度量三角不等式更好的统一控制。本章由这个事实推导指数集中与几乎处处的误差上界，再说明无界分布可以通过截断结合矩条件得到显式概率证书。

## 88.1 单个样本变化的运输成本界

设度量空间 $S$ 的直径有限 $D$，固定目标概率测度 $\mu$。对长度为 $n$ 的样本序列定义

$$
F(x_1,\ldots,x_n)=W_p\left(\frac1n\sum_{j=1}^n\delta_{x_j},\mu\right)^p.
$$

若只替换第 $i$ 个样本 $x_i$ 为 $x'_i$，记对应经验测度为 $\nu,\nu'$。我们证明

$$
|W_p(\nu,\mu)^p-W_p(\nu',\mu)^p|\le D^p/n.
$$

取任意 $\varepsilon$-最优耦合 $\gamma$，其第一边缘为 $\nu$、第二边缘为 $\mu$。若 $x_i$ 与其他若干样本重合，设重数为 $m$，则 $\gamma$ 在第一坐标 $x_i$ 的限制测度有质量 $m/n$。取该限制测度的 $1/m$ 倍，得到专属于第 $i$ 个标签的子耦合 $\gamma_i$，质量 $1/n$，第二边缘为某个次概率 $\rho$。移去 $\gamma_i$ 后，添加 $\delta_{x'_i}\otimes\rho$。新耦合的第一边缘为 $\nu'$，第二边缘仍为 $\mu$，且新添成本至多 $D^p/n$。原来的被移除成本非负。因此

$$
W_p(\nu',\mu)^p\le W_p(\nu,\mu)^p+\varepsilon+D^p/n.
$$

令 $\varepsilon\downarrow0$ 并反向交换两个样本，即得绝对值界。这个证明不依赖最优耦合实际达到，只需要近似最优；重复样本亦不会破坏质量标记。

相比之下把距离而非成本视作函数，通过三角不等式直接得到的单样本变化界是 $D n^{-1/p}$，在 $p>1$ 时尺度较差。对成本直接重排可以将 Hoeffding 型方差尺度固定为 $1/n$。

## 88.2 指数集中

令样本独立同分布，$F=W_p(\mu_n,\mu)^p$。有界差分不等式给

$$
\boxed{\mathbb P(|F-\mathbb EF|\ge t)\le
2\exp(-2nt^2/D^{2p}),\qquad t>0.}
$$

下面回顾其证明结构，以明确独立性在何处使用。令 $M_i=\mathbb E[F\mid X_1,\ldots,X_i]$，则 $M_0=\mathbb EF$、$M_n=F$，差 $M_i-M_{i-1}$ 的条件均值为零。固定之前的坐标后，$M_i$ 可看成对未来独立样本的期望，随 $X_i$ 变化的范围长度至多 $D^p/n$，因为每个固定未来样本下的差分都受该界控制。Hoeffding 引理给条件指数矩上界 $\exp(s^2D^{2p}/(8n^2))$；递归使用全期望，$F-\mathbb EF$ 的指数矩至多 $\exp(s^2D^{2p}/(8n))$。Chernoff 方法令 $s=4nt/D^{2p}$ 得上尾指数 $-2nt^2/D^{2p}$，负的差同理得到下尾，再合并。

特别对任意 $0<\delta<1$，以至少 $1-\delta$ 的概率有

$$
W_p(\mu_n,\mu)^p\le
\mathbb EW_p(\mu_n,\mu)^p
+D^p\sqrt{\frac{\log(2/\delta)}{2n}}.
$$

注意独立性用于条件均值范围以及条件指数矩的迭代；若样本存在一般依赖，不能无条件获得同一个集中界。

## 88.3 几乎处处的定量收敛

若由第86章可得期望上界 $m_n$，即 $\mathbb EF\le m_n$，则取 $t_n=D^p\sqrt{c\log n/n}$，其中 $c>1/2$。对 $n\ge2$，上面的两侧概率界给 $2n^{-2c}$，其级数收敛。由 Borel–Cantelli 第一引理，几乎所有实现都存在某个有限样本阈值 $n_0$，使得 $n\ge n_0$ 时

$$
W_p(\mu_n,\mu)^p\le m_n+D^p\sqrt{c\log n/n}.
$$

这给出有界区域中几乎处处的定量证书。若维数 $d>2p$，期望项通常为 $O(n^{-p/d})$，而集中修正 $\sqrt{\log n/n}=o(n^{-p/d})$，所以几乎处处仍有相同幂次上界。低维情形则由上述方法给出平方根对数修正；不应因此断言该附加项对于所有分布都必须存在。

## 88.4 无界分布的截断概率界

设 $S=\mathbb R^d$，$\mu$ 具有有限 $r$ 阶 Euclidean 矩 $M_r=\mathbb E\|X\|^r<\infty$，其中 $r>p$。对 $R>0$，令 $T_R$ 把每个坐标裁剪至 $[-R,R]$，记截断分布 $\mu^R=(T_R)_\#\mu$、经验截断测度 $\mu_n^R=(T_R)_\#\mu_n$。有

$$
\|x-T_Rx\|^p\le\|x\|^p\mathbf1_{\{\|x\|_\infty>R\}},\qquad
\mathbb E\|X-T_RX\|^p\le M_r R^{p-r}.
$$

因此图耦合给 $W_p(\mu,\mu^R)\le(M_r R^{p-r})^{1/p}$。同时经验图耦合及 Markov 不等式说明以至少 $1-\eta$ 的概率（$0<\eta<1$），

$$
W_p(\mu_n,\mu_n^R)\le(M_r R^{p-r}/\eta)^{1/p}.
$$

截断分布支撑于直径 $D_R=2R\sqrt d$ 的立方体。将其线性缩放到单位立方体，由第86章存在只依赖 $d,p$ 的常数 $C_{d,p}$，使
$\mathbb E W_p(\mu_n^R,\mu^R)^p\le C_{d,p}R^p\varsigma_{n,d,p}$，其中 $\varsigma$ 表示上一章的三种维数速率（不含常数）。对独立截断样本使用有界差分集中，再由并集概率界及三角不等式，得到以至少 $1-\eta-\delta$ 的概率，

$$
\boxed{
\begin{aligned}
W_p(\mu_n,\mu)
\le&(M_rR^{p-r})^{1/p}
+(M_rR^{p-r}/\eta)^{1/p}\\
&+\left[C_{d,p}R^p\varsigma_{n,d,p}
+D_R^p\sqrt{\frac{\log(2/\delta)}{2n}}\right]^{1/p}.
\end{aligned}}
$$

其中 $\eta+\delta<1$。这给出可按矩信息和风险容限选择的截断证书。如果增大 $R$，两种尾部费用下降，但中间区域的直径成本增大。该方法易于使用，却不一定达到第87章环带方法的尖锐期望速率；两者解决的是相关但不完全相同的误差控制问题。

## 88.5 习题

<div data-mb-exercise="ch88-ex01">

严格证明单样本替换时可以将耦合中属于 $x_i$ 的质量按标签重数分拆，核对新耦合的两个边缘及其成本。

</div>

<div data-mb-exercise="ch88-ex02">

由成本的单坐标有界差分证明 Doob 差分的条件范围长度界，并使用 Hoeffding 引理完整推导双侧指数集中。

</div>

<div data-mb-exercise="ch88-ex03">

设 $\mu$ 支撑于 $[0,1]$，$p=1$。使用前章 $1/(2\sqrt n)$ 的期望界，给出置信度 $1-\delta$ 下经验距离的显式上界。

</div>

<div data-mb-exercise="ch88-ex04">

设 $d>2p$ 且 $\mu$ 支撑于单位立方体。由 Borel–Cantelli 和期望维数速率证明几乎处处 $W_p(\mu_n,\mu)=O(n^{-1/d})$。

</div>

<div data-mb-exercise="ch88-ex05">

对于截断映射 $T_R$，由有限 $r$ 阶矩核对两个尾部费用和概率并集界。如果 $\eta,\delta$ 固定、$M_r>0$ 固定，令 $\omega_n=\varsigma_{n,d,p}+n^{-1/2}$，选择 $R=\omega_n^{-1/r}$ 并给出该证书的 $n$ 依赖量级。

</div>

[本章习题解答](SOLUTIONS.md#第八十八章)
