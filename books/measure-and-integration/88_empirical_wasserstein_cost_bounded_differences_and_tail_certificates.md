# 第八十八章　经验运输成本的有界差分、集中不等式与截断界

本章研究经验 Wasserstein 运输成本偏离其期望值的概率。证明 Wasserstein 距离的 $p$ 次方满足有界差分条件，其依据是单样本替换时只需重构质量 $1/n$ 的子耦合，进而建立指数集中不等式及几乎必然收敛速率。最后通过坐标截断和高阶矩条件导出无界分布的显式概率误差上界。

## 88.1 单样本替换的运输成本变化界

设非空 Polish 度量空间 $S$ 的直径为有限数 $D$，$1\le p<\infty$，固定目标 Borel 概率测度 $\mu$。若 $D=0$，则只有一个点，所有运输成本恒为零，集中与误差上界直接成立。以下涉及除以 $D$ 的集中公式均取 $D>0$。对长度为 $n$ 的样本序列定义

$$
F(x_1,\ldots,x_n)=W_p\left(\frac1n\sum_{j=1}^n\delta_{x_j},\mu\right)^p.
$$

若只替换第 $i$ 个样本 $x_i$ 为 $x'_i$，记对应经验测度为 $\nu,\nu'$。我们证明

$$
|W_p(\nu,\mu)^p-W_p(\nu',\mu)^p|\le D^p/n.
$$

取任意 $\varepsilon$-最优耦合 $\gamma$，其第一边缘为 $\nu$、第二边缘为 $\mu$。若 $x_i$ 与其他若干样本重合，设重数为 $m$，则 $\gamma$ 在第一坐标 $x_i$ 的限制测度有质量 $m/n$。取该限制测度的 $1/m$ 倍，得到对应第 $i$ 个样本编号的子耦合 $\gamma_i$，质量 $1/n$，第二边缘为一个子概率测度 $\rho$。从原耦合中扣除 $\gamma_i$ 后，添加 $\delta_{x'_i}\otimes\rho$。新耦合的第一边缘为 $\nu'$，第二边缘仍为 $\mu$，且新增的运输成本至多 $D^p/n$。被扣除子耦合的成本非负。因此

$$
W_p(\nu',\mu)^p\le W_p(\nu,\mu)^p+\varepsilon+D^p/n.
$$

令 $\varepsilon\downarrow0$ 并交换原样本与替换样本，即得绝对值界。这个证明不依赖最优耦合实际达到，只需要近似最优；论证也适用于样本点重合的情形。

若直接将距离而非运输成本视为样本函数，通过三角不等式直接得到的单样本变化界是 $D n^{-1/p}$，在 $p>1$ 时该界的衰减速率较慢。直接重构子耦合可将 Hoeffding 型方差尺度固定为 $1/n$。

## 88.2 运输成本的指数集中不等式

令样本独立同分布，$F=W_p(\mu_n,\mu)^p$。有界差分不等式给

$$
\boxed{\mathbb P(|F-\mathbb EF|\ge t)\le
2\exp(-2nt^2/D^{2p}),\qquad t>0.}
$$

下面给出由条件指数矩推导集中界的证明。令 $M_i=\mathbb E[F\mid X_1,\ldots,X_i]$，则 $M_0=\mathbb EF$、$M_n=F$，差 $M_i-M_{i-1}$ 的条件均值为零。固定前面各样本后，$M_i$ 可表示为对尚未给定的独立样本积分，随 $X_i$ 变化时的取值范围长度至多 $D^p/n$，因为每个固定未来样本下的差分都受该界控制。Hoeffding 引理给条件指数矩上界 $\exp(s^2D^{2p}/(8n^2))$；递归使用全期望，$F-\mathbb EF$ 的指数矩至多 $\exp(s^2D^{2p}/(8n))$。Chernoff 方法令 $s=4nt/D^{2p}$ 得上尾指数 $-2nt^2/D^{2p}$，对相反数同理得到下尾，合并即得双侧界。

特别对任意 $0<\delta<1$，以至少 $1-\delta$ 的概率有

$$
W_p(\mu_n,\mu)^p\le
\mathbb EW_p(\mu_n,\mu)^p
+D^p\sqrt{\frac{\log(2/\delta)}{2n}}.
$$

独立性用于建立条件差分的取值范围界及迭代条件指数矩；若样本存在一般依赖，不能无条件获得同一个集中界。

## 88.3 几乎必然的定量收敛速率

若由第86章可得期望上界 $m_n$，即 $\mathbb EF\le m_n$，则取 $t_n=D^p\sqrt{c\log n/n}$，其中 $c>1/2$。对 $n\ge2$，上面的两侧概率界给 $2n^{-2c}$，其级数收敛。由 Borel–Cantelli 第一引理，对几乎每个样本序列均存在有限指标 $n_0$，使得 $n\ge n_0$ 时

$$
W_p(\mu_n,\mu)^p\le m_n+D^p\sqrt{c\log n/n}.
$$

这给出有界区域中几乎必然的误差上界。若维数 $d>2p$，上述期望上界为 $O(n^{-p/d})$，而集中修正 $\sqrt{\log n/n}=o(n^{-p/d})$，所以几乎必然仍有相同幂次上界。上述方法在低维情形给出含平方根对数因子的上界；不应因此断言该附加项对于所有分布都必须存在。

## 88.4 无界分布的截断与概率误差界

设 $S=\mathbb R^d$，$\mu$ 具有有限 $r$ 阶 Euclidean 矩 $M_r=\mathbb E\|X\|^r<\infty$，其中 $r>p$。若 $M_r=0$，则总体与经验测度几乎必然均为原点质量，距离恒为零；以下可设 $M_r>0$。对 $R>0$，令 $T_R$ 把每个坐标裁剪至 $[-R,R]$，记截断分布 $\mu^R=(T_R)_\#\mu$、经验截断测度 $\mu_n^R=(T_R)_\#\mu_n$。有

$$
\|x-T_Rx\|^p\le\|x\|^p\mathbf1_{\{\|x\|_\infty>R\}},\qquad
\mathbb E\|X-T_RX\|^p\le M_r R^{p-r}.
$$

因此图耦合给 $W_p(\mu,\mu^R)\le(M_r R^{p-r})^{1/p}$。同时经验图耦合及 Markov 不等式说明以至少 $1-\eta$ 的概率（$0<\eta<1$），

$$
W_p(\mu_n,\mu_n^R)\le(M_r R^{p-r}/\eta)^{1/p}.
$$

截断分布支撑于直径 $D_R=2R\sqrt d$ 的立方体。将其线性缩放到单位立方体，由第86章存在只依赖 $d,p$ 的常数 $C_{d,p}$，使
$\mathbb E W_p(\mu_n^R,\mu^R)^p\le C_{d,p}R^p\varsigma_{n,d,p}$，其中 $\varsigma$ 表示第86章给出的三种维数速率（不含常数）。对独立截断样本使用有界差分集中，再由概率并集界及三角不等式，得到以至少 $1-\eta-\delta$ 的概率，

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

其中 $\eta+\delta<1$。由此可根据矩界与所需置信水平选取截断参数。如果增大 $R$，两项尾部误差上界减小，但截断区域的直径增大。该概率上界并不一定达到第87章环带方法的期望运输成本速率；两个界分别控制概率误差与期望误差。

## 88.5 习题

<div data-mb-exercise="ch88-ex01">

证明单样本替换时可将耦合中属于 $x_i$ 的质量按重复样本的编号分解，核对新耦合的两个边缘及其成本。

</div>

<div data-mb-exercise="ch88-ex02">

由运输成本在单坐标替换时的有界差分条件证明 Doob 差分的条件范围长度界，并使用 Hoeffding 引理推导双侧指数集中不等式。

</div>

<div data-mb-exercise="ch88-ex03">

设 $\mu$ 支撑于 $[0,1]$，$p=1$。使用前章 $1/(2\sqrt n)$ 的期望界，给出置信度 $1-\delta$ 下经验距离的显式上界。

</div>

<div data-mb-exercise="ch88-ex04">

设 $d>2p$ 且 $\mu$ 支撑于单位立方体。由 Borel–Cantelli 和期望维数速率证明几乎必然 $W_p(\mu_n,\mu)=O(n^{-1/d})$。

</div>

<div data-mb-exercise="ch88-ex05">

对于截断映射 $T_R$，由有限 $r$ 阶矩核对两项尾部误差和概率并集界。如果 $\eta,\delta$ 固定、$M_r>0$ 固定，令 $\omega_n=\varsigma_{n,d,p}+n^{-1/2}$，选择 $R=\omega_n^{-1/r}$ 并给出所得概率误差界的 $n$ 依赖量级。

</div>

[本章习题解答](SOLUTIONS.md#第八十八章)
