# 习题解答

## 第一章　单点热浴

<div data-mb-solution="solution-spin-heatbath-local-field" data-mb-for="spin-heatbath-local-field">

**练习 1.1 解答。** 两端都为正时，中点的局部场为 $2K=\ln 3$。按正负号的条件权重 $e^{2K}$ 和 $e^{-2K}$，抽到正号的概率是 $3/(3+1/3)=9/10$。两端符号相反时，两个贡献相消，局部场为零，两个符号各有概率 $1/2$。

</div>

<div data-mb-solution="solution-spin-heatbath-two-site-balance" data-mb-for="spin-heatbath-two-site-balance">

**练习 1.2 解答。** 给定邻居，重抽成同号的概率是 $(1+r)/2=3/4$，抽成异号的概率是 $1/4$。从 $++$ 出发，保留 $++$ 的概率为 $3/4$。单独翻转指定位置还要先选到该点，概率为 $(1/2)(1/4)=1/8$。一步最多改变一颗自旋，故按 $++,+-,-+,--$ 排列，整行是 $(3/4,1/8,1/8,0)$。从 $+-$ 到 $++$ 需要先选第二点再抽同号，所以概率为 $(1/2)(3/4)=3/8$。在平稳律中，$\pi(++)=3/8$，$\pi(+-)=1/8$。两方向的平稳概率流均为 $3/64$。

</div>

<div data-mb-solution="solution-spin-heatbath-weighted-site-spectrum" data-mb-for="spin-heatbath-weighted-site-spectrum">

**练习 1.3 解答。** 若选到点 $1$，其新符号的期望为 $r\sigma_2$。若选到点 $2$，第一点保持。同理可计算第二点，于是

$$
P\sigma_1=(1-w)\sigma_1+wr\sigma_2,\qquad
P\sigma_2=(1-w)r\sigma_1+w\sigma_2.
$$

在题设的二维不变空间中，这个算子的迹是 $1$，行列式是 $w(1-w)(1-r^2)$。两个特征值为

$$
\frac{1\pm\sqrt{1-4w(1-w)(1-r^2)}}{2}.
$$

因为 $r<1$，较大根随 $w(1-w)$ 增大而严格减小，且 $w(1-w)=1/4-(w-1/2)^2$ 唯一最大于 $w=1/2$。所以均匀选点唯一最小化较大的根。

</div>

<div data-mb-solution="solution-spin-heatbath-unupdated-site" data-mb-for="spin-heatbath-unupdated-site">

**练习 1.4 解答。** 取 $\pi(\,\cdot\mid\sigma_2=+1)$ 和 $\pi(\,\cdot\mid\sigma_2=-1)$。在每一个分布下，第二颗自旋固定，第一颗自旋的分布正好等于每次重抽采用的条件律，故各自平稳。两个分布的支集互不相交。命题 1.1 要求每个顶点都有正的扫描概率。这里第二点永远不能改变，链可约。

</div>

<div data-mb-solution="solution-spin-heatbath-deterministic-sweep" data-mb-for="spin-heatbath-deterministic-sweep">

**练习 1.5 解答。** 两次条件更新各自保持 $\pi$，所以 $\pi H_1H_2=(\pi H_1)H_2=\pi$。从 $++$ 到 $-+$，先要第一点重抽成异号，随后第二点也要抽成与第一点异号，概率是 $((1-r)/2)^2$。从 $-+$ 到 $++$ 则先后两次都抽成与当前邻点同号，概率是 $((1+r)/2)^2$。乘以起始状态的 Gibbs 概率后，前向与反向的概率流之比为

$$
\frac{(1+r)(1-r)^2}{(1-r)(1+r)^2}
=\frac{1-r}{1+r}<1.
$$

这对状态已违反详细平衡，故整轮核在给定参数下不可逆。

</div>

## 第二章　Swendsen–Wang 更新

<div data-mb-solution="solution-sw-kernel-two-point-reverse" data-mb-for="sw-kernel-two-point-reverse">

**练习 2.1 解答。** 在 $++$ 出发，开边时两种同号结果各有一半的条件概率，关边时四种各有 $1/4$。所以按 $++,+-,-+,--$ 排列，转移行为 $(5/12,1/12,1/12,5/12)$。从 $+-$ 出发必关边，转移到 $++$ 的概率为 $1/4$。因为 $r=p/(2-p)=1/2$，两个方向的概率流是 $(3/8)(1/12)$ 和 $(1/8)(1/4)$，均等于 $1/32$。

</div>

<div data-mb-solution="solution-sw-kernel-odd-functions" data-mb-for="sw-kernel-odd-functions">

**练习 2.2 解答。** 给定任一有正概率的边图，同时反转所有簇的符号保持重抽的条件分布。条件期望因此满足 $\mathbb E[f(\sigma)\mid\omega]=\mathbb E[f(-\sigma)\mid\omega]=-\mathbb E[f(\sigma)\mid\omega]$，必为零。再对抽出的边图取平均就得到 $P_{\rm SW}f=0$。例如 $f(\sigma)=\sigma_i$ 非零且为奇函数，所以 $\langle f,P_{\rm SW}f\rangle_\pi=0$。

</div>

<div data-mb-solution="solution-sw-kernel-zero-couplings" data-mb-for="sw-kernel-zero-couplings">

**练习 2.3 解答。** 此时每条边开边的概率都是零。每个点各成一簇，一次重新涂色便得到独立公平的自旋，任何配置的概率是 $2^{-n}$，等于此时的 $\pi$。若从全正出发做一次单点热浴，至多一个位置改变。$n\ge2$ 时全负配置在这一转移下概率为零，在均匀律下概率为 $2^{-n}>0$，故两个分布有别。

</div>

<div data-mb-solution="solution-sw-kernel-discordant-bond-counterexample" data-mb-for="sw-kernel-discordant-bond-counterexample">

**练习 2.4 解答。** 开边时重抽的乘积恒为一，关边时两个新符号独立公平，乘积期望为零。改法无论从哪一状态出发都给出新乘积期望 $p$。而目标乘积期望是 $r=p/(2-p)<p$，因为 $0<p<1$。所以即使初始配置服从 $\pi$，新乘积的期望也已经改变。

</div>

<div data-mb-solution="solution-sw-kernel-uniform-minorization" data-mb-for="sw-kernel-uniform-minorization">

**练习 2.5 解答。** 当 $\alpha<1$ 时，各项

$$
R(\sigma,\eta)=\frac{P_{\rm SW}(\sigma,\eta)-\alpha J(\sigma,\eta)}{1-\alpha}
$$

由下界非负，每行和为 $(1-\alpha)/(1-\alpha)=1$，故 $R$ 是 Markov 核。两初始分布经 $J$ 的输出相同，故输出差为 $(1-\alpha)(\xi-\zeta)R$。若 $d(\sigma)=\xi(\sigma)-\zeta(\sigma)$，则三角不等式及 $R$ 的行和给出

$$
\sum_\eta\left|\sum_\sigma d(\sigma)R(\sigma,\eta)\right|
\le\sum_\sigma |d(\sigma)|\sum_\eta R(\sigma,\eta)
=\sum_\sigma|d(\sigma)|.
$$

除以二再乘 $1-\alpha$ 即得结论。若 $\alpha=1$，定理下界给出 $P_{\rm SW}(\sigma,\eta)\ge J(\sigma,\eta)$，两边行和相同迫使逐项相等。一步后的两分布距离为零。

</div>

## 第三章　簇估计与时间平均

<div data-mb-solution="solution-spin-variance-cluster-magnetization-square" data-mb-for="spin-variance-cluster-magnetization-square">

**练习 3.1 解答。** 令簇 $C$ 的共同符号为 $\varepsilon_C$。给定边图，$M=n^{-1}\sum_C |C|\varepsilon_C$，各 $\varepsilon_C$ 独立、均值零、平方为一。展开平方，交叉项的条件期望都为零，得到

$$
\mathbb E[M^2\mid\omega]=\frac{\sum_C |C|^2}{n^2}.
$$

大小为 $2,1,1$ 时是 $(4+1+1)/16=3/8$。全关时有 $n$ 个单点簇，得到 $1/n$。只有一簇时得到 $1$。

</div>

<div data-mb-solution="solution-spin-variance-two-records" data-mb-for="spin-variance-two-records">

**练习 3.2 解答。** 取 $N=2$，式 (3.1) 化为 $(\Gamma_0+\Gamma_1)/2$。热浴链的 $g$ 有零滞后方差 $3/4$，特征值为零，结果是 $3/8$。簇更新链的 $g$ 方差也为 $3/4$，但 $\Gamma_1=(1/3)(3/4)=1/4$，结果是 $1/2$。边图的 $B-r$ 方差为 $1/4$、特征值为 $1/3$，故 $\Gamma_1=1/12$，结果为 $(1/4+1/12)/2=1/6$。

</div>

<div data-mb-solution="solution-spin-variance-antisymmetric-mode" data-mb-for="spin-variance-antisymmetric-mode">

**练习 3.3 解答。** 在 $\pi$ 下 $a$ 的均值为零，且平方为异号指示量，所以方差为 $(1-r)/2=1/4$。热浴的特征值为 $(1-r)/2=1/4$，故命题 3.2 给出 $(1/4)(5/4)/(3/4)=5/12$。簇更新的特征值为零，极限就是边际方差 $1/4$。

</div>

<div data-mb-solution="solution-spin-variance-two-heatbath-steps" data-mb-for="spin-variance-two-heatbath-steps">

**练习 3.4 解答。** 每两步记录一次的热浴链具有核 $P_{\rm H}^2$，仍平稳，观测量的特征值变为原来的平方。对 $m$，新特征值为 $9/16$，极限方差系数为 $(3/4)(25/16)/(7/16)=75/28$，大于簇更新的 $3/4$。对 $g$，热浴的特征值在平方后仍为零，极限 $3/4$ 小于簇更新的 $3/2$。改用这样的记录间隔，比较结果仍随观测量而变。

</div>

<div data-mb-solution="solution-spin-variance-eigenmode-conditional" data-mb-for="spin-variance-eigenmode-conditional">

**练习 3.5 解答。** 由 $QT=TP_{\rm SW}$，有 $QTf=T(\theta f)=\theta Tf$。用伴随关系得

$$
\|Tf\|_\nu^2=\langle f,T^*Tf\rangle_\pi
=\langle f,P_{\rm SW}f\rangle_\pi=\theta\|f\|_\pi^2.
$$

两观测量都已中心化。定理 3.1 给出 $\Gamma_k^\omega=\Gamma_{k+1}^\sigma=\theta\,\Gamma_k^\sigma$，故在每个 $N$ 下，边图时间平均的方差都是对应自旋时间平均的 $\theta$ 倍。若 $\theta=0$，则 $Tf$ 在 $\nu$ 的支集上恒为零，边图时间平均的方差也恒为零。

</div>
