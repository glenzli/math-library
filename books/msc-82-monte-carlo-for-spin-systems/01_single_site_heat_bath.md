# 第一章　只重抽一颗自旋，怎样保留 Gibbs 分布

两颗自旋之间有一条铁磁边。如果右边的自旋为正，重抽左边时应当更常得到正号。等右边轮到更新时，它又要读取左边新得到的值。每次抽样只改一个位置，剩下的配置原样保留。对这条更新链求谱，可以看到总磁化、两点差及两自旋的对齐程度分别以怎样的方式保留上一轮的信息。

## 1.1　由局部场定义一次更新

设 $G=(V,E)$ 是有限无向简单图，$V$ 非空，边 $e$ 的无量纲耦合参数为 $0\le K_e<\infty$。自旋配置空间为 $\mathcal S=\{-1,1\}^V$，记一个配置为 $\sigma=(\sigma_i)_{i\in V}$。在无外场的模型中，目标 Gibbs 律为

$$
\pi(\sigma)=\frac{1}{Z}\exp\left(\sum_{\{i,j\}\in E}K_{\{i,j\}}\sigma_i\sigma_j\right),\qquad
Z=\sum_{\eta\in\mathcal S}\exp\left(\sum_{\{i,j\}\in E}K_{\{i,j\}}\eta_i\eta_j\right).
$$

有限且非空的配置空间保证 $0<Z<\infty$，并且每个配置都有正概率。记 $\sigma_{-i}$ 为除 $i$ 外的配置。它在顶点 $i$ 产生的局部场是 $h_i(\sigma_{-i})=\sum_{j:\{i,j\}\in E}K_{\{i,j\}}\sigma_j$，孤立顶点的和为零。固定 $\sigma_{-i}$ 后，所有不含 $\sigma_i$ 的权重因子都可约去，所以

$$
\pi(\sigma_i=s\mid \sigma_{-i})=\frac{e^{s h_i(\sigma_{-i})}}{2\cosh h_i(\sigma_{-i})},
\qquad s\in\{-1,1\}.
$$

**单点热浴**在选定顶点 $i$ 后，按这个条件分布重抽 $\sigma_i$，得到核 $H_i$。设每步以给定概率 $w_i>0$ 选择顶点，$\sum_iw_i=1$，选择与当前配置独立。随机选点的热浴核为 $P_{\rm H}=\sum_i w_i H_i$。对函数 $f:\mathcal S\to\mathbb R$，记 $(P_{\rm H}f)(\sigma)=\sum_\eta P_{\rm H}(\sigma,\eta)f(\eta)$，即从当前配置出发的一步观测期望。

## 1.2　检查这条转移链的目标分布

**命题 1.1（热浴核保持目标分布）** 上述 $H_i$ 关于 $\pi$ 可逆。随机选点的 $P_{\rm H}$ 也关于 $\pi$ 可逆，且不可约、非周期，其唯一平稳分布为 $\pi$。

**证明。** 若 $\sigma_{-i}\ne\eta_{-i}$，$H_i(\sigma,\eta)$ 和 $H_i(\eta,\sigma)$ 都为零。若二者共享非更新部分 $\xi$，则

$$
\pi(\sigma)H_i(\sigma,\eta)
=\pi(\sigma_{-i}=\xi)\,\pi(\sigma_i\mid\xi)\,\pi(\eta_i\mid\xi).
$$

右端在交换两个配置时保持不变，即详细平衡关系。加权求和给出 $P_{\rm H}$ 的详细平衡。对起点 $\sigma$ 求和便得 $\sum_\sigma\pi(\sigma)P_{\rm H}(\sigma,\eta)=\pi(\eta)$，所以 $\pi$ 平稳。

任意两个配置之间可以按顺序把不同的各个顶点抽成目标自旋。每个所需顶点被选到且取到指定自旋的概率为正，故路径转移概率为正，链不可约。每次重抽原值也有正概率，故每个点均可一步回到自身，链非周期。

若 $\nu$ 是另一个平稳分布，令 $f=\nu/\pi$。详细平衡和 $\nu$ 的平稳性给 $P_{\rm H}f=f$。在 $f$ 取最大值的配置，$P_{\rm H}f$ 是一步可达状态的加权平均，故所有一步可达的配置也必须取这一最大值。由不可约性推到全体配置，$f$ 为常数。两分布都归一为一，所以 $f=1$。

## 1.3　一条边已经能分辨三种变化

限于两个顶点和一条强度为 $K$ 的边，记 $r=\tanh K$，因此 $0\le r<1$。对齐的两个配置各有概率 $(1+r)/4$，反向的两个配置各有概率 $(1-r)/4$，于是 $\mathbb E_\pi(\sigma_1\sigma_2)=r$。局部条件均值为 $\mathbb E(\sigma_1\mid\sigma_2)=r\sigma_2$，交换顶点得到另一式。

**定理 1.2（均匀选点热浴的两点谱）** 对这张两点图，若 $w_1=w_2=1/2$，则常数函数、平均自旋 $m=(\sigma_1+\sigma_2)/2$、自旋差 $a=(\sigma_1-\sigma_2)/2$ 和中心化乘积 $g=\sigma_1\sigma_2-r$ 构成一组特征函数基，特征值依次是

$$
1,\qquad \frac{1+r}{2},\qquad \frac{1-r}{2},\qquad 0.
$$

**证明。** 若更新左点，左自旋的一步平均为 $r\sigma_2$，否则左自旋保留。由此得到 $P_{\rm H}\sigma_1=(\sigma_1+r\sigma_2)/2$，交换两个顶点得到 $P_{\rm H}\sigma_2=(r\sigma_1+\sigma_2)/2$。相加与相减给出 $m$ 和 $a$ 的特征值。无论更新哪一颗，乘积的一步平均值都是 $r$，故 $P_{\rm H}g=0$。常数由 Markov 核保持。这四个函数互相线性独立，因为 $1,\sigma_1,\sigma_2,\sigma_1\sigma_2$ 在四个配置的取值列两两正交于均匀求和内积，而本文的四个函数由它们可逆线性组合得到。

取 $K=\frac12\ln 3$，即 $r=1/2$，则 $m$ 的特征值为 $3/4$，$a$ 的为 $1/4$，$g$ 的为零。这里的特征值描述的是沿时间更新的转移核。若把两颗自旋都按旧配置的条件律同时、独立地重抽，新乘积的条件均值变成 $r^2\sigma_1\sigma_2$。初态服从 $\pi$ 时，新乘积的均值因此是 $r^3$。当 $0<r<1$，这不同于目标均值 $r$，构成同步独立重抽不能保持 $\pi$ 的反例。第二章将用辅助边图构造另一种可以同时改变许多自旋的更新。

## 习题

<div data-mb-exercise="spin-heatbath-local-field">

**练习 1.1** 三个顶点组成路径，两边强度均为 $K=\frac12\ln 3$。更新中点时，分别在两端都为正和两端符号相反的情形求中点抽到正号的概率。

</div>

<div data-mb-exercise="spin-heatbath-two-site-balance">

**练习 1.2** 在 $r=1/2$ 的两点图上均匀选点热浴。求从 $++$ 出发的整行转移概率，并和从 $+-$ 到 $++$ 的反向概率核对这对状态的详细平衡。

</div>

<div data-mb-exercise="spin-heatbath-weighted-site-spectrum">

**练习 1.3** 在两点图上以 $w$ 的概率更新第一个点、以 $1-w$ 的概率更新第二个点，其中 $0<w<1$。求 $\operatorname{span}\{\sigma_1,\sigma_2\}$ 上的两个特征值，并判断怎样选择 $w$ 使其中较大的特征值最小。

</div>

<div data-mb-exercise="spin-heatbath-unupdated-site">

**练习 1.4** 在两点图上总是只更新第一个顶点。给出两个不同的平稳分布，并指出命题 1.1 中失效的条件。

</div>

<div data-mb-exercise="spin-heatbath-deterministic-sweep">

**练习 1.5** 在两点图上，每个整轮固定先更新第一点，再更新第二点。验证同一个 $\pi$ 在整轮更新下仍平稳。对 $0<r<1$，用 $++$ 和 $-+$ 两个状态检验该整轮核是否可逆。

</div>
