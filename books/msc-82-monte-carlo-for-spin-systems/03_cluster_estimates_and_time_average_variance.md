# 第三章　从簇估计到平稳时间平均

在两点图上，同一份 Swendsen–Wang 记录里既有自旋乘积，也有边的开关。看到边开，就知道随后抽到的两颗自旋同号。当边关时，两个独立的符号使乘积平均为零。于是可以用开边指示量来估计自旋乘积的平均。单条记录的方差容易比较，可是沿着一条 Markov 链保存的记录彼此相关。下面先求出边图的转移，再用它把每个滞后的协方差与自旋链直接对上。最后将两种更新放到同一张图上，逐个比较所估计的量。

## 3.1　交替抽样里的两条边际链

沿用第二章的联合律 $\mu$、自旋边际 $\pi$ 和边图边际 $\nu$。边图空间只包含 $\nu(\omega)>0$ 的配置。对实函数 $f$（自旋变量）及 $b$（边图变量），定义

$$
(Tf)(\omega)=\sum_\sigma\mu(\sigma\mid\omega)f(\sigma),
\qquad
(T^*b)(\sigma)=\sum_\omega\mu(\omega\mid\sigma)b(\omega).
$$

这里 $T$ 从自旋函数空间映到边图函数空间。两边的内积分别按 $\pi$ 和 $\nu$ 加权。将两边各自的条件概率与相应边际乘起来，都得到同一个有限和

$$
\langle Tf,b\rangle_\nu
=\sum_{\sigma,\omega}\mu(\sigma,\omega)f(\sigma)b(\omega)
=\langle f,T^*b\rangle_\pi,
$$

这证明了记号 $T^*$ 所表示的伴随关系。由加权均方控制均值的平方，

$$
\|Tf\|_\nu^2\le\|f\|_\pi^2,\qquad
\|T^*b\|_\pi^2\le\|b\|_\nu^2.
$$

当 $\sigma_0\sim\pi$ 时，先由 $\sigma_j$ 抽出 $\omega_j$，再由 $\omega_j$ 抽出 $\sigma_{j+1}$。每一对 $(\sigma_j,\omega_j)$ 都服从 $\mu$。自旋链的转移算子是 $P_{\rm SW}=T^*T$。从 $\omega_j$ 到 $\omega_{j+1}$ 也经过两个条件抽样，因此边图序列自身是一条以 $\nu$ 为平稳律的链。其转移为

$$
Q(\omega,\omega')=\sum_\sigma\mu(\sigma\mid\omega)\mu(\omega'\mid\sigma),
\qquad Q=TT^*.
$$

例如，只有一条边时，从开边出发，下一次开边的概率为 $p$。从关边出发，重抽的自旋同号的概率是 $1/2$，下一次开边的概率为 $p/2$。如果直接对随机簇边际做单边热浴，同一条边每次都按开边概率 $r=p/(2-p)$ 抽取。两种边图转移都保持这个边际，但前者保留当前开关对下一步的影响。

## 3.2　相关函数的簇估计

对不同顶点 $u,v$，取 $f(\sigma)=\sigma_u\sigma_v$。给定边图，同簇时乘积为 $1$，异簇时两个独立的公平符号使乘积的期望为 $0$。所以

$$
Tf(\omega)=\mathbf 1_{\{u\leftrightarrow v\text{ 于 }\omega\}}.
$$

设 $q=\Pr_\nu(u\leftrightarrow v)$，则两个观测量都以 $q$ 为均值。自旋乘积的平方恒为 $1$，而指示量的平方等于自身，因而

$$
\operatorname{Var}_\pi f=1-q^2,\qquad
\operatorname{Var}_\nu Tf=q(1-q).
$$

差值为 $1-q$，即给定边图后自旋乘积的条件方差的均值。要比较平稳时间平均，还需要对每一对记录之间的相关性做同样的核对。

## 3.3　协方差前移一格，得到有限样本比较

对平稳有限状态 Markov 链 $(X_j)$，记其边际为 $\rho$、转移为 $P$。若 $\mathbb E_\rho h=0$，把第 $k$ 个滞后的协方差记作

$$
\Gamma_k=\mathbb E[h(X_0)h(X_k)]=\langle h,P^k h\rangle_\rho.
$$

令 $\bar h_N=N^{-1}\sum_{j=0}^{N-1}h(X_j)$。展开平方后，对角线上有 $N$ 项，正滞后 $k$ 的无序指标对有 $N-k$ 个，故

$$
\operatorname{Var}(\bar h_N)
=\frac{1}{N^2}\left(N\Gamma_0+
  2\sum_{k=1}^{N-1}(N-k)\Gamma_k\right).
\tag{3.1}
$$

**定理 3.1（匹配的边图估计与自旋估计）** 在上述平稳交替抽样中，令 $f$ 是 $\pi$ 均值为零的自旋函数。记自旋链估计 $f$ 的滞后协方差为 $\Gamma_k^\sigma$，边图链估计 $Tf$ 的相应协方差为 $\Gamma_k^\omega$。那么

$$
\Gamma_k^\omega=\Gamma_{k+1}^\sigma\le \Gamma_k^\sigma
\qquad(k\ge0).
$$

因此在任何记录数 $N\ge1$ 下，$Tf$ 的平稳边图时间平均方差至多等于 $f$ 的平稳自旋时间平均方差。

**证明。** $\mathbb E_\nu Tf=\mathbb E_\pi f=0$。写 $P=P_{\rm SW}$，结合 $QT=TP$ 和伴随关系可得

$$
\langle Tf,Q^k Tf\rangle_\nu
=\langle Tf,TP^k f\rangle_\nu
=\langle f,P^{k+1}f\rangle_\pi.
$$

要比较相邻滞后，令 $v=P^j f$。算子 $P=T^*T$ 自伴，所以

$$
\Gamma_{2j}^\sigma=\|v\|_\pi^2,\qquad
\Gamma_{2j+1}^\sigma=\|Tv\|_\nu^2,\qquad
\Gamma_{2j+2}^\sigma=\|T^*Tv\|_\pi^2.
$$

第一个不等式来自 $T$ 的范数收缩，第二个来自 $T^*$ 的范数收缩。由式 (3.1) 的各项系数非负，得到时间平均的比较。∎

## 3.4　同一张图上的两种排序

**命题 3.2（单个谱分量的时间平均方差）** 在式 (3.1) 的平稳情形，若 $Ph=\theta h$ 且 $0\le\theta<1$，则

$$
\lim_{N\to\infty}N\operatorname{Var}(\bar h_N)
=\operatorname{Var}_\rho(h)\frac{1+\theta}{1-\theta}.
$$

**证明。** 此时 $\Gamma_k=\theta^k\operatorname{Var}_\rho(h)$。式 (3.1) 乘以 $N$，括号中的系数成为 $1+2\sum_{k=1}^{N-1}(1-k/N)\theta^k$。对固定的前若干项取极限，后面的项被与 $N$ 无关的几何级数尾和控制。于是极限是 $1+2\theta/(1-\theta)=(1+\theta)/(1-\theta)$。∎

**例 3.3（两点图的方差比较）** 仍取 $K=\tfrac12\log3$，即 $r=1/2$、$p=2/3$。平均自旋 $m=(\sigma_1+\sigma_2)/2$ 的均值为零，平方在同号时为 $1$、异号时为 $0$，故方差为 $(1+r)/2=3/4$。中心化的自旋乘积 $g=\sigma_1\sigma_2-r$ 的方差为 $1-r^2=3/4$。用前两章的精确特征值，代入命题 3.2。

| 自旋观测量 | 热浴特征值 | 热浴的极限 $N\operatorname{Var}(\bar h_N)$ | 簇更新特征值 | 簇更新的极限 $N\operatorname{Var}(\bar h_N)$ |
| --- | ---: | ---: | ---: | ---: |
| $m$ | $3/4$ | $21/4$ | $0$ | $3/4$ |
| $g$ | $0$ | $3/4$ | $1/3$ | $3/2$ |

因此采用相同记录数的平稳比较时，簇更新对 $m$ 占优，单点热浴对 $g$ 占优。这给出了一个观测量无关排序的反例。若把簇更新的 $g$ 换成 $Tg=B-r$，其中 $B$ 为开边指示量，则边图链中的特征值仍为 $1/3$，而边际方差为 $r(1-r)=1/4$。此时极限是 $1/2$。表里一个热浴步重抽一颗自旋，一个簇更新步完成两次条件抽样。这些数值衡量每条记录的统计波动，运行成本需要单独计量。

## 习题

<div data-mb-exercise="spin-variance-cluster-magnetization-square">

**练习 3.1** 对有 $n$ 个顶点的图，令 $M=n^{-1}\sum_i\sigma_i$。求给定边图后 $M^2$ 的条件期望。图中簇的大小分别为 $2,1,1$、所有边都关、或者所有顶点都在同一簇中时，各得到什么值？

</div>

<div data-mb-exercise="spin-variance-two-records">

**练习 3.2** 在例 3.3 中只保留连续两条记录。分别求单点热浴用 $g$、簇更新用 $g$、边图时间平均用 $B-r$ 的方差。

</div>

<div data-mb-exercise="spin-variance-antisymmetric-mode">

**练习 3.3** 仍用例 3.3 的参数，改取 $a=(\sigma_1-\sigma_2)/2$。先求其平稳方差，再求单点热浴和簇更新各自的极限 $N\operatorname{Var}(\bar a_N)$。

</div>

<div data-mb-exercise="spin-variance-two-heatbath-steps">

**练习 3.4** 在例 3.3 中，给单点热浴改用每两次更新记录一次的规则，簇更新仍每步记录一次。分别对 $m,g$ 比较两条链的极限 $N\operatorname{Var}(\bar h_N)$。

</div>

<div data-mb-exercise="spin-variance-eigenmode-conditional">

**练习 3.5** 若中心化自旋函数 $f$ 满足 $P_{\rm SW}f=\theta f$，证明 $QTf=\theta Tf$ 及 $\|Tf\|_\nu^2=\theta\|f\|_\pi^2$。求平稳边图时间平均 $Tf$ 与平稳自旋时间平均 $f$ 的方差关系，包括 $\theta=0$ 的情况。

</div>
