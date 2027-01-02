# 第一百四十一章　互异正整数分拆的条件高度过程与路径紧性

第139–140章建立了精确整数约束下线性统计及高度波动的有限维中心极限定理。本章通过未观测连续整数块的局部概率上界控制条件期望，并证明高度插值过程的紧区间模量估计和半轴尾部估计，从而获得路径空间中的紧性。

## 141.1 整数约束与中心化离散高度

沿用第140章的内部鞍点参数：整数 $n\to\infty,k$，$k/\sqrt n$ 留在第136章的内部紧区间，选 $b$、$t=\sqrt{C(b)/n}$ 使 $L(b)/t=k$、$C(b)/t^2=n$。假设 $b\to b_0$，并保持其在固定紧区间。独立 Bernoulli 变量 $\xi_j$ 成功率为 $p_b(tj)=(1+e^{tj-b})^{-1}$，记 $q_b=p_b(1-p_b)$。条件事件 $E_t=\{K=k,X=n\}$（$K=\sum_j\xi_j,X=\sum_j j\xi_j$）赋予固定大小和部件数的互异部件分拆均匀分布。第135–136章给

$$
\mathbb P(E_t)\ge c_0 t^2
$$

对所有充分小 $t$ 成立，因为归一化偏差趋于零、参数处于紧集且二维高斯密度严格正。

定义中心化尾高度

$$
W_t(x)=\sqrt t\sum_{tj>x}(\xi_j-p_b(tj)),\qquad x\ge0 .
$$

令 $\widetilde W_t$ 为该函数在节点 $jt$（$j\ge0$）之间的连续分段线性插值。每次跳跃的绝对值至多 $\sqrt t$，故两者在一致范数中相差至多 $\sqrt t$。由于随机成功点有限（第135章），确定性 Bernoulli 均值尾指数衰减，故 $\widetilde W_t$ 连续、趋于零且绝对可积。我们研究其在条件概率 $\mathbb P(\cdot\mid E_t)$ 下的路径律。若直接取 $t^{-2}$ 倍无条件矩作为条件矩上界，所得估计可能发散；下面建立与小概率尺度匹配的条件估计。

## 141.2 未观测连续整数块的局部概率上界

设 $J_t=\{j_0+1,\ldots,j_0+\ell\}$，其中块长 $\ell=\lfloor1/t\rfloor$，$j_0$ 为非负整数且 $tj_0$ 在某固定有界区间。该整数块内的 Bernoulli 方差 $q_b(tj)$ 有统一正下界。记块和 $K_J=\sum_{j\in J_t}\xi_j,X_J=\sum_{j\in J_t}j\xi_j$。其原整数频率特征函数模至多

$$
\exp\left[-c\sum_{i=1}^{\ell}
\sin^2((\theta+(j_0+i)\varphi)/2)\right].
$$

令 $\theta'=\theta+j_0\varphi$ 模 $2\pi$。对于每个固定 $\varphi$，这是圆周上的保测度平移，所以对 $\theta$ 的基本域积分不变。由第134–135章对连续前 $\ell$ 个整数的三角和界，取 $\theta'$ 在基本域中的代表元，低频积分由

$$
\int_{-\pi}^{\pi}\int_{|\varphi|\le1/\ell}
e^{-c'(\ell(\theta')^2+\ell^3\varphi^2)}
\,d\varphi\,d\theta'
\le C\ell^{-2}
$$

控制；高频域由 $C e^{-c'\ell}$ 控制。整数二维 Fourier 反演于是给

$$
\sup_{a,d\in\mathbb Z}\mathbb P(K_J=a,X_J=d)\le C\ell^{-2}\le C_J t^2 .
$$

这里 $C_J$ 可以依赖块在温度坐标中的位置上界，不依赖 $t$ 或目标整数。如果在该块之外再加入几乎必然为有限整数向量的独立余和，这个局部概率的统一上界仍不变，因为总和分布是块分布与独立余和的卷积，卷积分布的最大格点概率不超过该块分布的最大格点概率。

设要观察的索引集为 $I_t$，其补集包含上述完整的未观测整数块。对任意关于 $(\xi_j)_{j\in I_t}$ 可测的非负随机变量 $F$，条件于观测变量时，原约束事件要求补集的两个和等于某一给定整数对。由于补集变量与观测变量独立，且其和具有上述统一格点概率上界，

$$
\mathbb E[F1_{E_t}]\le C_J t^2\mathbb E F .
$$

除以原约束概率下界，得到

$$
\boxed{\mathbb E[F\mid E_t]\le C'_J\mathbb E F.}
$$

因此，对只依赖所观测索引的非负统计，条件期望至多是无条件期望的固定常数倍。该式并不意味着全体 Bernoulli 变量的条件分布与无条件分布之间有固定密度界；其适用条件是未观测变量中含有上述足够长的整数块。

![紧区间增量与尾部过程的两种未观测块](assets/figures/ch141-unobserved-block-schematics.svg)

图141.1　取 t=1/8、R=5/2，此时块长 L=8。紧区间增量只需观测 j≤21，可保留连续整数41–48；尾部过程只需观测 j>20，可保留1–8。两行分别为不同观察集合，保留块均独立于观察变量。

## 141.3 紧区间上的四阶增量矩与紧性

固定 $R>0$。$\widetilde W_t(x)-\widetilde W_t(y)$ 对 $0\le x<y\le R$ 只依赖于温度坐标 $tj\le R+t$ 的变量。可以在其补集中选取一个长度 $\lfloor1/t\rfloor$ 的连续整数块，起点温度坐标在 $[R+2,R+3]$（充分小的 $t>0$ 网格必有此类整数起点），因此第2节给出条件矩估计，常数可以依赖 $R$。

在原概率测度下，令 $Y_j=\sqrt t(\xi_j-p_b(tj))$。若 $x<y$，线性插值增量 $\widetilde W_t(y)-\widetilde W_t(x)$ 等于 $-\sum_j a_jY_j$，其中 $0\le a_j\le1$ 表示区间 $[x,y]$ 与各长度为 $t$ 的网格单元的重叠长度比例，$\sum_j a_j=(y-x)/t$。各 $Y_j$ 相互独立且均值为零，且 $\mathbb E Y_j^2\le t$、$\mathbb E Y_j^4\le t^2$；故展开四阶矩（只有下标全部相同及两两相同的项有贡献），得

$$
\mathbb E|\widetilde W_t(y)-\widetilde W_t(x)|^4
\le t^2\sum_j a_j^4+3(t\sum_j a_j^2)^2.
$$

设 $\ell_0=y-x$。第二项不超过 $3\ell_0^2$，因为 $a_j^2\le a_j$。若 $\ell_0\ge t$，第一项 $\le t\ell_0\le\ell_0^2$；若 $\ell_0<t$，则 $\sum_j a_j^4\le(\sum_j a_j)^4$，第一项 $\le\ell_0^4/t^2\le\ell_0^2$。结合第2节，

$$
\boxed{\mathbb E[|\widetilde W_t(y)-\widetilde W_t(x)|^4\mid E_t]\le C_R|y-x|^2.}
$$

起点值 $\widetilde W_t(0)=\sqrt t(k-\mathbb E K)=O(\sqrt t)$ 为确定量（条件事件下），故紧。以下由四阶矩估计导出路径的连续模控制：在 $[0,R]$ 的二进网格上，网格第 $m$ 层有 $2^m$ 个相邻增量，每个间隔 $R2^{-m}$。固定 $a>0$，取 $0<\theta<1/4$，Markov 不等式和并集上界使该层存在增量绝对值大于 $a 2^{-m\theta}$ 的条件概率至多 $C_R a^{-4}2^{-m(1-4\theta)}$。从某层 $m_0$ 开始对所有更细层求和，可任意变小。若所有层 $m\ge m_0$ 的超界事件均未发生，任意实点由逐层二进网格逼近，增量的几何级数和控制距离不超过 $R2^{-m_0}$ 的两点之间模量，量级为 $O(a2^{-m_0\theta})$。同一估计对更细的任意起始层成立，且固定第 $m_0$ 层的相邻增量和起点值控制全区间上界。由此得到插值路径在紧区间上的概率等度连续性与一致有界性。结合起点值的紧性及 Arzelà–Ascoli 定理，即 $\widetilde W_t$ 的条件路径律在每个 $C([0,R])$ 中紧。

## 141.4 半轴尾部的最大值及积分估计

紧区间紧性不能保证半轴上一致收敛的过程极限，必须控制半轴尾部。固定 $R\ge2$，令 $m_R=\lfloor R/t\rfloor$，对于 $x\ge R$ 的插值尾过程，只依赖 $j>m_R$ 的变量。可在补集中直接保留前 $\lfloor1/t\rfloor$ 个整数，故第2节的条件支配常数对所有 $R\ge2$ 一致。

无条件下 $\sum_{j>m_R}\mathbb E Y_j^2=t\sum_{j>m_R}q_b(tj)\le C e^{-R}$。令正向尾部部分和 $S_m=\sum_{m_R<j\le m}Y_j$，它构成 $L^2$ 有界鞅，收敛到 $S_\infty$。Doob $L^2$ 最大不等式（或先对有限尾段取极限）给 $\mathbb E\sup_{m\ge m_R}|S_m|^2\le4\sum_{j>m_R}\mathbb E Y_j^2$。节点尾统计为 $S_\infty-S_m$，线性插值的模不超过相邻节点绝对值的最大值。因此

$$
\mathbb E\sup_{x\ge R}|\widetilde W_t(x)|^2\le
2\mathbb E|S_\infty|^2+2\mathbb E\sup_m|S_m|^2
\le C e^{-R}.
$$

由统一条件支配，这也给 $\mathbb E[\sup_{x\ge R}|\widetilde W_t(x)|^2\mid E_t]\le C' e^{-R}$。此外对每个 $x\ge2$，同一论证取 $R=x$ 得该点的条件二阶矩 $\le C'e^{-x}$。由 Cauchy–Schwarz 及 Tonelli，

$$
\boxed{\mathbb E\left[\int_R^\infty|\widetilde W_t(x)|dx\mid E_t\right]
\le C'' e^{-R/2}.}
$$

所以在任意固定误差阈值下，随 $R\to\infty$，尾部上确界及绝对积分超过该阈值的条件概率均一致趋于零。这些界不依赖尾部起点，关键是未观察的前部整数块始终存在，并提供统一局部概率上界。

## 141.5 连续中心误差与路径空间中的紧性

第140章讨论的高度波动为 $Z_t(x)=[H_t(x)-H_b(x)]/\sqrt t$。与 $W_t(x)$ 的差为确定性中心误差。由于 $p_b$ 单调，对 $m=\lfloor x/t\rfloor$ 的上下网格积分夹逼，误差可进一步估计为

$$
|Z_t(x)-W_t(x)|
=t^{-1/2}|t\sum_{j>m}p_b(tj)-H_b(x)|
\le\sqrt t\,p_b(mt)\le C\sqrt t\,e^{-x}.
$$

所以它们在一致范数及绝对积分范数中差均为 $O(\sqrt t)$。在节点上插值这个误差仍满足同型指数尾界。原 $W_t$ 与插值的绝对积分差还满足

$$
\int_0^\infty|W_t(x)-\widetilde W_t(x)|dx
\le t^{3/2}\sum_j|\xi_j-p_b(tj)|
\le t^{3/2}(k+\mathbb E K)=O(\sqrt t)
$$

在条件事件下，因为 $t k,t\mathbb E K$ 有界。因此 $\widetilde Z_t$（节点 $Z_t$ 的分段线性插值）与原高度波动 $Z_t$ 的一致误差和绝对积分误差都趋零；并且与 $\widetilde W_t$ 之差趋零。

记 $\mathcal X=C_0([0,\infty))\cap L^1([0,\infty))$，以 $\|g\|_\mathcal X=\sup|g|+\int_0^\infty|g|$ 为范数。它是可分 Banach 空间：嵌入到 $C_0\oplus L^1$ 的对角像闭（一致范数的极限在每个有限区间同时为局部 $L^1$ 极限，与全局 $L^1$ 极限几乎处处相等），两个母空间都可分。第3–4节联合说明条件律 $\widetilde W_t$ 在该空间紧。具体地，给定任意容许的正概率误差，逐个整数紧区间选取紧集限制，各概率误差可按几何级数分配；再选趋无穷的尾截断 $R_j$，要求两个尾范数都小于趋零的阈值，利用两条 Markov 尾界也可控制总的概率误差。由有限区间紧性和统一尾控制，对满足全部条件的任一序列可作对角一致收敛抽取；尾部保证它在全空间一致和 $L^1$ 也为 Cauchy，因此该条件集有相对紧闭包。由此证明 $\mathcal X$ 中的概率紧性，而不只是有界区间上的紧性。因为插值过程之间的范数差确定地趋于零，沿任意 $t\downarrow0$ 的序列，$\widetilde Z_t$ 的条件律同样紧。下一章将使用其有限维极限来确定唯一连续高斯路径律。

## 141.6 习题

<div data-mb-exercise="ch141-ex01">

证明连续保留整数块的局部最大点概率 $O(t^2)$；说明为什么块起始下标只平移整数逆变换中的圆周变量。

</div>

<div data-mb-exercise="ch141-ex02">

由块局部概率估计和原条件事件下界证明任意保留好块的观察统计的非负条件期望支配。

</div>

<div data-mb-exercise="ch141-ex03">

证明分段线性高度增量的条件四阶矩界，并用二进网格推导紧区间路径紧性。

</div>

<div data-mb-exercise="ch141-ex04">

利用尾和鞅最大不等式及统一条件支配证明远端一致控制、积分尾控制，解释其常数为何可以对 $R$ 一致。

</div>

<div data-mb-exercise="ch141-ex05">

验证离散中心与连续中心误差的指数尾改进、线性插值的积分误差，并证明 $\mathcal X$ 中的条件路径紧性。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十一章)
