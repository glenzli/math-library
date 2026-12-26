# 第四十一章　把每列拉到同样长，谱会变多少

样本协方差同时记录长度和夹角，样本相关矩阵则只保留夹角。标准化前后，每个对角元的变化可以很小，但这不等于整张矩阵已经接近单位阵。下面先给出逐个特征值的确定性比较，再用高斯列长度与球面网分别处理对角扰动和整体谱。两种估计所需的维数条件不同，正好解释了单对相关与全体方向何时给出不同答案。

## 41.1　不必让对角矩阵与协方差交换

令 $G$ 为任意实 $m\times p$ 矩阵，列非零。设
$$
S=G^\mathsf TG/m,\qquad D=\operatorname{diag}(S_{11},\ldots,S_{pp}),
\qquad R=D^{-1/2}SD^{-1/2}.
$$
于是 $R$ 是归一化后各列的 Gram 矩阵。以 $\|A\|$ 表示欧氏算子范数，令 $\delta=\|D-I_p\|=\max_j|D_{jj}-1|$。对对称 $p\times p$ 矩阵，特征值按从大到小排列并计重数。

**命题 41.1（逐特征值比较）。** 若 $\delta<1$，则对每个 $1\le i\le p$，
$$
\frac{\lambda_i(S)}{1+\delta}
\le\lambda_i(R)\le
\frac{\lambda_i(S)}{1-\delta},
\qquad
|\lambda_i(R)-\lambda_i(S)|\le
\frac{\delta}{1-\delta}\lambda_i(S).
\tag{41.1}
$$
无论 $\delta$ 是否小于一，$R,S$ 的秩相同。

**证明。** 令 $A=D^{-1/2}S^{1/2}$。$R=AA^\mathsf T$ 和 $A^\mathsf TA=S^{1/2}D^{-1}S^{1/2}$ 均是同阶方阵，具有相同的奇异值平方作为特征值（包括零）。$D$ 的对角条目在 $[1-\delta,1+\delta]$ 内，所以对任意 $x$，$x^\mathsf T A^\mathsf T A x$ 在 $x^\mathsf T Sx/(1+\delta)$ 与 $x^\mathsf T Sx/(1-\delta)$ 之间。Courant–Fischer 极小极大原理逐个给出第一组不等式。减去 $\lambda_i(S)\ge0$ 即得第二组；由于 $D^{-1/2}$ 始终可逆，秩结论直接从合同变换得到。证毕。

不能直接把两侧正对角因子穿过 $S$；上面的乘积换序保留了特征值，才使二次型比较可以应用。

## 41.2　高斯列长度与一张有限球面网

以下令 $G$ 的条目相互独立，均为标准实高斯。若 $Z$ 是 $m$ 个独立标准实高斯平方和除以 $m$，记
$$
h_+(u)=u-\log(1+u)\quad(u>0),\qquad
h_-(u)=-u-\log(1-u)\quad(0<u<1).
$$

**引理 41.2（卡方上下尾）。** 有
$$
\mathbb P(Z\ge1+u)\le e^{-m h_+(u)/2},\qquad
\mathbb P(Z\le1-u)\le e^{-m h_-(u)/2}
\tag{41.2}
$$
在各自的参数范围内成立。特别地，对 $0<u<1$，
$$
\mathbb P(|Z-1|>u)\le 2e^{-m u^2/8},
\qquad \mathbb P(\delta>u)\le 2p e^{-m u^2/8}.
\tag{41.3}
$$

**证明。** $mZ$ 的指数矩为 $(1-2t)^{-m/2}$，$t<1/2$，由单个高斯密度积分并相乘得到。对上尾用 Markov 不等式取 $t=u/[2(1+u)]$；对下尾取 $t=-u/[2(1-u)]$，此时指数函数随 $Z$ 递减。代入即得 (41.2)。又
$$
h_+(u)=\int_0^u\frac{x}{1+x}\,dx\ge\frac{u^2}{2(1+u)}\ge\frac{u^2}{4},
\qquad h_-(u)=\int_0^u\frac{x}{1-x}\,dx\ge\frac{u^2}{2}
$$
对 $0<u<1$ 成立。每个 $D_{jj}$ 都有 $Z$ 的分布，应用并集界即可，最后一步并不要求不同列的长度独立。证毕。

**引理 41.3（由有限多方向控制二次型）。** 对整数 $p\ge1$ 及 $0<\varepsilon<1/2$，存在 $S^{p-1}$ 的欧氏 $\varepsilon$-网 $\mathcal N$，使 $|\mathcal N|\le (1+2/\varepsilon)^p$。任意实对称 $A\in\mathbb R^{p\times p}$ 满足
$$
\|A\|\le \frac{1}{1-2\varepsilon}\max_{y\in\mathcal N}|y^\mathsf T A y|.
\tag{41.4}
$$

**证明。** 逐个选择彼此距离大于 $\varepsilon$ 的球面点，直至无法再加。每个新点为半径 $\varepsilon/2$ 的开球提供一个中心；这些开球互不相交且包含在半径 $1+\varepsilon/2$ 的球里。比较 $p$ 维体积，点数不超过 $(1+2/\varepsilon)^p$，故选择过程可在有限步终止，极大性使每个球面点到某选点的距离不超过 $\varepsilon$。取单位向量 $x$ 使 $|x^\mathsf T A x|=\|A\|$，再用 $\|x-y\|\le\varepsilon$ 的网点 $y$。由
$$
x^\mathsf T A x-y^\mathsf T A y=(x-y)^\mathsf T A x+y^\mathsf T A(x-y),
$$
差的绝对值至多 $2\varepsilon\|A\|$。移项得 (41.4)。证毕。

**定理 41.4（有限样本的谱收缩界）。** 对 $0<u<1$，
$$
\mathbb P(\|S-I_p\|>2u)\le 2\exp(p\log9-mu^2/8).
\tag{41.5}
$$
对 $0<u\le1/4$，同一右侧也上界 $\mathbb P(\|R-I_p\|>4u/(1-2u))$。因此若 $p=p_m=o(m)$，则 $\|R-I_{p_m}\|\to0$ 几乎必然，不要求不同 $m$ 的矩阵相互独立。

**证明。** 固定单位向量 $y$ 时，$Gy$ 的 $m$ 个条目独立标准正态，故 $y^\mathsf T Sy$ 有 $Z$ 的分布。对 $\varepsilon=1/4$ 的网逐点用 (41.3)，再用 (41.4) 得 (41.5)。在 $\|S-I_p\|\le2u$ 的事件上，所有 $|S_{jj}-1|\le2u$，因而
$$
\begin{aligned}
\|R-I_p\|&=\|D^{-1/2}(S-D)D^{-1/2}\|\\
&\le \frac{\|S-I_p\|+\|D-I_p\|}{1-\delta}
\le\frac{4u}{1-2u}.
\end{aligned}
$$
若 $p_m=o(m)$，固定任意 $0<u\le1/4$，最终有 $p_m\log9\le mu^2/16$，故失败概率关于 $m$ 可求和。第一 Borel–Cantelli 引理以及取一列正 $u$ 递减到零，即证几乎必然收敛。证毕。

## 41.3　整体谱不一定收缩，但标准化不改变它的极限

长度只对应 $p$ 个固定坐标方向，故 (41.3) 的代价是 $\log p$；控制所有单位向量需要覆盖整个维数为 $p$ 的方向空间，故 (41.5) 的代价是 $p$。当 $p/m$ 趋向正常数时，单列长度的误差仍趋于零，但 (41.5) 不会给出 $S$ 或 $R$ 接近单位阵。第四、五章建立的协方差谱律给出实际极限。

**定理 41.5（独立球面方向的 Marchenko–Pastur 律）。** 令 $m\to\infty$ 且 $p_m/m\to\gamma\in(0,\infty)$。每个 $R$ 由 $p_m$ 个相互独立、均匀的实球面方向构成，各 $m$ 的随机阵定义在同一概率空间，不要求跨 $m$ 独立。则其经验谱测度几乎必然弱收敛到第五章的 $\mu_\gamma$。而且 $R$ 的零特征值个数几乎必然是 $(p_m-m)_+$。

**证明。** 先用独立标准实高斯矩阵构造各维下的球面方向；对已经给定的整列球面随机阵，可扩充概率空间，为每个方向独立补一个与高斯长度同分布的半径。这保留了原方向的联合分布，也保证每个 $m$ 的 $G$ 具有独立标准实高斯条目。由 (41.3)，对固定 $u\in(0,1)$，因 $p_m=O(m)$，$\mathbb P(\delta>u)$ 可求和。因此 $\delta\to0$ 几乎必然。第五章定理 5.3 适用于 $G^\mathsf T$；条目在每个 $m$ 相互独立、零均值、单位方差和统一各阶矩。第四章定理 4.4 的一阶矩结论同时给 $\operatorname{Tr}(S)/p_m\to1$。对任意有界 Lipschitz 函数 $f$，在同一概率一事件上由 (41.1) 得
$$
\left|\frac1{p_m}\sum_{i=1}^{p_m}\bigl[f(\lambda_i(R))-f(\lambda_i(S))\bigr]\right|
\le \operatorname{Lip}(f)\frac{\delta}{1-\delta}\frac{\operatorname{Tr}(S)}{p_m}
\longrightarrow0.
$$
这些检验函数决定概率测度的弱收敛；因此 $R$ 有同一整体谱律。在扩充概率空间中所得的结论只涉及原方向，故在原空间中也有概率一。秩由命题 40.1 给出。证毕。

**例 41.6（有公共弱相关的矩阵）。** 固定 $c>0$，对 $p>1+c$ 令 $A_p=(1-c/(p-1))I_p+(c/(p-1))\mathbf 1\mathbf 1^\mathsf T$。在 $\mathbf 1$ 方向特征值为 $1+c$，其正交补上为 $1-c/(p-1)$。这是对角元为一的正定矩阵，逐个非对角元都趋于零，而 $\|A_p-I_p\|=c$。第三十九章关于最大相关的结论不能单独保证算子范数趋零。

通常 Pearson 相关还要先减每列的样本均值。若有 $n\ge2$ 行独立高斯观测，令 $m=n-1$，取 $n\times m$ 的矩阵 $V$，其列形成 $\mathbf 1_n^\perp$ 的一组正交基。减均值后各列的内积等于用 $V^\mathsf T$ 投影后各列的内积，因为 $VV^\mathsf T$ 正是中心化投影。对标准高斯，每个投影列仍是 $m$ 维标准高斯，列独立性也保持。因此上述结论须用 $m=n-1$，而不是 $n$。整体谱与小边缘区间里的少数特征值仍是两件事；若要定量说明最大的特征值走到哪里，应另行比较矩形高斯矩阵的极端奇异值。

## 习题

[查看本章题解](SOLUTIONS.md#第四十一章)

<div data-mb-exercise="ch41-ex01">

**练习 41.1（比较小特征值）。** 若 $\delta\le 1/10$，$S$ 的最小正特征值为 $9/10$，求 (41.1) 给出的 $R$ 对应最小正特征值区间；若 $p>m$，是否也能以这个区间下端作为 $\lambda_p(R)$ 的下界？

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2（给定置信水平控制每列）。** 对 $p\ge1,\alpha\in(0,1)$，设 $m>8\log(2p/\alpha)$。用 (41.3) 写出一个显式的 $u<1$，使 $\delta\le u$ 的概率至少为 $1-\alpha$，并给出同一事件上的逐特征值相对误差上界。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3（由目标谱误差反推样本数）。** 给定 $r\in(0,1]$ 和 $\alpha\in(0,1)$。只用定理 41.4，找出足以保证 $\mathbb P(\|R-I_p\|>r)\le\alpha$ 的条件 $m\ge C(r,p,\alpha)$。比较其对 $p$ 的依赖与练习 41.2 的差别。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4（两两接近正交，最大谱值仍可发散）。** 令 $R_p=(1-a_p)I_p+a_p\mathbf 1\mathbf 1^\mathsf T$，其中 $a_p=p^{-1/2}$ 且 $p\ge2$。证明其非对角元都趋零，经验谱测度弱收敛到 $\delta_1$，但最大特征值发散；解释此例为什么不与定理 41.5 矛盾。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5（总体方差不相等时的 Pearson 阵）。** 设第 $j$ 列观测为 $b_j\mathbf 1_n+\sigma_j G_j$，其中 $b_j$ 为实常数、$\sigma_j>0$，$G_j$ 是独立的 $n$ 维标准高斯向量。证明 Pearson 相关矩阵的分布不依赖 $(b_j,\sigma_j)$；若 $p_n/(n-1)\to\gamma>1$，写出零特征值所占比例的极限。

</div>
