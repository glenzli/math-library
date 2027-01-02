# 第一百二十六章 Cantor Julia 集的压力变分原理与平衡概率唯一性

第123章利用长度压力零点确定实逃逸二次 Julia 集的维数，第124章构造不变遍历 Gibbs 测度，第125章通过相对熵证明 Green 测度维数严格小于集合维数。本章将相对熵论证推广至全体不变概率测度，建立压力变分原理、平衡概率的唯一性及压力函数的可微性，为下一章确定不同 Lyapunov 指数水平集的维数提供基础。

## 126.1 实参数的几何压力及 Gibbs 概率

固定 $p(z)=z^2-c$，$c\ge3$，沿用二元符号空间 $\Sigma$、左移 $\sigma$、编码 $\pi_{\rm cod}$ 与归一化圆柱长度 $l_w$，以及畸变常数 $C\ge1$。对任意实数 $s$ 定义

$$
Z_n(s)=\sum_{|w|=n}l_w^s,\qquad
P(s)=\lim_{n\to\infty}\frac1n\log Z_n(s).
$$

第123章已对 $s\ge0$ 建立上述极限。对负参数，仍可利用圆柱长度的准乘法性，只需将畸变常数的指数改用参数的绝对值：

$$
C^{-|s|}Z_n(s)Z_m(s)\le Z_{n+m}(s)\le C^{|s|}Z_n(s)Z_m(s).
$$

当 $s<0$ 时，粗长度界给 $2^nq^{ns}\le Z_n(s)\le2^n r_-^{ns}$，故归一化对数一致有界。因此第123.1节次可加、超可加论证照常给出有限极限，并有

$$
C^{-|s|}e^{nP(s)}\le Z_n(s)\le C^{|s|}e^{nP(s)}.
$$

同理第124章的概率构造与遍历性证明（所有长度乘法比较中的 $C^s$ 改为 $C^{|s|}$）得对每个 $s\in\mathbb R$ 存在不变遍历概率 $\nu_s$，满足

$$
D_s^{-1}e^{-|w|P(s)}l_w^s\le\nu_s([w])\le D_s e^{-|w|P(s)}l_w^s,\qquad
D_s=C^{5|s|}.
$$

压力及 Gibbs 概率向负参数的推广只依赖于圆柱长度为正及有界畸变估计，无须使用压力的解析性。

令 $\phi(\omega)=\log|p'(\pi_{\rm cod}(\omega))|$，由第125章，$\phi$ 连续且有严格正下界。任意词 $|w|=n$、$\omega\in[w]$ 都满足

$$
\left|-\log l_w-\sum_{j=0}^{n-1}\phi(\sigma^j\omega)\right|\le\log C.
$$

## 126.2 不变概率的圆柱熵率及测度熵

对 $\sigma$-不变 Borel 概率 $\eta$ 定义有限层熵和 Lyapunov 指数

$$
\mathsf H_n(\eta)=-\sum_{|w|=n}\eta([w])\log\eta([w]),\qquad
\chi_\eta=\int_\Sigma\phi\,d\eta,
$$

约定 $0\log0=0$。因为有 $2^n$ 个词，$0\le\mathsf H_n(\eta)\le n\log2$。

由有限分布的熵链式不等式，联合熵不超过两个边际熵之和。对长度 $n+m$ 的词，分别考察其前 $n$ 个符号和后 $m$ 个符号；由不变性可知，后者的分布恰为 $m$ 层圆柱分布。因此

$$
\mathsf H_{n+m}(\eta)\le\mathsf H_n(\eta)+\mathsf H_m(\eta).
$$

上述有限概率不等式可直接证明。设联合概率为 $p_{ij}$，边际概率为 $p_i,q_j$。由相对熵非负性，$\sum_{ij}p_{ij}\log(p_{ij}/(p_i q_j))\ge0$（仅对正联合质量项求和，分母必为正），展开即得 $\mathsf H(X,Y)\le\mathsf H(X)+\mathsf H(Y)$。

于是由次可加引理，

$$
h(\eta)=\lim_{n\to\infty}\frac{\mathsf H_n(\eta)}n=\inf_{n\ge1}\frac{\mathsf H_n(\eta)}n\in[0,\log2].
$$

称该极限为符号熵率。以下变分论证仅依赖这一圆柱熵定义，无须额外引用一般测度熵的生成分割定理。由于各圆柱为开闭集，$\eta\mapsto\mathsf H_n(\eta)$ 在概率弱拓扑下连续；$h$ 是对应连续函数族的下确界，故为上半连续函数。又由 $\phi$ 的连续性，$\eta\mapsto\chi_\eta$ 弱连续。

这里的符号熵率亦等于该移位的 Kolmogorov–Sinai 测度熵。为此，设 $\mathcal Q_k$ 为长度 $k$ 的圆柱分割。由前 $n$ 个移位时刻所得原像分割的共同加细为 $\mathcal Q_{n+k-1}$，故 $\mathcal Q_k$ 的熵率等于 $h(\eta)$。这给出测度熵不小于 $h(\eta)$。反之对任一有限 Borel 分割 $\mathcal P=(P_1,\ldots,P_m)$ 及任意 $\delta>0$，由测度正则性可取紧集 $K_i\subset P_i$，使 $\eta(\Sigma\setminus\bigcup_i K_i)=d_0<\delta$。各非空紧集彼此分离；取 $k$ 足够大，使任何长度 $k$ 的圆柱最多与一个非空 $K_i$ 相交（圆柱直径在符号空间的一种相容度量下随 $k$ 一致趋零）。令二元标志 $R=\mathbf1_{\Sigma\setminus\bigcup_iK_i}$，则已知圆柱与 $R=0$ 时，$\mathcal P$ 标签由唯一相交的紧集确定；$R=1$ 时其条件熵至多为 $\log m$。因而链式熵不等式给 $H_\eta(\mathcal P\mid\mathcal Q_k)\le H_2(d_0)+d_0\log m$，其中 $H_2$ 为二元熵。由第117.4节的有限分割条件熵不等式及不变性，$h_\eta(\sigma,\mathcal P)\le h_\eta(\sigma,\mathcal Q_k)+H_\eta(\mathcal P\mid\mathcal Q_k)\le h(\eta)+H_2(d_0)+d_0\log m$。令 $\delta\downarrow0$，再对全部有限 Borel 分割取上确界，即得反向不等式，故两种定义在本系统中一致。

## 126.3 压力变分原理与平衡概率唯一性

**定理（本 Cantor Julia 系统的压力变分原理）。** 对所有 $s\in\mathbb R$，

$$
\boxed{P(s)=\max_{\eta:\,\sigma_*\eta=\eta}\big(h(\eta)-s\chi_\eta\big),}
$$

且唯一取到最大值的不变概率是 Gibbs 概率 $\nu_s$（因而此前的 Gibbs 构造与选择无关）。

**证明。** 对任意不变概率 $\eta$ 和 $n$ 层 Gibbs 分布，定义相对熵

$$
K_n(\eta\mid\nu_s)=\sum_{|w|=n}\eta([w])\log\frac{\eta([w])}{\nu_s([w])}\ge0 .
$$

利用 Gibbs 双边界以及对数长度与 Lyapunov 和的估计，再由 $\eta$ 的不变性对后者积分，得到

$$
\left|K_n(\eta\mid\nu_s)-n(P(s)+s\chi_\eta)+\mathsf H_n(\eta)\right|
\le \log D_s+|s|\log C.
$$

将上式除以 $n$ 并取极限，由非负性得 $P(s)\ge h(\eta)-s\chi_\eta$。

当 $\eta=\nu_s$，相对熵恒为零，取极限得到等号 $P(s)=h(\nu_s)-s\chi_{\nu_s}$，从而最大值达到。

若某个不变 $\eta$ 取得等号，则 $n(P(s)+s\chi_\eta)=n h(\eta)$。而 $\mathsf H_n(\eta)\ge n h(\eta)$（由熵率的下确界定义），故

$$
0\le K_n(\eta\mid\nu_s)\le\log D_s+|s|\log C .
$$

由此得到有限层相对熵的一致上界，而不只是除以 $n$ 后的极限为零。应用第125.3节的绝对连续引理，得 $\eta\ll\nu_s$。又由 $\nu_s$ 的遍历性和两测度的不变性，应用同节的 Birkhoff 论证得 $\eta=\nu_s$。所以平衡概率唯一，证毕。

公平概率 $\nu_0$ 唯一达到熵率最大值 $\log2$；零压力参数的平衡概率 $\nu_{s_*}$ 则满足 $h(\nu_{s_*})=s_*\chi_{\nu_{s_*}}$。因此变分公式将符号熵率与几何增长指数联系起来。

## 126.4 压力可微与严格凸性

令 $\mathcal I$ 为所有不变概率测度构成的集合。该集合在弱拓扑下紧：紧度量空间 $\Sigma$ 上的概率空间弱紧，且 $\sigma$ 连续，故不变性在弱极限下保持。由变分原理，$P(s)$ 为一族仿射函数的最大值，因而为凸函数。又由 $\phi$ 有界，任意两参数对应的压力之差绝对值不超过 $\|\phi\|_\infty$ 与参数差的绝对值之积，故压力连续。

**定理（压力的一阶可微性）。** 对每个 $s\in\mathbb R$，$\nu_s$ 随参数弱连续，且

$$
\boxed{P'(s)=-\chi_{\nu_s}.}
$$

**证明。** 若 $s_j\to s$，取 $\nu_{s_j}$ 的任一弱收敛子列（沿子列仍记为 $j$），极限为 $\eta\in\mathcal I$。由上半连续熵率及连续 Lyapunov 指数，

$$
h(\eta)-s\chi_\eta
\ge\limsup_j(h(\nu_{s_j})-s_j\chi_{\nu_{s_j}})
=\lim_j P(s_j)=P(s).
$$

由变分原理和平衡概率的唯一性，$\eta=\nu_s$。因此所有弱收敛子列均具有相同极限，由弱紧性可知 $\nu_{s_j}\to\nu_s$。又因 $\phi$ 连续，$\chi_{\nu_s}$ 关于 $s$ 连续。

对于 $t>s$，分别把 $\nu_s$ 代入参数 $t$，以及把 $\nu_t$ 代入参数 $s$ 的变分不等式，得到

$$
-\chi_{\nu_s}\le\frac{P(t)-P(s)}{t-s}\le-\chi_{\nu_t}.
$$

令 $t\downarrow s$，两端均趋于 $-\chi_{\nu_s}$；从左侧取相应差商同理。由此得到压力可微性及导数连续性。

进一步，$P$ 严格凸。反设在两个不同参数 $s_1<s_2$ 所确定的线段内，某内点处凸性不等式取等号。令 $\eta$ 为该内点处唯一的平衡概率。由于 $h(\eta)-s\chi_\eta$ 关于 $s$ 仿射，且在两个端点均不超过相应压力，凸性在内点取等号要求两端同时取等号。由平衡概率的唯一性，$\nu_{s_1}=\nu_{s_2}=\eta$。对同一圆柱应用两条 Gibbs 双边界，取对数相减得到

$$
\left|(s_2-s_1)\log l_w-|w|(P(s_2)-P(s_1))\right|
\le\log D_{s_1}+\log D_{s_2}.
$$

这将迫使所有长词的 $-\log l_w/|w|$ 一致趋于同一极限。然而第125.4节已经验证，全正与全负固定词的相应极限分别为 $\log(2\beta)$ 与 $\log(2(\beta-1))$，两者不同，矛盾。故严格凸性成立。

上述证明建立了 $C^1$ 正则性和严格凸性，但没有证明压力实解析或二阶导数处处为正。此类更强结论通常需要额外的转移算子估计。

## 126.5 平衡概率的 Lyapunov 指数参数化

定义

$$
a_-=\min_{\eta\in\mathcal I}\chi_\eta,\qquad
a_+=\max_{\eta\in\mathcal I}\chi_\eta .
$$

由弱紧性和连续性，两个极值均可取到，且 $0<a_-<a_+$；严格不等式由两个不动点上的 Dirac 不变概率具有不同指数可知。设 $\eta_-$ 为最小指数的取到者。对 $s>0$，由变分原理得

$$
h(\nu_s)-s\chi_{\nu_s}\ge h(\eta_-)-s a_-,
$$

因而 $0\le\chi_{\nu_s}-a_-\le(\log2)/s$。类似地与最大指数概率比较，$s<0$ 时 $0\le a_+-\chi_{\nu_s}\le(\log2)/|s|$。因此

$$
\lim_{s\to+\infty}\chi_{\nu_s}=a_-,\qquad
\lim_{s\to-\infty}\chi_{\nu_s}=a_+ .
$$

由压力函数的严格凸性和可微性，导数 $P'$ 严格递增：若在两个不同参数上的导数相同，则凸性使整个中间区间的导数恒定，从而压力在该区间仿射，矛盾。因此 $s\mapsto\chi_{\nu_s}=-P'(s)$ 严格递减且连续，其值域恰为 $(a_-,a_+)$。下一章将利用这种参数对应关系，研究内部 Lyapunov 指数水平集的 Hausdorff 维数。

## 习题

<div data-mb-exercise="ch126-ex01">

对任意 $s<0$，由长度准乘法性证明压力和 Gibbs 构造仍成立，并核对常数 $C^{|s|}$ 的来源。

</div>
<div data-mb-exercise="ch126-ex02">

证明圆柱熵率的次可加性及上半连续性。公平 Bernoulli 概率的熵率是多少？说明为什么所有不变概率的熵率都不超过它。

</div>
<div data-mb-exercise="ch126-ex03">

从 Gibbs 双边界推导相对熵与 $n(P(s)+s\chi_\eta)-\mathsf H_n(\eta)$ 的统一误差界，并解释最大化者的绝对连续性为什么需要 $\mathsf H_n(\eta)\ge nh(\eta)$。

</div>
<div data-mb-exercise="ch126-ex04">

从变分原理和唯一最大化者证明压力可微性。再用两个固定点的乘子差证明压力严格凸性，明确等号为何迫使两端平衡概率相同。

</div>
<div data-mb-exercise="ch126-ex05">

证明任意内部参数对应的 Lyapunov 指数属于 $(a_-,a_+)$，且对每个内部指数有唯一参数；指出为何此证明本身不能判定端点究竟由哪个具体周期轨道达到。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十六章)
