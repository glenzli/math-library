# 第一百二十六章 Cantor Julia 的压力变分原理与唯一平衡概率

第123章从长度压力零点求出实逃逸二次 Julia 集维数，第124章构造不变遍历 Gibbs 概率，第125章又由相对熵证明 Green 测度维数严格小于集合维数。本章把相对熵论证扩展到所有不变概率，得到压力的完整变分表示、平衡概率唯一性及压力关于参数的可微性。这些结论为下一章计算不同 Lyapunov 指数所对应的点集维数提供了基础。

## 126.1 将几何压力推广到所有实参数

固定 $p(z)=z^2-c$，$c\ge3$，沿用二元符号空间 $\Sigma$、左移 $\sigma$、编码 $\pi_{\rm cod}$ 与归一化圆柱长度 $l_w$，以及畸变常数 $C\ge1$。对任意实数 $s$ 定义

$$
Z_n(s)=\sum_{|w|=n}l_w^s,\qquad
P(s)=\lim_{n\to\infty}\frac1n\log Z_n(s).
$$

第123章已对 $s\ge0$ 构造该极限。对任意负参数，同样利用长度准乘法性，只有常数指数改用绝对值：

$$
C^{-|s|}Z_n(s)Z_m(s)\le Z_{n+m}(s)\le C^{|s|}Z_n(s)Z_m(s).
$$

因此第123.1节次可加、超可加论证照常给出有限极限，并有

$$
C^{-|s|}e^{nP(s)}\le Z_n(s)\le C^{|s|}e^{nP(s)}.
$$

同理第124章的概率构造与遍历性证明（所有长度乘法比较中的 $C^s$ 改为 $C^{|s|}$）得对每个 $s\in\mathbb R$ 存在不变遍历概率 $\nu_s$，满足

$$
D_s^{-1}e^{-|w|P(s)}l_w^s\le\nu_s([w])\le D_s e^{-|w|P(s)}l_w^s,\qquad
D_s=C^{5|s|}.
$$

这一负参数扩展只用到统一正的有限圆柱长度和有界畸变，不需要提前作解析压力理论。

令 $\phi(\omega)=\log|p'(\pi_{\rm cod}(\omega))|$，由第125章，$\phi$ 连续且有严格正下界。任意词 $|w|=n$、$\omega\in[w]$ 都满足

$$
\left|-\log l_w-\sum_{j=0}^{n-1}\phi(\sigma^j\omega)\right|\le\log C.
$$

## 126.2 不变概率的圆柱熵率

对 $\sigma$-不变 Borel 概率 $\eta$ 定义有限层熵和 Lyapunov 指数

$$
\mathsf H_n(\eta)=-\sum_{|w|=n}\eta([w])\log\eta([w]),\qquad
\chi_\eta=\int_\Sigma\phi\,d\eta,
$$

约定 $0\log0=0$。因为有 $2^n$ 个词，$0\le\mathsf H_n(\eta)\le n\log2$。

由有限概率的链式熵不等式，联合熵不超过两个边际熵之和，对 $n+m$ 词的前 $n$ 个符号与后 $m$ 个符号，后一组的分布由不变性恰为 $m$ 层分布。故

$$
\mathsf H_{n+m}(\eta)\le\mathsf H_n(\eta)+\mathsf H_m(\eta).
$$

为见该有限概率不等式，设联合概率为 $p_{ij}$，边际为 $p_i,q_j$。相对熵 $\sum_{ij}p_{ij}\log(p_{ij}/(p_i q_j))\ge0$（只在正联合质量格上求和，分母必正），展开即为 $\mathsf H(X,Y)\le\mathsf H(X)+\mathsf H(Y)$。

于是由次可加引理，

$$
h(\eta)=\lim_{n\to\infty}\frac{\mathsf H_n(\eta)}n=\inf_{n\ge1}\frac{\mathsf H_n(\eta)}n\in[0,\log2].
$$

称其为符号熵率。本文的变分论证只使用这一圆柱熵定义，因此无须额外利用一般测度熵的生成分割定理。圆柱开闭，故 $\eta\mapsto\mathsf H_n(\eta)$ 对概率弱拓扑连续，$h$ 为这些连续函数的下确界，因而上半连续。另由 $\phi$ 连续，$\eta\mapsto\chi_\eta$ 弱连续。

## 126.3 变分原理和唯一性

**定理（本 Cantor Julia 系统的压力变分原理）。** 对所有 $s\in\mathbb R$，

$$
\boxed{P(s)=\max_{\eta:\,\sigma_*\eta=\eta}\big(h(\eta)-s\chi_\eta\big),}
$$

且唯一取到最大值的不变概率是 Gibbs 概率 $\nu_s$（因而此前的 Gibbs 构造与选择无关）。

**证明。** 对任意不变概率 $\eta$ 和 $n$ 层 Gibbs 分布，定义相对熵

$$
K_n(\eta\mid\nu_s)=\sum_{|w|=n}\eta([w])\log\frac{\eta([w])}{\nu_s([w])}\ge0 .
$$

用 Gibbs 双边界及长度对数与 Lyapunov 和的比较，再用 $\eta$ 不变性对其积分，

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

这是一致有界的有限层相对熵，而不只是除以 $n$ 后趋零。由第125.3节的绝对连续引理，$\eta\ll\nu_s$。又 $\nu_s$ 遍历且二者都不变，由同节的 Birkhoff 论证得 $\eta=\nu_s$。所以平衡概率唯一，证毕。

公平概率 $\nu_0$ 对应熵率最大值 $\log2$，而 $\nu_{s_*}$ 对应零压力 $h(\nu_{s_*})=s_*\chi_{\nu_{s_*}}$。该统一公式把几何与概率两个量联系起来。

## 126.4 压力可微与严格凸性

令 $\mathcal I$ 为全体不变概率。它在概率弱拓扑下紧：概率空间在紧度量 $\Sigma$ 上弱紧，而 $\sigma$ 连续，不变条件在弱极限下保持。变分原理给 $P(s)$ 为一族仿射函数的最大值，故凸；又 $\phi$ 有界，两参数间压力差的绝对值不超过 $\|\phi\|_\infty$ 乘参数差，故连续。

**定理（压力的一阶可微性）。** 对每个 $s\in\mathbb R$，$\nu_s$ 随参数弱连续，且

$$
\boxed{P'(s)=-\chi_{\nu_s}.}
$$

**证明。** 若 $s_j\to s$，取 $\nu_{s_j}$ 的任一弱收敛子列，极限为 $\eta\in\mathcal I$。由上半连续熵率及连续 Lyapunov 指数，

$$
h(\eta)-s\chi_\eta
\ge\limsup_j(h(\nu_{s_j})-s_j\chi_{\nu_{s_j}})
=\lim_j P(s_j)=P(s).
$$

变分原理与唯一性给 $\eta=\nu_s$。所以所有子列极限一致，弱紧性推出 $\nu_{s_j}\to\nu_s$。因 $\phi$ 连续，$\chi_{\nu_s}$ 随 $s$ 连续。

对于 $t>s$，分别把 $\nu_s$ 代入参数 $t$，以及把 $\nu_t$ 代入参数 $s$ 的变分不等式，得到

$$
-\chi_{\nu_s}\le\frac{P(t)-P(s)}{t-s}\le-\chi_{\nu_t}.
$$

两端随 $t\downarrow s$ 同趋 $-\chi_{\nu_s}$，从另一侧同理。这得出可微性和导数连续性。

事实上 $P$ 严格凸。反设在两个不同参数 $s_1<s_2$ 的中间点取得线性插值的等号。取该中间点的唯一平衡概率 $\eta$。因 $h(\eta)-s\chi_\eta$ 关于 $s$ 仿射，且它在两端都不超过相应压力，若中间取等号，则两端必须同时取等号。由唯一性，$\nu_{s_1}=\nu_{s_2}=\eta$。对同一圆柱应用两个 Gibbs 双边界，取对数相减得到

$$
\left|(s_2-s_1)\log l_w-|w|(P(s_2)-P(s_1))\right|
\le\log D_{s_1}+\log D_{s_2}.
$$

这将迫使所有长词的 $-\log l_w/|w|$ 一致趋于同一极限。然而第125.4节已经验证，全正与全负固定词的相应极限分别为 $\log(2\beta)$ 与 $\log(2(\beta-1))$，两者不同，矛盾。故严格凸性成立。

这里证明了 $C^1$ 与严格凸性；没有证明压力为实解析或二阶导数严格正。这样的更强结论通常需要额外的转移算子估计。

## 126.5 Lyapunov 指数的参数范围

定义

$$
a_-=\min_{\eta\in\mathcal I}\chi_\eta,\qquad
a_+=\max_{\eta\in\mathcal I}\chi_\eta .
$$

两端由于弱紧性与连续性均达到，且 $0<a_-<a_+$，严格不等由两个固定点各自的 Dirac 不变概率给出。设 $\eta_-$ 是最小指数的取到者。对 $s>0$，变分原理说明

$$
h(\nu_s)-s\chi_{\nu_s}\ge h(\eta_-)-s a_-,
$$

因而 $0\le\chi_{\nu_s}-a_-\le(\log2)/s$。类似地与最大指数概率比较，$s<0$ 时 $0\le a_+-\chi_{\nu_s}\le(\log2)/|s|$。因此

$$
\lim_{s\to+\infty}\chi_{\nu_s}=a_-,\qquad
\lim_{s\to-\infty}\chi_{\nu_s}=a_+ .
$$

由于严格凸且可微，$P'$ 严格递增：若两个不同参数上的导数相同，则凸性令整个中间区间导数恒定，从而压力仿射，矛盾。因此 $s\mapsto\chi_{\nu_s}=-P'(s)$ 严格递减且连续，值域恰为 $(a_-,a_+)$。下一章将以这些参数为桥，计算每个内部 Lyapunov 指数对应点集的 Hausdorff 维数。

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
