# 第一百二十八章 Cantor Julia 端点指数谱与受控符号块拼接

第127章由有限参数的 Gibbs 概率确定了所有内部 Lyapunov 指数的维数谱。最小和最大指数只在压力参数分别趋于正、负无穷时达到。本章研究指数纤维上的最大熵及其端点极限，再构造符号块拼接集合：利用一系列内部参数的典型块建立端点水平集并确定其维数。相同构造还将用于下一章的 Lyapunov 不规则集。

## 128.1 条件最大熵与端点压力

沿用第126、127章的实二次多项式 $p(z)=z^2-c$（$c\ge3$）、符号空间 $\Sigma$、圆柱长度 $l_w$、连续正函数 $\phi$、压力 $P(s)$ 和 Gibbs 概率 $\nu_s$。令 $\mathcal I$ 为移位不变概率的紧凸集，并以

$$
a_-=\min_{\eta\in\mathcal I}\chi_\eta,\qquad
a_+=\max_{\eta\in\mathcal I}\chi_\eta,\qquad
\chi_\eta=\int\phi\,d\eta
$$

记指数范围。对任意 $a\in[a_-,a_+]$，定义条件最大熵

$$
H(a)=\max_{\eta\in\mathcal I:\,\chi_\eta=a}h(\eta).
$$

指数纤维非空，因为两个端点测度的凸组合可实现闭区间内任意指数。该纤维紧，熵率上半连续（第126章），故最大值可取到。函数 $H$ 上半连续：若 $a_j\to a$，选择使最大熵趋于上极限的子列，再从相应最大化测度中取弱收敛子列；极限指数为 $a$，熵上极限不超过极限测度的熵，因而不超过 $H(a)$。

此外，$H$ 为凹函数。有限圆柱熵关于概率测度凹，除以圆柱长度并取极限后仍凹。考虑两个指数纤维上最大化测度的凸组合，其指数为原指数的凸组合，熵率不小于原熵率的同权重凸组合，故条件最大熵满足凹性不等式。由第126章变分原理，

$$
P(s)=\max_{a\in[a_-,a_+]}\big(H(a)-sa\big).
$$

对于有限参数 $s$，记 $a_s=\chi_{\nu_s}$、$h_s=h(\nu_s)$，则 $H(a_s)=h_s$，否则同一指数下存在更高熵的测度，与压力最大化矛盾。

**定理（端点压力与熵）。** 有

$$
\begin{aligned}
\lim_{s\to+\infty}\big(P(s)+sa_-\big)&=H(a_-),\\
\lim_{s\to-\infty}\big(P(s)+sa_+\big)&=H(a_+),
\end{aligned}
$$

且 $h_s\to H(a_-)$ 当 $s\to+\infty$，$h_s\to H(a_+)$ 当 $s\to-\infty$。

**证明。** 对 $s>0$，

$$
P(s)+sa_-=h_s-s(a_s-a_-)\ge H(a_-),
$$

所以 $h_s\ge H(a_-)$，且该压力组合不超过 $h_s$。由 $a_s\to a_-$（第126.5节）及 $H$ 上半连续，$\limsup h_s\le H(a_-)$。夹逼得到两个极限。同理，当 $s<0$，

$$
P(s)+sa_+=h_s-|s|(a_+-a_s)\ge H(a_+),
$$

而 $a_s\to a_+$，得到另一端。证毕。

在内部，$a\mapsto s(a)$ 连续且 $H(a)=P(s(a))+s(a)a$；上述极限同时表明，从内部趋于端点时 $H$ 收敛到相应端点值。故条件最大熵在整个闭区间连续。

## 128.2 有足够数量的典型符号块

固定有限参数 $s$ 及任意 $\epsilon>0$。以下证明存在任意大的整数 $m$ 及非空词集合 $\mathcal W(s,m,\epsilon)$，其中各词长度为 $m$，且满足

$$
\left|-\frac1m\log l_w-a_s\right|\le\epsilon,\qquad
\left|\frac1m\log|\mathcal W(s,m,\epsilon)|-h_s\right|\le\epsilon.
$$

事实上，对全部充分大的 $m$ 均可作上述构造。

由 $\nu_s$ 遍历性，Birkhoff 定理给 $\nu_s$ 几乎处处的时间平均 $\phi$ 收敛到 $a_s$。圆柱长度对数与 Birkhoff 和只差统一常数 $\log C$，故令

$$
\delta=\frac{\epsilon}{4(1+|s|)}
$$

并选择词集合满足 $\big|-\frac1m\log l_w-a_s\big|\le\delta$。其圆柱并在 $m\to\infty$ 时的 $\nu_s$ 概率趋于1，特别充分大时至少为 $1/2$。利用 Gibbs 界及 $h_s=P(s)+sa_s$，每个入选词的质量满足

$$
\left|-\frac1m\log\nu_s([w])-h_s\right|
\le |s|\delta+\frac{\log D_s}{m}\le\epsilon/2
$$

在 $m$ 足够大时成立。由于这些词总质量至少一半且至多一，得到

$$
\frac12 e^{m(h_s-\epsilon/2)}\le|\mathcal W|
\le e^{m(h_s+\epsilon/2)}.
$$

再取充分大的 $m$，使 $\log2/m\le\epsilon/2$，得到所需双边计数界。上述论证对每个有限参数 $s$ 分别成立。因此即使后续参数序列无界，亦可逐一选取足够大的块长，无须假定 Gibbs 常数关于所有参数一致有界。

## 128.3 受控符号块拼接引理

令 $(a_j,h_j)$ 为一列来自有限 Gibbs 参数的指数熵对，$\epsilon_j\downarrow0$。依上节可选整数 $m_j$ 严格递增且 $m_j\ge j$，以及对应的词集合 $\mathcal W_j$，使所有词和集合大小满足

$$
|-\log l_w-m_ja_j|\le \epsilon_jm_j,\qquad
|\log|\mathcal W_j|-m_jh_j|\le\epsilon_jm_j.
$$

这些数据可以先逐一选定。然后选择正整数 $r_j$ 表示第 $j$ 阶段重复的块数，总长度记为

$$
N_0=0,\qquad N_j=N_{j-1}+r_jm_j.
$$

要求 $N_j\ge j m_{j+1}$，对各 $j$，该条件可通过增大重复次数实现。定义集合 $E$：无限词由第一阶段的 $r_1$ 个 $\mathcal W_1$ 中的块、第二阶段的 $r_2$ 个 $\mathcal W_2$ 中的块，依此拼接构成。全移位允许任意有限词拼接，无须插入中间符号。各阶段限制均为开闭条件，故 $E$ 紧且非空。定义其乘积概率 $\vartheta$：各块在相应的 $\mathcal W_j$ 内均匀选取，且彼此独立；推前至 Julia 集后仍记为同一符号。

对任意长度为 $n$ 的前缀，以 $\mathcal B_n$ 记其中完整块的索引集，并以 $j(B)$ 表示各块所属的阶段。末尾至多含一个未完成的当前块。定义

$$
A(n)=\sum_{B\in\mathcal B_n} m_{j(B)}a_{j(B)},\qquad
Q(n)=\sum_{B\in\mathcal B_n} m_{j(B)}h_{j(B)}.
$$

则对所有入选编码，统一有

$$
-\log l_{\omega|_n}=A(n)+o(n),\qquad
-\log\vartheta([\omega|_n])=Q(n)+o(n).
$$

**证明。** 反复应用长度准乘法性，前缀的对数长度与完整块及末尾部分块的对数长度之和的差的绝对值不超过 $(|\mathcal B_n|+1)\log C$。各完整块的指数误差由 $\epsilon_j m_j$ 控制。由于 $m_j\to\infty$，对任意给定的块长下界，均只有有限个早期阶段不满足这一界，故完整块数除以 $n$ 趋零。又因为晚期阶段的 $\epsilon_j$ 可任意小，总指数误差满足 $\sum_{B\in\mathcal B_n}\epsilon_{j(B)}m_{j(B)}=o(n)$。当前部分块的长度至多为 $m_j$；若处于阶段 $j\ge2$，则 $n\ge N_{j-1}\ge (j-1)m_j$，故部分长度为 $o(n)$。由 $\phi$ 的有界性和圆柱长度比较，部分块对数的绝对值至多为 $\|\phi\|_\infty m_j+\log C=o(n)$。由此得到第一式。

对于第二式，每个完整块的概率恰为 $|\mathcal W_j|^{-1}$。若存在部分块，因该部分前缀至少能延拓为一个允许词，其概率介于 $|\mathcal W_j|^{-1}$ 与1之间，故负对数至多为 $m_j\log2=o(n)$。完整块的误差之和亦由 $\sum\epsilon_jm_j=o(n)$ 控制。以上各项估计均与具体选取的词无关，故误差一致。证毕。

## 128.4 端点水平集的精确维数

取 $a_*$ 为 $a_-$ 或 $a_+$，选择有限 Gibbs 参数 $s_j\to+\infty$ 或 $-\infty$。由第128.1节，$a_j=a_{s_j}\to a_*$、$h_j=h_{s_j}\to H(a_*)$。按上一节构造 $E,\vartheta$。完成块总长度与 $n$ 只差 $o(n)$，并且目标指数、熵都趋于所选值，故

$$
-\frac1n\log l_{\omega|_n}\to a_*,\qquad
-\frac1n\log\vartheta([\omega|_n])\to H(a_*)
$$

对每个 $\omega\in E$ 成立。第一式意味着 $E$ 的 Julia 像完全位于 $J(a_*)$ 中，因此端点水平集非空。利用第127.1节的球圆柱比较，$\vartheta$ 在其支持的每个点的局部维数为 $H(a_*)/a_*$。故第121章的精确维数判据给出

$$
\dim_H J(a_*)\ge H(a_*)/a_*.
$$

而第127.3节对任意有限 $s$ 的水平集上界普遍成立；令 $s$ 向相应无穷方向趋近，再用第128.1节的端点压力极限得相反方向。

**定理（闭区间 Lyapunov 谱）。** 对每个 $a\in[a_-,a_+]$，均有非空水平集及公式

$$
\boxed{\dim_H J(a)=\frac{H(a)}{a}
=\inf_{s\in\mathbb R}\frac{P(s)+sa}{a}.}
$$

内部情形由第127章，端点情形由上证。第二个等号在端点来自压力极限与变分下界。在整个闭区间内，该维数谱连续，因为 $H$ 连续且 $a_->0$。

## 128.5 最大指数端点的具体识别

沿用实 Julia 包含于 $[-\beta,\beta]$，其中 $\beta>0$ 为正固定点，即 $\beta^2-c=\beta$。因为 $\phi=\log(2|x|)$，所以 $\phi\le\log(2\beta)$，且正固定点达到该值。故

$$
a_+=\log(2\beta).
$$

若某不变概率达到这一最大指数，则其对连续势函数的积分达到逐点最大值，故必须支撑于 $|x|=\beta$ 的两个点 $\{\beta,-\beta\}$。由 $p(-\beta)=p(\beta)=\beta$，不变性迫使该概率为 $\delta_\beta$。该固定点概率的熵率为零，故 $H(a_+)=0$，$\dim_H J(a_+)=0$。这里确定的是水平集维数和最大化概率的唯一性，并不保证水平集仅包含固定点。

对于最小端点，本章已建立相应的变分公式及维数，但尚未确定具体的极小化轨道。负固定点的指数给出最小端点的上界，不应直接将其视为最小值。

## 习题

<div data-mb-exercise="ch128-ex01">

证明条件最大熵 $H$ 的达到性、上半连续性与凹性，并从变分原理导出两个端点压力及 Gibbs 熵的极限。

</div>
<div data-mb-exercise="ch128-ex02">

由遍历性及 Gibbs 圆柱界证明典型符号块的长度指数与计数量级双侧估计。为什么参数序列无界时必须逐个选择足够大的块长？

</div>
<div data-mb-exercise="ch128-ex03">

详细证明受控拼接的两个统一 $o(n)$ 估计，尤其说明为何额外条件 $N_{j-1}\ge(j-1)m_j$ 必不可少于当前的部分块论证。

</div>
<div data-mb-exercise="ch128-ex04">

用拼接引理证明两个端点水平集的非空性及精确 Hausdorff 维数，从而得到闭区间的连续维数谱。

</div>
<div data-mb-exercise="ch128-ex05">

证明 $a_+=\log(2\beta)$ 及达到该指数的不变概率唯一。说明这为何导致最大端点水平集维数为零，但没有证明其只有一个点。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十八章)
