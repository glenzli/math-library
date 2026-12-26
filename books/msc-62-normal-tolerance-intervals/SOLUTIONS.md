# 习题解答

## 第一章　怎样保证总体的一定比例低于一个上限

<div data-mb-solution="normal-tolerance-01-known-scale-answer" data-mb-for="normal-tolerance-01-known-scale">

**练习 1.1 解。** $z_p=1,z_\gamma=2$，所以（1.3）给出 $k=1+2/2=2$。上侧端点是 $U=8+2\cdot2=12$，下侧端点为 $L=8-2\cdot2=4$。对下限，$L\le\mu-\sigma z_p$ 等价于 $Z\le\sqrt n(k-z_p)$，概率为 $\Phi(2)$，与上限的校准相同。

</div>

<div data-mb-solution="normal-tolerance-01-symmetry-answer" data-mb-for="normal-tolerance-01-symmetry">

**练习 1.2 解。** $z_p=0$，所以需要中心 $t_1$ 分位数。令 $T=G/|H|$，其中 $G,H$ 独立标准正态。$T$ 的符号和 $G$ 相同，且 $G$ 的符号独立于 $(|G|,|H|)$。两个绝对值是连续同分布的独立变量，故 $\mathbb P(|G|\le|H|)=1/2$。因此
$$
\mathbb P(T\le1)=\mathbb P(G\le0)+\mathbb P(G>0,\,|G|\le|H|)=\frac12+\frac14.
$$
由 $T$ 连续且关于零对称，三个概率 $3/4,1/2,1/4$ 的分位数依次是 $1,0,-1$。除以 $\sqrt2$，得三个单侧系数 $1/\sqrt2,0,-1/\sqrt2$。

</div>

<div data-mb-solution="normal-tolerance-01-prediction-answer" data-mb-for="normal-tolerance-01-prediction">

**练习 1.3 解。** 新读数减样本均值是均值为零、方差为 $\sigma^2(1+1/9)$ 的正态变量，故给定的上限在单次预测意义下以概率 $p=\Phi(2)$ 覆盖新读数。内容达到 $p$ 则要求实际的上限至少为 $\mu+2\sigma$。已知尺度下的系数是 $k=2\sqrt{10}/3$，相应的内容置信度为
$$
\Phi\bigl(3(k-2)\bigr)=\Phi\bigl(2(\sqrt{10}-3)\bigr).
$$
$\sqrt{10}<4$，所以这一置信度严格小于 $\Phi(2)$。

</div>

<div data-mb-solution="normal-tolerance-01-monotone-answer" data-mb-for="normal-tolerance-01-monotone">

**练习 1.4 解。** 固定 $p$ 时，由 $R>0$ 和 $\Phi$ 严格递增知 $A_p(k)$ 严格递增，故 $\gamma$ 越大，解 $A_p(k)=\gamma$ 的系数越大。固定 $k$ 而增大 $p$，$z_p$ 严格增大，所以括号中的随机自变量逐点下降，$A_p(k)$ 严格下降。要回到同一 $\gamma$，必须严格提高 $k$。零系数的事件概率恰为 $A_p(0)=\Phi(-\sqrt n z_p)$，所以 $k_1=0$ 当且仅当 $\gamma=\Phi(-\sqrt n z_p)$。

</div>

<div data-mb-solution="normal-tolerance-01-limit-answer" data-mb-for="normal-tolerance-01-limit">

**练习 1.5 解。** $V/\nu$ 的均值为 $1$、方差为 $2/\nu$，故由 Chebyshev 不等式 $V/\nu\to1$（依概率），因而 $R=\sqrt{V/\nu}\to1$。同时 $Z/\sqrt n$ 的均值为零，方差 $1/n$ 趋零，所以它依概率趋零。对固定 $k$，于是 $Z/\sqrt n+kR\to k$（依概率）。若 $k_-<z_p<k_+$，则
$$
\mathbb P(Z/\sqrt n+k_-R\ge z_p)\longrightarrow0,\qquad
\mathbb P(Z/\sqrt n+k_+R\ge z_p)\longrightarrow1.
$$
当 $n$ 充分大时，两个概率夹住 $\gamma$。按（1.2）的单调性，精确系数也被 $k_-,k_+$ 夹住。使两个常数任意逼近 $z_p$，得到结论。

</div>

## 第二章　怎样校准以样本均值为中心的双侧容限

<div data-mb-solution="normal-tolerance-02-known-center-answer" data-mb-for="normal-tolerance-02-known-center">

**练习 2.1 解。** 样本均值作中心时，标准化半宽恒为 $a_p$，中心误差为 $M$。由命题 2.1，只有 $M=0$ 时这份半宽达到所需的 $r_p(|M|)$。因为 $M$ 是连续正态变量，置信度为零。若改用真实均值作中心，标准化区间恒为 $[-a_p,a_p]$，内容恰为 $2\Phi(a_p)-1=p$。

</div>

<div data-mb-solution="normal-tolerance-02-bracket-answer" data-mb-for="normal-tolerance-02-bracket">

**练习 2.2 解。** 这里 $a_p=1$、$\nu=1$。若 $Q\sim\chi_1^2$，写 $Q=G^2$，则对 $x\ge0$ 有 $\Pr(\sqrt Q\le x)=2\Phi(x)-1$。因此 $\sqrt{q_1(a)}=z_{(1+a)/2}$。在（2.4）的下界中用 $1-\gamma=3/4$，得到 $1/z_{7/8}$。上界使用 $\sqrt\gamma=1/2$，故 $m_0=z_{3/4}/\sqrt2$、$s_0=z_{3/4}$。综上，
$$
\frac1{z_{7/8}}< k_2\le \frac1{z_{3/4}}+\frac1{\sqrt2}.
$$

</div>

<div data-mb-solution="normal-tolerance-02-central-quantiles-answer" data-mb-for="normal-tolerance-02-central-quantiles">

**练习 2.3 解。** 对正中心 $m$，同时含住 $-a_p,a_p$ 所需半宽为 $m+a_p$，因为更远的端点是 $-a_p$。由（2.2），$r_p(m)<m+a_p$。取两者的算术平均作半宽，则它超过 $r_p(m)$，所以内容严格大于 $p$，同时还没达到 $m+a_p$，所以左端点在 $-a_p$ 右侧。

对任意 $k>0$，给定 $|M|=m>0$，两个事件的差包含
$$
\frac{r_p(m)}{k}\le R<\frac{m+a_p}{k}.
$$
这是正半轴上一段非空区间。尺度比 $R$ 独立于均值误差，并且在正半轴有正密度，所以该区间概率为正。对 $|M|$ 积分（$|M|>0$ 几乎必然），得内容事件的概率严格较大。

</div>

<div data-mb-solution="normal-tolerance-02-known-scale-answer" data-mb-for="normal-tolerance-02-known-scale">

**练习 2.4 解。** 给定尺度时，标准化半宽是常数 $k$，内容至少为 $p$ 的事件是 $r_p(|Z|/\sqrt n)\le k$。由 $r_p$ 的严格单调性，取
$$
k=r_p\!\left(\frac{z_{(1+\gamma)/2}}{\sqrt n}\right)
$$
后，此事件等价于 $|Z|\le z_{(1+\gamma)/2}$，概率恰为 $\gamma$。

</div>

<div data-mb-solution="normal-tolerance-02-large-sample-answer" data-mb-for="normal-tolerance-02-large-sample">

**练习 2.5 解。** 内容达到 $p$ 等价于 $k\ge r_p(|Z|/\sqrt n)/R$。因此精确系数就是随机量 $r_p(|Z|/\sqrt n)/R$ 的 $\gamma$ 分位数。如练习 1.5，$|Z|/\sqrt n\to0$ 且 $R\to1$（均依概率）。结合 $r_p$ 在零处连续及 $r_p(0)=a_p$，这个随机量依概率趋于 $a_p$。于是任取 $0<\varepsilon<a_p$，其小于等于 $a_p-\varepsilon$ 的概率趋零，而小于等于 $a_p+\varepsilon$ 的概率趋一。对充分大的 $n$，$\gamma$ 分位数位于这两个数之间，故 $k_2(n,p,\gamma)\to a_p$。

</div>
