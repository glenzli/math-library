# 第三十三章　信息扩大下的鞅与可预测补偿

一个过程是否为鞅，不仅由它自身的取值决定，还取决于观察者在每个时刻掌握的信息。若观察者预先知道一个与未来有关的事件，本来不可预测的增量可能具有系统的条件均值。扩大信息集之后需要重新确定可预测的补偿项，而独立的附加信息则不会改变原鞅。本章在有限离散时域中刻画鞅保持的充要条件，并利用条件概率密度明确计算初始信息扩大造成的漂移。

## 33.1 两个信息过滤的比较

在概率空间上，固定整数终点 $N$。设 $(\mathcal F_t)_{t=0}^N$ 和 $(\mathcal G_t)_{t=0}^N$ 为两个递增过滤，且 $\mathcal F_t\subseteq\mathcal G_t$。每个 $\mathcal F$ 鞅都是 $\mathcal G$ 适应过程，但其增量在给定较大过滤时未必均值为零。

**定义 33.1（浸入性质）。** 若每个有界 $\mathcal F$ 鞅都是 $\mathcal G$ 鞅，则称 $\mathcal F$ 在 $\mathcal G$ 中具有浸入性质。在有限区间中也可将其称为保持鞅的过滤扩大。

**定理 33.2（浸入性质的等价条件）。** 以下条件相互等价：

- 每个有界 $\mathcal F$ 鞅都是 $\mathcal G$ 鞅；
- 对任意有界 $\mathcal F_N$ 可测的 $X$，每个 $t$ 都有 $\mathbb E(X|\mathcal G_t)=\mathbb E(X|\mathcal F_t)$；
- 给定 $\mathcal F_t$，终点信息 $\mathcal F_N$ 与额外信息 $\mathcal G_t$ 条件独立，即对任意有界 $\mathcal F_N$ 可测的 $X$ 与 $\mathcal G_t$ 可测的 $Y$，
  
$$
 \mathbb E(XY|\mathcal F_t)
   =\mathbb E(X|\mathcal F_t)\mathbb E(Y|\mathcal F_t).
 \tag{33.1}
$$

**证明。** 若第一条件成立，令 $M_t=\mathbb E(X|\mathcal F_t)$。它是有界 $\mathcal F$ 鞅，因此也是 $\mathcal G$ 鞅，终点 $M_N=X$。所以 $\mathbb E(X|\mathcal G_t)=M_t$，得第二条件。反过来，任意有界 $\mathcal F$ 鞅由终点表示 $M_t=\mathbb E(M_N|\mathcal F_t)$，第二条件立即得到其在 $\mathcal G$ 下的终点条件期望表示，所以它也是 $\mathcal G$ 鞅。

由第二条件及逐层条件化，

$$
 \mathbb E(XY|\mathcal F_t)
 =\mathbb E[Y\mathbb E(X|\mathcal G_t)|\mathcal F_t]
 =\mathbb E(X|\mathcal F_t)\mathbb E(Y|\mathcal F_t).
$$

最后若第三条件成立，对所有有界 $\mathcal G_t$ 可测的 $Y$ 取全期望得 $\mathbb E(XY)=\mathbb E[\mathbb E(X|\mathcal F_t)Y]$。由于 $\mathbb E(X|\mathcal F_t)$ 本身是 $\mathcal G_t$ 可测的，条件期望的定义给第二条件。

**推论 33.3（独立初始信息保持全部鞅）。** 若附加随机变量 $L$ 独立于 $\mathcal F_N$，定义 $\mathcal G_t=\mathcal F_t\vee\sigma(L)$，则浸入成立。

**证明。** 对每个 $\mathcal F_t$ 事件 $B$ 和 $\sigma(L)$ 事件 $C$，终点变量 $X$ 有界且 $\mathcal F_N$ 可测时，

$$
 \mathbb E[X\mathbf1_B\mathbf1_C]
 =P(C)\mathbb E(X\mathbf1_B)
 =\mathbb E[\mathbb E(X|\mathcal F_t)\mathbf1_B\mathbf1_C].
$$

由单调类定理，这一积分恒等式推广到生成 $\mathcal G_t$ 的所有事件，故 $\mathcal G_t$ 条件期望与原条件期望相同。定理 33.2 得结论。

## 33.2 不保持鞅时的补偿项

设 $M$ 为平方可积的 $\mathcal F$ 鞅，记 $\Delta M_t=M_t-M_{t-1}$。在 $\mathcal G$ 下定义可预测漂移

$$
 a_t=\mathbb E(\Delta M_t|\mathcal G_{t-1}),\quad
 A_t=\sum_{j=1}^t a_j,\quad
 \widetilde M_t=M_t-A_t,\quad A_0=0.
$$

**命题 33.4（扩大过滤下的补偿和能量）。** $\widetilde M$ 是平方可积的 $\mathcal G$ 鞅；$A$ 是以零开始的唯一 $\mathcal G$ 可预测补偿，使 $M-A$ 成为 $\mathcal G$ 鞅。并且

$$
 \begin{aligned}
 \mathbb E[(\Delta\widetilde M_t)^2|\mathcal G_{t-1}]
 &=\mathbb E[(\Delta M_t)^2|\mathcal G_{t-1}]-a_t^2,\\
 \mathbb E[(\widetilde M_N-M_0)^2]
 &=\sum_{t=1}^N\mathbb E[(\Delta M_t)^2]
      -\sum_{t=1}^N\mathbb E a_t^2 .
 \end{aligned}
 \tag{33.2}
$$

**证明。** 条件期望的定义给 $\mathbb E(\Delta M_t-a_t|\mathcal G_{t-1})=0$，可积性及适应性明显；平方可积由条件 Jensen 得到。任意其他可预测补偿 $B$ 的差分必须满足 $\Delta B_t=\mathbb E(\Delta M_t|\mathcal G_{t-1})$，故从相同初值零出发就等于 $A$。第一式通过展开中心化增量平方并条件化得到。将新的鞅增量在 $L^2$ 中正交（较早增量对后来增量的上一时刻可测）逐项求和，得第二式。

这里不能直接断言 $A_N$ 和 $\widetilde M_N$ 在 $L^2$ 中正交，因为可预测漂移在以后时刻可能依赖鞅的早期波动。式（33.2）分解的是每一步的增量能量，而不是某个任意终点分解中的方差加法。

## 33.3 预先揭晓的有限值信息

令 $L$ 取有限个值，$\mathcal G_t=\mathcal F_t\vee\sigma(L)$。对每个可能值 $\ell$，定义

$$
 p_t^\ell=P(L=\ell|\mathcal F_t).
$$

它是有界的 $\mathcal F$ 鞅。若 $P(L=\ell)>0$，还可以在条件概率测度 $P_\ell=P(\cdot|L=\ell)$ 下观察原过程。

**定理 33.5（初始扩大漂移的似然比表示）。** 对每个正概率事件 $\{L=\ell\}$，在 $p_{t-1}^\ell>0$ 的区域有

$$
 a_t=\frac{\mathbb E(\Delta M_t\,p_t^\ell|\mathcal F_{t-1})}
                {p_{t-1}^\ell}
     =\frac{\mathbb E(\Delta M_t\,\Delta p_t^\ell|\mathcal F_{t-1})}
                {p_{t-1}^\ell}
 \quad \text{在 } \{L=\ell\} \text{ 上}.
 \tag{33.3}
$$

对固定 $\ell$，右式又是 $\mathbb E_{P_\ell}(\Delta M_t|\mathcal F_{t-1})$ 的一个版本。分母为零的区域和 $\{L=\ell\}$ 交集在原概率下为零。

**证明。** 对任意有界 $\mathcal F_{t-1}$ 可测的 $B$，由 $\Delta M_t$ 对 $\mathcal F_t$ 可测，

$$
 \mathbb E[B\mathbf1_{\{L=\ell\}}\Delta M_t]
 =\mathbb E[B\Delta M_t p_t^\ell].
$$

再按 $\mathcal F_{t-1}$ 条件化后，分子为括号内的条件期望。由于 $\mathbb E(\mathbf1_{\{L=\ell\}}|\mathcal F_{t-1})=p_{t-1}^\ell$，直接验证右式在对应事件上的积分与原增量相符。分母为零时，事件交集的概率是 $\mathbb E[\mathbf1_{\{p_{t-1}^\ell=0\}}p_{t-1}^\ell]=0$；可以任取条件期望版本。有限 $L$ 的各事件分割整个空间，便给出 $\mathcal G_{t-1}$ 条件期望。第二等号由原 $\mathcal F$ 鞅性质给 $\mathbb E(\Delta M_t|\mathcal F_{t-1})=0$；将上述积分恒等式再除以 $P(L=\ell)$，便得条件概率测度下的表示。

如果 $L$ 独立于终点过滤，$p_t^\ell$ 随时间恒定，漂移项为零。这也与推论 33.3 一致。

## 33.4 一个揭晓未来信息的两步例子

**例题 33.6（奇偶信息与部分漂移）。** 令 $\xi_1,\xi_2$ 是独立等概率正负一变量，$M_t=\sum_{i\le t}\xi_i$，原过滤逐步揭晓增量。若初始信息为 $L=\xi_1\xi_2$，则 $L$ 与每个单独增量独立，第一步条件均值为零。第二步时，已知 $\xi_1,L$，所以 $\xi_2=L\xi_1$ 已确定，第二步漂移是 $a_2=L\xi_1$。新的鞅为 $(0,\xi_1,\xi_1)$。这表明初始信息可以与每一个增量边缘独立，却仍然破坏某些时刻的条件独立，从而破坏浸入性质。

原鞅增量总能量为二，新鞅增量总能量为一，漂移能量为 $\mathbb E a_2^2=1$，正好核对（33.2）。

## 33.5 小结：鞅依赖信息结构

扩大过滤让原鞅仍适应于新信息，却不一定保持条件均值零。浸入性质正等价于终点信息和当前额外信息在原过滤下条件独立；独立额外信息是它的一个充分条件。一般情况下可逐步扣除新的条件漂移，得到唯一的可预测补偿，并用条件概率密度的增量明确计算初始扩大造成的影响。

## 习题

[查看本章题解](SOLUTIONS.md#第三十三章)

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** $M_0=0,M_1=\xi$，$\xi$ 等概率取正负一，原过滤在时刻一揭晓 $\xi$。扩大过滤在时刻零就揭晓 $\xi$。求 $a_1$、新鞅及新旧增量能量。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 两个独立公平正负一增量的随机游走，初始揭晓第二步增量 $\xi_2$。求两步的可预测漂移与补偿后的鞅。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 若扩大过滤的每个 $\mathcal G_t$ 等于 $\mathcal F_t\vee\sigma(L)$，$L$ 与终点过滤独立。证明原来任意可积 $\mathcal F$ 鞅都是扩大过滤的鞅（不只限于有界者）。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 对例题 33.6，在 $L=1$ 的条件概率下，利用（33.3）独立计算第二步的漂移。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 设 $M$ 为平方可积原鞅，若扩大的可预测补偿满足 $\sum_t\mathbb E a_t^2=0$，证明 $M$ 自身仍是扩大过滤的鞅。

</div>
