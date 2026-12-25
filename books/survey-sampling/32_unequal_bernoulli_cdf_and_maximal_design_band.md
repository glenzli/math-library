# 第三十二章　单位以不同概率入样时，整条分布怎样估

有些单位更容易进入调查。如果把所有入样读数当成同等可能被抽到，经验分布会偏向高入样率单位。对每个阈值都可以用倒概率加权修正。进一步，如果抽样设计让各单位独立入样，顺着总体的数值从小到大扫过阈值，误差是一条有独立增量的部分和；因而不必为每一个可能的阈值单独加一份误差概率。

## 32.1 等待被抽到的是固定总体，而非新抽的随机读数

设有限总体 $i=1,\ldots,N$ 的数值 $y_i$ 都固定，估计量的随机性只来自设计。抽样指示 $I_i$ 独立，$\mathbb P(I_i=1)=\pi_i$，其中 $0<\pi_i\le1$、由设计设定。只观察入样单位的 $y_i$。目标为
$$
 F_N(t)=\frac1N\sum_{i=1}^N\mathbf1_{\{y_i\le t\}},\qquad
 \widehat F_{\rm HT}(t)=\frac1N\sum_{i=1}^N\frac{I_i}{\pi_i}\mathbf1_{\{y_i\le t\}} .
 \tag{32.1}
$$
后者将[第一章](01_introduction_to_survey_sampling.md)的总量估计用在阈值指示数上。它对每个固定 $t$ 无偏、关于 $t$ 非减，但终端值 $\widehat D=N^{-1}\sum_i I_i/\pi_i$ 是随机量，不必正好等于一。

**命题 32.1（不同阈值共享同一批计数误差）。** 令 $W_i=I_i/\pi_i-1$。对任意 $s,t$，
$$
 \operatorname{Cov}\bigl(\widehat F_{\rm HT}(s),\widehat F_{\rm HT}(t)\bigr)
 =\frac1{N^2}\sum_{i:y_i\le\min(s,t)}\frac{1-\pi_i}{\pi_i}.
 \tag{32.2}
$$
在分子求和中仅保留入样单位，再把 $(1-\pi_i)/\pi_i$ 替换为 $I_i(1-\pi_i)/\pi_i^2$，得到协方差的无偏估计。

**证明。** $\mathbb EI_i=\pi_i$，故 $\mathbb E W_i=0$ 且 $\operatorname{Var}(W_i)=(1-\pi_i)/\pi_i$。阈值误差是 $N^{-1}\sum_{i:y_i\le t}W_i$。由独立性，两个不同单位之间的协方差消失，同一个单位只有在两个阈值中都出现才贡献，得（32.2）。对每个贡献乘 $I_i/\pi_i$ 均不改变期望，给出无偏估计。实作时未入样单位的项直接置零，无需先知道其 $y_i$。

## 32.2 对所有阈值一次控制，不按阈值数付代价

按固定总体数值升序排列单位，重复值由任意预定规则打破并列。对某阈值 $t$，$y_i\le t$ 的单位是这份排序的完整前缀；遇到并列整组进入。这个排序只用于论证，不需要从调查数据重建。置
$$
 V=\sum_i\frac{1-\pi_i}{\pi_i},
 \qquad b=\max_i\frac1{\pi_i}.
$$

**定理 32.2（不等概率独立入样的同时分布带）。** 若 $V>0$，则对任意 $x>0$，
$$
 \mathbb P\left(N\sup_t|\widehat F_{\rm HT}(t)-F_N(t)|\ge x\right)
 \le 2\exp\left(-\frac{x^2}{2(V+bx/3)}\right).
 \tag{32.3}
$$
特别地，对 $0<\delta<1$，取
$$
 r_\delta=\frac{\sqrt{2V\log(2/\delta)}+(2b/3)\log(2/\delta)}{N},
 \tag{32.4}
$$
则 $\widehat F_{\rm HT}(t)\pm r_\delta$ 与 $[0,1]$ 取交，给所有阈值的同时带，至少以 $1-\delta$ 覆盖。若 $V=0$，所有单位必入样，误差为零。

**证明。** 对 $\lambda\in(0,3/b)$，用 $|W_i|\le b$ 及 Taylor 展开。对每个 $j\ge2$，$\mathbb E|W_i|^j\le b^{j-2}\mathbb E W_i^2$，且 $j!\ge2\cdot3^{j-2}$。因此
$$
 \mathbb E e^{\lambda W_i}
 \le 1+\frac{\lambda^2\mathbb EW_i^2}{2(1-\lambda b/3)}
 \le \exp\!\left(\frac{\lambda^2\mathbb EW_i^2}{2(1-\lambda b/3)}\right).
$$
固定排序下记 $S_k$ 为头 $k$ 个 $W_i$ 的和、$V_k$ 为相应方差和。独立性使
$$
 \exp\left(\lambda S_k-\frac{\lambda^2 V_k}{2(1-\lambda b/3)}\right)
$$
是初值一的非负超鞅。若任一前缀和达到 $x$，则它在第一次到达时至少为 $\exp(\lambda x-\lambda^2V/[2(1-\lambda b/3)])$。对第一次到达与终点 $N$ 的较早者取期望，由有界停止及其余部分非负，得到单边尾界；取 $\lambda=x/(V+bx/3)$，其指数为 $-x^2/[2(V+bx/3)]$。对 $-W_i$ 用同一推导，并取并集，给（32.3）。代入 $x=\sqrt{2V\log(2/\delta)}+(2b/3)\log(2/\delta)$，有 $x^2\ge2\log(2/\delta)(V+bx/3)$，得（32.4）。

这条带不按总体中互异数值的个数叠加误差水平。但是很小的 $\pi_i$ 会同时拉大 $b$ 和 $V$，从而使带变宽；设计上极难抽到的单位，不能用阈值排序本身消除其影响。定理也没有把独立 Bernoulli 指示替换成固定样本量的抽样指示，那时用于超鞅的独立增量需重新处理。

## 32.3 归一化后的曲线和设计无偏性要分开

若 $\widehat D>0$，可把（32.1）归一为 Hájek 调查分布函数
$$
 \widehat F_{\rm H}(t)=\widehat F_{\rm HT}(t)/\widehat D.
$$
它在每份非空样本上都有正确的终端值一，能直接读出加权分位数。若没有单位入样，可以把已规定的默认曲线报告为不可用，不能将其视为观测证据。

**推论 32.3（归一化的确定性误差传递）。** 若 $\|\widehat F_{\rm HT}-F_N\|_\infty\le r<1$，则样本非空，并且
$$
 \|\widehat F_{\rm H}-F_N\|_\infty\le\frac{2r}{1-r}.
 \tag{32.5}
$$

**证明。** 让 $t$ 趋向无穷，由 $F_N(\infty)=1$ 得 $|\widehat D-1|\le r$，所以 $\widehat D\ge1-r>0$。将分子之差写成 $\widehat F_{\rm HT}(t)-F_N(t)-F_N(t)(\widehat D-1)$；用 $0\le F_N(t)\le1$，其绝对值至多 $2r$。除以 $\widehat D$ 即得结论。

式（32.5）不意味着新曲线在任一阈值上也无偏。取 $N=2,y_1<y_2,\pi_1=1,\pi_2=1/2$，在 $y_1$ 处 $\widehat F_{\rm HT}$ 恒等于 $1/2$。归一化后，若第二个单位未入样，值为 1；若入样，权重为 2，值变为 $1/3$。所以归一后平均为 $2/3$，高于真实值 $1/2$。这是真正的随机除法效应，与保证终端概率和为一并不矛盾。

若要读出分位数，可用同时带反演：在给定分位等级 $u$ 时，用上带首次达到 $u$ 的位置作为下界，用下带首次达到 $u$ 的位置作为上界；无达到时按广义逆的无限端点处理（参见[第三十一章](31_without_replacement_uniform_cdf_bands_and_quantile_inversion.md)）。下一章回到每层样本数固定的设计，在一个预设阈值上，用超几何分布直接算比一般误差界更细的置信范围。

## 习题

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 四个总体单位的值是 $1,2,3,4$，入样率为 $(1/2,1/4,1,1/2)$，此次读到单位 $1,3,4$。求 $t=3$ 时的两种分布估计及 $\widehat D$。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 对上一题的设计，求阈值 $2$ 与 $4$ 的 HT 分布估计的协方差。若这次样本如上一题，写出该协方差的无偏估计的实现值。

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 设 $N=100$，各 $\pi_i=1/2$，取 $\delta=0.05$。算 $V,b,r_\delta$，并说明即使总体值全部不同，也无需另乘 100 个阈值。

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 另有一个设计已验证 $\|\widehat F_{\rm HT}-F_N\|_\infty\le0.1$。用（32.5）给归一后的一致误差界。说明这一保证为何不能用于 $\widehat D=0$ 的样本。

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 对 $N=2,\pi_1=1,\pi_2=1/2$，将 $y_1<y_2$ 换成 $y_2<y_1$。在较小的值处算归一后分布估计的期望，判断偏差的方向是否与正文例子相同。

</div>
