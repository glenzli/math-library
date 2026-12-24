# 第四十章　消去一对出生时刻不同的基元，误差可以控制到多大

上一章证明，同时间的边界主元可以精确消元。现在允许主元的高低两个基元在不同时刻进入滤过，而且不满足精确分块条件。这时直接保留其余坐标的原时间可能使边界不再合法。我们通过真正的像子链复形的继承滤过作修正，并从链同伦的时间移动量建立严格的持久条带误差控制。

## 40.1 直接删坐标为何会破坏子链滤过

设 (39.1) 的链收缩中 $\ell(\alpha)=a,\ell(\beta)=b$、$b-a=\delta>0$。举例给两个低次基元 $\alpha,z$ 出生于 $0,2$，两个高次基元 $e,\beta$ 出生于 $1,2$，边界

$$
\partial e=\alpha,\qquad
\partial\beta=\alpha+z.
$$

取主元 $(\alpha,\beta)$，由[上一章](39_elementary_filtered_chain_cancellation_and_zero_gap.md)得 $\partial_R e=-z$。若仍给剩余基元 $e,z$ 原出生时间 $1,2$，在时间一就有一个 $e$，但其边界 $z$ 尚未出现，故这些时间不再定义滤过子链复形。

解决的方法是以实际链子空间 $K=\operatorname{im}P$ 为约化复形，给它真实诱导滤过

$$
K_t=K\cap C_t.
\tag{40.1}
$$

在此例，$K$ 由 $z$ 和 $Pe=e-\beta$ 张成，所以二者恰都在时间二出现，约化边界为 $\partial(e-\beta)=-z$，滤过兼容。一般情况下不但要检查每个基向量的真实时间，还要注意某些晚分量可能在组合中相消。

具体说，在从原基删去 $\alpha,\beta$ 后得到的坐标空间 $R$ 中，映射 $j$ 为

$$
j(w)=w-c^{-1}[\alpha](\partial w)\beta .
$$

若 $t<b$，一个只使用早于或等于 $t$ 的剩余坐标组合 $w$ 在 $K_t$ 中出现，当且仅当 $[\alpha](\partial w)=0$，因为这恰是其晚出的 $\beta$ 分量不出现的条件。若 $t\ge b$，则无需这额外约束。故 $K_t$ 可以用线性空间交（或一条核条件）计算，而不能一概把每个 $Pe$ 单独延迟到其实际时间：组合可能更早属于 $K_t$。

## 40.2 不对称的时间移动给出受控链同伦

同伦 $h$ 只有 $h(\alpha)=c^{-1}\beta$ 非零，因此对所有 $t$，

$$
h(C_t)\subset C_{t+\delta}.
$$

原 $\partial$ 不增加时间，于是由 (39.1)，$P(C_t)\subset C_{t+\delta}\cap K=K_{t+\delta}$。另一方面包含映射 $i:K_t\hookrightarrow C_t$ 完全不增加时间，且 $Pi=I_K$，$iP$ 与恒等的链同伦只增加至多 $\delta$ 的时间。

对每个同调次数，写 $V_t=H_p(C_t)$、$W_t=H_p(K_t)$。记原滤过增大时的同调结构映射为 $V_{s\to t},W_{s\to t}$。有自然族链映射诱导

$$
P_t:V_t\to W_{t+\delta},\qquad
i_t:W_t\to V_t.
$$

它们满足

$$
i_{t+\delta}P_t=V_{t\to t+\delta},
\qquad
P_t i_t=W_{t\to t+\delta}
\quad\text{（第二式定义域为 }W_t\text{）}.
\tag{40.2}
$$

第一式由 $h:C_t\to C_{t+\delta}$ 给出的链同伦（$\partial$ 保持各层），第二式由 $Pi=I_K$。自然性来自所有映射都源于固定线性算子及结构包含。式 (40.2) 是一份非对称的受控同伦：约化投影需要时间 $\delta$，提升却不需时间移动。

如果严格使用原时间作为公共坐标轴，把 $i_t$ 复合 $V_{t\to t+\delta}$ 即得到普通 $\delta$-交错（两方向都允许移动 $\delta$，复合为 $2\delta$ 的结构映射）。由[第 6 章的有限持久模等距定理](06_finite_persistence_isometry_and_induced_matching.md)，每一同调次数的瓶颈距离满足

$$
\boxed{
d_B(\operatorname{Bar}V,\operatorname{Bar}W)\le\delta .
}
\tag{40.3}
$$

这个保证并不是把原高低主元附着的区间直接丢弃；若主元不满足上一章的条件，哪根条带变化仍需检查。

## 40.3 允许约化时钟前移半步，可将保证减半

如果我们允许约化复形整体采用提前半个间隔的时钟，令

$$
\widetilde K_t=K_{t+\delta/2},\qquad
\widetilde W_t=H_p(\widetilde K_t).
$$

取 $\varepsilon=\delta/2$。于是 (40.2) 中的投影现在为

$$
V_t\longrightarrow \widetilde W_{t+\varepsilon}
=W_{t+\delta},
$$

而包含为

$$
\widetilde W_t=W_{t+\varepsilon}\longrightarrow
V_{t+\varepsilon}.
$$

两份复合分别成为各自 $2\varepsilon$ 的结构映射：第一份由 (40.2) 的链同伦，第二份由 $Pi=I_K$。因此这是一个标准 $\varepsilon$-交错，得到

$$
\boxed{
d_B(\operatorname{Bar}V,\operatorname{Bar}\widetilde W)
\le\frac{\delta}{2}.
}
\tag{40.4}
$$

该结论有意改变了约化滤过的绝对时间标签：$\widetilde W$ 的全部有限端点（也包括无限条带的出生）相对于 $W$ 均提前 $\delta/2$。不能把 (40.4) 直接写成原时钟下 (40.3) 的一半。

事实上，这两种保证分别都能达到。令低次基元 $\alpha,z$ 出生于 $0,\delta$，高次仅有 $\beta$ 出生于 $\delta$，$\partial\beta=\alpha+z$。原持久同调只有一条无限条带 $[0,\infty)$（在时间 $\delta$ 后 $[\alpha]=-[z]$，仍不为零）；取主元 $(\alpha,\beta)$ 后 $K$ 是由 $z$ 张成的零微分子空间，其条带 $[\delta,\infty)$。两条无限条带必须彼此配对，所以真实瓶颈距离等于 $\delta$；前移半步后只剩 $[\delta/2,\infty)$，距离恰为 $\delta/2$。这个例子说明两个上界的区别不是技术估计松紧所致。

## 40.4 多次约化的累计误差

如果依次作若干次主元约化，各次均采用其继承滤过并重新选取适应这份滤过的齐次基，在第 $j$ 次主元上得到时差 $\delta_j\ge0$。设最终约化复形为 $K^{(r)}$，则通过 (40.3) 的三角不等式，每一同调次数都有

$$
d_B(\operatorname{Bar}C,\operatorname{Bar}K^{(r)})
\le\sum_{j=1}^r\delta_j .
\tag{40.5}
$$

若发布时允许统一将最终时间轴提前 $\frac12\sum_j\delta_j$，则上界改善为 $\frac12\sum_j\delta_j$：每一次先用 (40.4)，然后把前一步已经累积的时间偏移同时施加到这一对条形码上，瓶颈距离在同时平移后不变。对这串已前移的条形码用三角不等式即可。

这个累计界是安全的最坏情形保证，实际误差可能远小于总和（例如一些被删条带的影响彼此独立）。如果必须保证原时钟精度，用 (40.5) 作为消元预算；如果只要求形状上的持久结构并且愿意接受全局时间原点校正，可以使用 (40.4) 的思路。两种算法都要检查真正继承的滤过，不能从被删除主元的时间差单独猜测剩余坐标的出生时间。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 对第 40.1 节的例子求 $P\alpha,Pe,Pz,P\beta$，说明为何给剩余坐标原出生时间不合法；计算原复形及继承滤过约化复形的条形码。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 低次仅有 $\alpha$ 时间零，高次 $e,f$ 时间一、$\beta$ 时间二，且 $\partial e=\partial f=\partial\beta=\alpha$。消去 $(\alpha,\beta)$ 后求 $K_t$ 在 $t<1,1\le t<2,t\ge2$ 的维数。说明仅延迟各个 $Pe,Pf$ 的单独出生时间为何错误。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 令 $\alpha,z,\beta$ 的出生时间为 $1,4,4$，边界 $\partial\beta=\alpha+z$。用这个例子独立计算 (40.3)、(40.4) 的瓶颈距离，检查上界是否达到。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 若原复形只含 $\partial\beta=\alpha$ 这一对生成元，出生、死亡时刻分别为 $a$ 和 $b$（$a<b$），删除后其约化复形为零，求实际瓶颈距离。和上一题比较，说明原时钟的最坏保证并不等于每次实际误差。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 若四次约化时差依次为 $0,1,2,3$，给出最终原时钟保证及整体前移最优保证（按本章方法）。若允许最大瓶颈误差二、但绝不允许改动时间轴，最多可以无附加分析地实施哪一个连续前缀？

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
