# 习题解答

## 第一章　对有限编辑不变的事件

<div data-mb-solution="zero-one-01-01-answer" data-mb-for="zero-one-01-01">

**解 1.1。** 在全零序列中改变第一项为一，会使前两项由相等变为不等，也会使“至少有一项等于一”从不发生变为发生。因此前两个事件都不属于尾 $\sigma$-代数。对第三个事件，改变有限个坐标只能改变有限项一的存在情况，无从把无限个一变成有限个，也无从把有限个变成无限个。它还是可测事件

$$
\bigcup_{m\ge1}\bigcap_{n\ge m}\{X_n=0\}.
$$

所以由引理 1.1，它是尾事件。也可以把并集的起点推到任意给定的序号之后，直接看到它可用每个后缀表达。

</div>

<div data-mb-solution="zero-one-01-02-answer" data-mb-for="zero-one-01-02">

**解 1.2。** 前 $N$ 次都没有成功的概率由独立性给出

$$
\prod_{n=1}^N\left(1-\frac1{(n+1)^2}\right)
=\prod_{n=1}^N\frac n{n+1}\prod_{n=1}^N\frac{n+2}{n+1}
=\frac{N+2}{2(N+1)}.
$$

让 $N$ 趋于无穷，事件递减到永不成功，故其概率为 $1/2$。另一方面，$\sum_{n\ge1}\mathbb P(X_n=1)=\sum_{n\ge1}(n+1)^{-2}$ 收敛，由第一 Borel–Cantelli 引理，成功次数几乎必然有限。“成功有限次”是尾事件，前缀任意编辑都保持它；“从未成功”可被任一个早期成功改变，因而不受尾部零一律的取值约束。

</div>

<div data-mb-solution="zero-one-01-03-answer" data-mb-for="zero-one-01-03">

**解 1.3。** 改写任意有限个读数会使此后所有足够长的部分和增加同一个有限常数 $D$。因此改变后的比值与原比值相差 $D/a_n\to0$。上下极限保持原值，这个结论也适用于扩展实数的上下极限。它们是可测函数，因为每个都是先取尾部的上确界或下确界，再取可数极限。由引理 1.1，两个随机量的有理下水平事件都是尾事件；用推论 1.4，各得到一个几乎必然的常数值。题中的确定性序列满足 $S_n=n(n+1)/2$，所以 $S_n/n^2\to1/2$，两个常数都是 $1/2$。

</div>

<div data-mb-solution="zero-one-01-04-answer" data-mb-for="zero-one-01-04">

**解 1.4。** 令 $U_m=\sum_{n=1}^m2^{-n}X_n$，并取 $B_m=\{U_m>1/3\}$。尾项介于零和 $2^{-m}$，所以 $B_m\subseteq A$。在 $A\setminus B_m$ 上，必须有 $U_m\le1/3<U_m+2^{-m}$。$U_m$ 均匀取 $k2^{-m}$（$0\le k<2^m$），因为前 $m$ 位的每种取法等可能且给出不同的二进整数。门槛 $1/3$ 落在唯一一个这样的相邻格点间，所以只有一个 $k$ 可能出现误判，概率上界为 $2^{-m}$。

全零序列给出 $U=0$，只把第一位改成一就给出 $U=1/2$。这两条序列只在第一位不同，却分别不属于和属于 $A$，故 $A$ 不是尾事件。

</div>

<div data-mb-solution="zero-one-01-05-answer" data-mb-for="zero-one-01-05">

**解 1.5。** 由几乎必然有界，题设的 $b$ 是有限实数。若有理数 $q>b$，则存在一个小于 $q$ 的阈值已经使 $\mathbb P(X_1\le t)=1$，所以 $\mathbb P(X_n>q)=0$ 对每个 $n$ 成立。对可数多个 $n$ 取并，几乎必然没有一项越过这个 $q$。若有理数 $q<b$，则 $\mathbb P(X_1>q)>0$。事件 $\{X_n>q\}$ 相互独立，且概率都是同一个正数，总和无穷，故由第二 Borel–Cantelli 引理，它们几乎必然发生无穷多次。对两边所有有理阈值取可数交，即同时得到 $\limsup_n X_n\le b$ 与 $\limsup_n X_n\ge b$。

</div>

## 第二章　对有限置换不变的事件

<div data-mb-solution="zero-one-02-01-answer" data-mb-for="zero-one-02-01">

**解 2.1。** 有限置换只动前某个 $m$ 项。对 $n\ge m$，这 $n$ 项组成的多重集合保持不变，因此部分和逐个相同。改动有限早期时刻的部分和不能改变发生无穷多次的判断，所以 $A$ 对有限置换不变。

序列 $(1,-1,1,-1,\ldots)$ 的偶数阶部分和都等于零。把第一项从 $1$ 改为 $-1$，其后的每个部分和都减少二，奇数阶为 $-1$、偶数阶为 $-2$，所以从未取零。由于仅修改了第一项，$A$ 未通过引理 1.1 的尾部判据。

</div>

<div data-mb-solution="zero-one-02-02-answer" data-mb-for="zero-one-02-02">

**解 2.2。** 置 $B'=\pi^{-1}(B)$。同分布使 $\mathbb P(B')=\mathbb P(B)$ 且 $\mathbb P(\pi^{-1}(A)\triangle B')=\mathbb P(A\triangle B)$，因此

$$
\mathbb P(A\triangle B')\le\delta+\varepsilon,\qquad
\mathbb P\bigl(A\triangle(B\cap B')\bigr)\le\delta+2\varepsilon.
$$

原窗口和后继窗口独立，故 $\mathbb P(B\cap B')=\mathbb P(B)^2$。又有 $|\mathbb P(B)-p|\le\varepsilon$，因而 $|\mathbb P(B)^2-p^2|\le2\varepsilon$。相加得到 $p(1-p)\le4\varepsilon+\delta$。若 $A$ 对置换几乎处处不变，则 $\delta=0$，任意细化逼近可迫使左端为零。

</div>

<div data-mb-solution="zero-one-02-03-answer" data-mb-for="zero-one-02-03">

**解 2.3。** 后面的读数都为零，恰有一个一的概率为

$$
\tfrac14(1-\tfrac34)+(1-\tfrac14)\tfrac34
=\tfrac1{16}+\tfrac9{16}=\tfrac58.
$$

任意有限换位不改变一的总数，故事件置换不变。但 $\{X_1=1,X_2=0\}$ 的概率为 $1/16$，交换前两项后对应的 $\{X_1=0,X_2=1\}$ 的概率为 $9/16$。所以联合律在这一置换下已改变。

</div>

<div data-mb-solution="zero-one-02-04-answer" data-mb-for="zero-one-02-04">

**解 2.4。** 给定 $\Theta$，序列的任意有限坐标分布是共同 Bernoulli 参数的乘积，重排不改变。对两个 $\Theta$ 取值平均后，置换不变性仍成立。任一单项成功的边际概率为 $(1/4+3/4)/2=1/2$。但头两项都成功的概率是

$$
\tfrac12(1/4)^2+\tfrac12(3/4)^2=\tfrac5{16},
$$

不等于独立时的 $1/4$。给定任一个 $\Theta$，强大数律让样本均值几乎必然收敛到该参数。因此样本均值收敛且极限大于 $1/2$ 的概率等于 $\mathbb P(\Theta=3/4)=1/2$。修改有限项后，充分大 $n$ 的样本均值与原值相差 $D/n$，其中 $D$ 是这次编辑决定的有限实数。因此极限的存在性和值均保持，该可测事件是尾事件。这里的读数共享同一个 $\Theta$。

</div>

<div data-mb-solution="zero-one-02-05-answer" data-mb-for="zero-one-02-05">

**解 2.5。** 这些增量的均值为零、方差为一。中心极限定理给 $S_n/\sqrt n$ 依分布趋于标准正态。固定 $b$ 时，$b/\sqrt n\to0$；可先用两个分别位于零的两侧的固定阈值夹住它，再用标准正态分布在零的连续性得到 $\mathbb P(S_n>b)\to1/2$。[《概率论与数理统计》第 52 章](https://github.com/glenzli/math-library/blob/c6a2c1aed2c8bf5097b044be455a2c4dc91a7abb/books/probability-and-statistics/52_vector_limits_and_delta_method.md)

对任意 $m$，并集 $\bigcup_{n\ge m}\{S_n>b\}$ 的概率至少是各单项概率的上确界，所以至少为 $1/2$。让 $m\to\infty$，这些并集递减到无穷多次越过 $b$ 的事件，概率仍至少为 $1/2$。部分和在任何有限置换后的充分晚时刻不变，所以该事件在定理 2.1 下概率只能为零或一，实际等于一。对所有正整数 $b$ 取可数交，得到 $\limsup S_n=+\infty$ 几乎必然。把增量换成 $-X_i$，其联合律不变，同样得到 $\liminf S_n=-\infty$ 几乎必然。

</div>
