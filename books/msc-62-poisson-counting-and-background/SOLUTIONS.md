# 习题解答

## 第一章

<div data-mb-solution="poisson-background-01-short-window-tail-answer" data-mb-for="poisson-background-01-short-window-tail">

**练习 1.1 解。** $T=5$，纯背景的条件成功概率为 $2/(2+6)=1/4$。上尾由计数 3、4、5 三项相加，得
$$
P_5(3)=\frac{\binom53 3^2+\binom54 3+\binom55}{4^5}
=\frac{106}{1024}=\frac{53}{512}.
$$
相减估计为 $3/2-2/6=7/6$。方差估计为 $3/2^2+2/6^2=3/4+1/18=29/36$。

</div>

<div data-mb-solution="poisson-background-01-zero-background-power-answer" data-mb-for="poisson-background-01-zero-background-power">

**练习 1.2 解。** 若 $b=s=0$，则 $N=M=0$，上尾为一，所以规则以概率一不拒绝。若 $b=0$ 且 $s>0$，则 $M=0$，$N=T\sim\operatorname{Pois}(s)$。纯背景参照在给定总数 $t$ 后使用 $\operatorname{Bin}(t,1/2)$，故观察到所有 $t$ 个计数都在信号窗口时，上尾为 $(1/2)^t$。它至多为 $1/8$ 当且仅当 $t\ge3$，所以真实信号率为 $s$ 时的拒绝概率是
$$
\mathbb P(\operatorname{Pois}(s)\ge3)
=1-e^{-s}\left(1+s+\frac{s^2}{2}\right).
$$

</div>

<div data-mb-solution="poisson-background-01-discrete-cutoff-answer" data-mb-for="poisson-background-01-discrete-cutoff">

**练习 1.3 解。** 条件分布是 $\operatorname{Bin}(2,1/3)$，三个点的质量依次为 $4/9,4/9,1/9$。因此从 $N=0,1,2$ 开始的上尾依次为 $1,5/9,1/9$。在 $1/5$ 水平下，非随机检验只在 $N=2$ 时拒绝，实际条件水平为 $1/9$。

若希望恰达 $1/5$，可仍在 $N=2$ 时总拒绝，在 $N=0$ 时不拒绝，只在 $N=1$ 时另用独立抽签。要求抽中的概率 $\gamma$ 满足 $1/9+\gamma(4/9)=1/5$，得 $\gamma=1/5$。这个做法在给定这一总数时使用完了允许的拒绝概率。

</div>

<div data-mb-solution="poisson-background-01-negative-estimate-answer" data-mb-for="poisson-background-01-negative-estimate">

**练习 1.4 解。** 两个计数的均值分别为 $3$ 和 $4$，因此 $\widehat s=N-M/2$ 的方差为 $3+4/4=4$。在事件 $\{N=0,M>0\}$ 上，$\widehat s<0$。该事件由独立性有概率 $e^{-3}(1-e^{-4})>0$。截到零后的估计为 $\max(\widehat s,0)=\widehat s+\max(-\widehat s,0)$，新增项非负且有正概率严格为正，所以期望严格大于原来的 $s=1$。

固定总曝光为 3，应用第一章的 Cauchy–Schwarz 界，最小方差为 $(\sqrt3+\sqrt2)^2/3=(5+2\sqrt6)/3$。达到它的曝光比为 $e:f=\sqrt3:\sqrt2$，即将总量 3 按这个比例分给两个窗口。

</div>

<div data-mb-solution="poisson-background-01-shared-background-answer" data-mb-for="poisson-background-01-shared-background">

**练习 1.5 解。** 误用的参照为 $\operatorname{Bin}(3,1/2)$，最大计数 $N=3$ 的上尾为 $1/8$，而 $N=2$ 的上尾为 $1/2$，所以规则恰在 $N=3$ 时拒绝。实际两个窗口的独立 Poisson 均值为 $3b$ 和 $b$，给定总数 3，信号窗口计数服从 $\operatorname{Bin}(3,3/4)$。实际条件拒绝率于是为 $(3/4)^3=27/64$，超过 $1/8$。失效的是两个窗口共享同一个每单位曝光背景率的假设。

</div>

## 第二章

<div data-mb-solution="poisson-background-02-polynomial-answer" data-mb-for="poisson-background-02-polynomial">

**练习 2.1 解。** 两层的纯背景概率为 $p_1=1/4,p_2=2/3$。条件独立的计数和有生成多项式
$$
\left(\frac{3+z}{4}\right)^2\left(\frac{1+2z}{3}\right)
=\frac{(9+6z+z^2)(1+2z)}{48}
=\frac{9+24z+13z^2+2z^3}{48}.
$$
因此 $S=0,1,2,3$ 的质量依次为 $9/48,24/48,13/48,2/48$，上尾 $\mathbb P(S\ge2\mid \mathbf T=(2,1))$ 为 $(13+2)/48=5/16$。

</div>

<div data-mb-solution="poisson-background-02-equal-exposure-ratios-answer" data-mb-for="poisson-background-02-equal-exposure-ratios">

**练习 2.2 解。** 纯背景时，两轮的条件成功概率分别为 $1/(1+2)=1/3$、$3/(3+6)=1/3$，和各自的背景率无关。给定发生的总数 $(2,3)$，多项式是相同因子 $(2/3+z/3)$ 的 $2+3=5$ 次幂。所以 $S$ 在这个条件层服从 $\operatorname{Bin}(5,1/3)$，其上尾为
$$
1-\left(\tfrac23\right)^5-5\left(\tfrac13\right)\left(\tfrac23\right)^4
=1-\frac{32+80}{243}
=\frac{131}{243}.
$$

</div>

<div data-mb-solution="poisson-background-02-pooled-unconditional-answer" data-mb-for="poisson-background-02-pooled-unconditional">

**练习 2.3 解。** 对 $B\sim\operatorname{Bin}(t,1/2)$，若 $t=2r$，对称性给出 $\mathbb P(B\ge r)=(1+\mathbb P(B=r))/2>1/2$，而 $\mathbb P(B\ge r+1)=(1-\mathbb P(B=r))/2<1/2$。若 $t=2r+1$，则 $\mathbb P(B\ge r+1)=1/2$，放宽为 $\mathbb P(B\ge r)$ 就严格大于 $1/2$。所以观测到的 $N$ 上尾至多为 $1/2$ 当且仅当 $N>t/2$，也即 $N>M$。当 $t=0$ 时，$N=M=0$ 且上尾为一，结论仍成立。

真实纯背景下，第 1 层恒为零，第 2 层给出独立的 $N\sim\operatorname{Pois}(3\cdot4)$ 和 $M\sim\operatorname{Pois}(1\cdot4)$。令 $D=N-M$，则均值为 $8$，方差为 $16$。由切比雪夫不等式，
$$
\mathbb P(D\le0)\le \mathbb P(|D-8|\ge8)\le16/64=1/4.
$$
于是无条件误拒概率 $\mathbb P(D>0)$ 至少为 $3/4$，超过声称的 $1/2$ 水平。

</div>

<div data-mb-solution="poisson-background-02-invert-ratio-answer" data-mb-for="poisson-background-02-invert-ratio">

**练习 2.4 解。** 两个总数都是一，所以观察到 $S=2$ 只对应两次均成功。给定候选参数 $\eta$，两个条件概率为 $(1+\eta)/(4+\eta)$ 和 $3(1+\eta)/(4+3\eta)$。由层间条件独立性，上尾就是
$$
H_{(1,1),\eta}(2)=\frac{3(1+\eta)^2}{(4+\eta)(4+3\eta)}.
$$
在 $\eta=0$ 时它为 $3/16<12/35$。在 $\eta=1$ 时，分子为 12，分母为 $5\cdot7=35$，恰好等于 $\alpha$。由定理 2.4 的严格单调性，$\eta=1$ 是唯一根，所得闭区间为 $[1,\infty)$。

</div>

<div data-mb-solution="poisson-background-02-stratified-power-answer" data-mb-for="poisson-background-02-stratified-power">

**练习 2.5 解。** 在纯背景条件分布下，三个可能的总信号计数 $0,1,2$ 的上尾分别为 $1,13/16,3/16$。只有 $3/16\le1/4$，因此拒绝集合为 $\{S=2\}$。在任何共同速率比 $\theta$ 下，条件拒绝概率为两个成功概率的乘积，
$$
\frac{3(1+\theta)^2}{(4+\theta)(4+3\theta)}.
$$
代入 $\theta=1$ 得 $12/35$，代入 $\theta=3$ 得 $48/91$。后者更大，因为两个层内成功概率均随真实速率比严格上升。

</div>
