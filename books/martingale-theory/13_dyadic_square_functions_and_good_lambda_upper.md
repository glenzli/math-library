# 第十三章　平方增量已经很小，途中还能突然偏得很远吗

两条路径最后都回到零，一条在半途只迈过小步，另一条曾连续几次朝同一方向大步走。只看终点不能区分它们，逐步平方相加则能记录各自承担了多少波动。第八章用可预测方差控制第一次越界；在每步只随机决定正负号的二叉鞅里，这份方差预算还恰好等于已经走出的平方增量。本章利用这个事实，在第一次越过较低门槛以后重新开始计账。

## 13.1 正负号还没揭晓，但步幅已经确定

设 $r_1,\ldots,r_N$ 是独立等概率的 $\pm1$，令 $\mathcal F_j$ 记录前 $j$ 个符号。取实振幅 $a_j$ 在 $\mathcal F_{j-1}$ 可测，定义
$$
M_0=0,\qquad M_j=\sum_{i=1}^j a_i r_i,\qquad
S_j=\left(\sum_{i=1}^j a_i^2\right)^{1/2},\qquad
M^*=\max_{0\le j\le N}|M_j|.
$$
振幅可以取决于全部过去，因此鞅差不必彼此独立，但 $d_j=a_jr_j$ 的绝对值在第 $j$ 个符号出现前就确定了。这时 $a_j^2$ 既是当步条件方差，也等于真实差分平方 $d_j^2$；$S_N$ 称为这条路径的平方函数。

**命题 13.1（平方预算下的越界）。** 对 $x,v>0$，
$$
\mathbb P\{\exists j\le N:\ |M_j|\ge x,\ S_j\le v\}
\le 2\exp\!\left(-\frac{x^2}{2v^2}\right).
\tag{13.1}
$$
在任意有限停止时刻 $\tau$ 后，条件于已知的 $\mathcal F_\tau$，同一上界也适用于随后路径的偏离 $M_j-M_\tau$ 与剩余平方预算 $\sqrt{S_j^2-S_\tau^2}$。

**证明。** 因 $\cosh u\le e^{u^2/2}$，对每个实 $\theta$，
$$
Z_j=\exp(\theta M_j-\theta^2 S_j^2/2)
$$
是从 $1$ 出发的非负超鞅：对最后一个符号取条件均值，乘子为 $e^{-\theta^2a_j^2/2}\cosh(\theta a_j)\le1$。用第七章的有限停止论证，在第一次同时满足 $M_j\ge x,S_j\le v$ 时读数（若一直未满足则在终点停），当 $\theta>0$，事件上 $Z_j\ge\exp(\theta x-\theta^2v^2/2)$。期望至多 $1$，取 $\theta=x/v^2$ 给单边上界。对 $-M$ 同理并作并集界。若从 $\tau$ 后计账，可在每个停止历史的条件下将新指数过程初值置为一；未来符号仍然是逐个等概率的，证明逐字适用。

（13.1）里的预算必须在打开事件的一刻成立。如果只知道 $\mathbb E S_N^2$ 很小，不能直接把它代成 $v^2$；少量但很宽的路径可能承担几乎所有越界，见练习 13.5。

## 13.2 已经过了一道门槛，再冲过下一道门槛有多难

**定理 13.2（平方预算控制最大函数的良阈值不等式）。** 若 $\beta>1$ 且 $0<\delta<\beta-1$，则对每个 $\lambda>0$，
$$
\mathbb P(M^*>\beta\lambda,\ S_N\le\delta\lambda)
\le \eta\,\mathbb P(M^*>\lambda),\qquad
\eta=2\exp\!\left(-\frac{(\beta-1-\delta)^2}{2\delta^2}\right).
\tag{13.2}
$$

**证明。** 令 $\tau$ 是首次 $|M_\tau|>\lambda$ 的时刻，未越界时记为无穷。在左侧事件中 $\tau\le N$，且因为 $S_N\le\delta\lambda$，第一次跨门槛时单步绝对值也至多 $\delta\lambda$，所以 $|M_\tau|\le(1+\delta)\lambda$。此事件若还出现 $|M_j|>\beta\lambda$，必发生在 $\tau$ 后，且 $|M_j-M_\tau|>(\beta-1-\delta)\lambda$；剩余使用的平方预算至多 $\delta^2\lambda^2$。对每个满足首次越界并有上述超越量界的停止历史，套用命题 13.1 的条件版本；左侧所附的 $S_N$ 条件只用于说明这个未来事件包含于受到预算约束的事件，而不是提前把 $S_N$ 当成已知量。对历史求和并用 $\mathbb P(\tau\le N)=\mathbb P(M^*>\lambda)$ 即得。

从 (13.2) 先分出另一种可能 $S_N>\delta\lambda$，得到
$$
\mathbb P(M^*>\beta\lambda)\le
\mathbb P(S_N>\delta\lambda)+\eta\,\mathbb P(M^*>\lambda).
$$
乘 $p\lambda^{p-1}$ 在 $\lambda>0$ 上积分，并对两处缩放变量，就有
$$
(\beta^{-p}-\eta)\,\mathbb E(M^*)^p
\le \delta^{-p}\,\mathbb E S_N^p .
\tag{13.3}
$$
固定任何 $p>0$ 和 $\beta>1$，取足够小的 $\delta$ 使 $\eta<\beta^{-p}$，即得 $\|M^*\|_p\le C_p\|S_N\|_p$。$p<1$ 时这里的记号表示矩的 $p$ 次根，不借此使用三角不等式。反方向需要在平方函数先越界后截住下一步；只改变本章公式里的两个名字并不能得到它。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 由 $\frac{d}{du}\log\cosh u=\tanh u$ 证明 $\cosh u\le e^{u^2/2}$。据此重复 (13.1) 的单边优化：给定 $x,v>0$，选择怎样的 $\theta$？

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 取两步鞅，$a_1=1,a_2=\mathbf 1_{\{r_1=1\}}$。列出四条路径的 $M_2,M^*,S_2^2$，比较 $\mathbb E M_2^2,\mathbb E(M^*)^2,\mathbb E S_2^2$。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 在 (13.2) 取 $\beta=2,\delta=1/4$，算出 $\eta$。用 (13.3) 在 $p=4$ 写一个确切的 $\|M^*\|_4/\|S_N\|_4$ 上界（分母非零时）。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 一步的条件对称差分分别以概率 $1/4$ 取 $-2,-1,1,2$。为什么其平方不一定在前一时刻已知？更一般地，若条件分布关于零对称，验证用**实际**的 $d_j^2$ 代替 $a_j^2$ 后，指数过程仍是超鞅。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 在 $N=5$ 步中取前四个振幅全为零，只有前四个符号都等于 $1$ 时，第五个振幅才为 $4$。计算 $\mathbb E S_5^2$ 和 $\mathbb P(M^*\ge4)$，说明将 $\mathbb E S_N^2$ 直接代成 (13.1) 的逐路径预算为什么错误。

</div>
