# 第十二章　训练后挑出一批模型，要为偏离先验付多少代价

有时不必从一张模型清单里硬挑一个赢家，可以把预测权重分给多条规则。训练数据仍然参与了分配，因此不能把训练误差当成新数据上的表现；但把整张清单的大小一律当成复杂度也可能很浪费。若学出的权重几乎没离开事前分配的权重，用数据做出的选择就比专挑一个原先很少考虑的模型温和。本章用相对熵记录这次改权的代价，并说明为什么一个先按事前权重算好的随机界，能同时管住看完数据才选出的所有权重。

## 12.1 两种抽样，不要混在一起

令 $\mathcal H$ 为有限或可数的预设规则集合，$Z_1,\ldots,Z_n$ 独立同分布。对每个 $h$，损失 $\ell(h,Z)\in[0,1]$，风险 $L(h)=\mathbb E\ell(h,Z)$，训练风险 $\widehat L(h)=n^{-1}\sum_i\ell(h,Z_i)$。事前固定一个概率 $\pi$，称为先验；训练后可选任意分布 $Q$，称为后验权重，**不必**从贝叶斯似然得到。随机预测器从 $Q$ 取一条规则预测，因此对应的风险为
$$
L(Q)=\sum_hQ(h)L(h),\qquad
\widehat L(Q)=\sum_hQ(h)\widehat L(h).
$$
这里依概率控制的是训练样本的抽取；上述两个量则已把从 $Q$ 选规则的随机性平均掉。相对熵为 $D(Q\Vert\pi)=\sum_hQ(h)\log(Q(h)/\pi(h))$；若 $Q$ 给先验质量为零的规则分配正质量，记为无穷。

**引理 12.1（改权不等式）。** 对有界实函数 $f$，
$$
\mathbb E_Q f\le D(Q\Vert\pi)+\log\mathbb E_\pi e^f.
\tag{12.1}
$$
若 $f\ge0$ 且右边有限，同一结论也成立。

**证明。** 优先考虑 $D(Q\Vert\pi)<\infty$，写 $\pi_f(h)=\pi(h)e^{f(h)}/\mathbb E_\pi e^f$。计算 $D(Q\Vert\pi_f)=D(Q\Vert\pi)-\mathbb E_Q f+\log\mathbb E_\pi e^f\ge0$，给出所求；相对熵非负由 Jensen 不等式或 $\log x\le x-1$ 得到。若 $f\ge0$ 但无界，先对 $f\wedge M$ 使用该式，再令 $M\to\infty$ 使用单调收敛。 $\square$

## 12.2 一个事件上同时控制所有权重

**定理 12.2（固定温度的 PAC–Bayes 界）。** 对事先固定的 $\lambda>0$ 与 $0<\delta<1$，以至少 $1-\delta$ 的训练样本概率，同时对所有 $Q$ 有
$$
L(Q)\le\widehat L(Q)+
\frac{D(Q\Vert\pi)+\log(1/\delta)}{\lambda}+\frac{\lambda}{8n}.
\tag{12.2}
$$

**证明。** 对一条固定规则，有界损失的 Hoeffding 指数矩界与样本独立性给
$$
\mathbb E e^{\lambda(L(h)-\widehat L(h))}\le e^{\lambda^2/(8n)}.
$$
单项所用的指数矩界可以直接从 $e^{tu}\le1-u+ue^t$（$u\in[0,1]$）得到：减去均值后对右式取对数，其在 $t=0$ 的值和一阶导数为零，二阶导数是 Bernoulli 方差，至多 $1/4$。将 $t=-\lambda/n$ 代入并乘上各独立因子即可。因为 $\pi$ 事先固定，对先验加权的指数和使用非负求和换序，仍有同一上界。由 Markov 不等式，以至少 $1-\delta$ 的概率，
$$
\log \mathbb E_\pi e^{\lambda(L(h)-\widehat L(h))}
\le \frac{\lambda^2}{8n}+\log(1/\delta).
$$
在这个单一事件上，对任意 $Q$ 使用引理 12.1，再除以 $\lambda$ 即得。事件的定义没有挑 $Q$，所以即使它在训练后选出，结论仍成立。 $\square$

式（12.2）对 $Q$ 同时成立，但这次证明对的是固定 $\lambda$；不能因此在数据看过后任意搜索温度。若事先知道要比较的分布满足 $D(Q\Vert\pi)\le B$，可用固定 $\lambda=\sqrt{8n(B+\log(1/\delta))}$，得到半宽 $\sqrt{(B+\log(1/\delta))/(2n)}$。若要数据驱动选温度，可以预先放置一组候选参数，再给各候选分配失败概率并取交集。

## 12.3 Gibbs 权重确实最小化这一份证书

固定温度 $\eta>0$，令 $Q_\eta(h)\propto \pi(h)e^{-\eta\widehat L(h)}$。记归一化常数为 $Z_\eta$。由直接计算，
$$
\widehat L(Q)+D(Q\Vert\pi)/\eta
=\frac{D(Q\Vert Q_\eta)-\log Z_\eta}{\eta}.
$$
因此 $Q_\eta$ 精确最小化经验风险加相对熵代价。取式（12.2）的 $\lambda=\eta$，得到如下基准比较：右边除了同一 $\eta/(8n)+\log(1/\delta)/\eta$，其余恰等于 $\inf_Q[\widehat L(Q)+D(Q\Vert\pi)/\eta]$。也就是说，先验不只出现在证明里，还实际改变了选出的分布。这里的代价可以与[有限假设族的并集界](01_mathematical_statistical_learning_foundations.md)对照：如果先验均匀且只选一条规则，那么相对熵恰为集合大小的对数。对于早期 PAC–Bayes 模型平均，参见 [McAllester 的原始论文](https://doi.org/10.1145/307400.307435)。

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** $|\mathcal H|=M$，先验均匀。将式（12.2）用于所有点质量后验，并用事先可知的复杂度选 $\lambda$，恢复有限假设族的单侧共同上界。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 两条规则的经验风险为 $0.1,0.3$，先验权重为 $1/4,3/4$，取 $\eta=5$。求 Gibbs 后验的两项相对权重和归一化概率。经验风险较小的规则是否一定占多数？

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 对固定 $\eta>0$，证明 Gibbs 后验还满足期望界
$$
\mathbb E L(Q_\eta)\le \inf_{Q\text{ 确定}}\!\left[L(Q)+D(Q\Vert\pi)/\eta\right]+\eta/(8n).
$$
提示：在定理 12.2 证明中保留指数和的对数，不先用 Markov 不等式。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 取有界 $f$，证明引理 12.1 对 $Q=\pi_f$ 取等。用这个例子解释 $\log\mathbb E_\pi e^f$ 为什么可以看作在分布之间取最大值时的一个正规化代价。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 事先规定 $\lambda_j=2^j$（$j\ge0$），给它们分配 $\delta_j=\delta/[(j+1)(j+2)]$。写出允许在看完数据后同时选 $Q,j$ 的误差界，并指出多付了哪项对数代价。

</div>
