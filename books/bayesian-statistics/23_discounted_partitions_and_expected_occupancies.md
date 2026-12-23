# 第二十三章　给老类别打一点折扣，为什么会出现更多新类别

从一串观察中逐步认出未知类别时，每发现一类，之后的记录不一定都要留给它。普通的 Dirichlet 分区让新类别的机会在样本量增大时约按倒数下降，因此整本记录的类别数只按对数增长。本章小改一次预测账本：每个旧类别都让出同样一小份，新类别就能分享到所有这些份额。这个变化既没有打破交换性，也不需要先写好类别清单，却把平均类别数从对数变成了幂次。进一步计算会看到，已经发现的类别中，单次出现的那些仍可占相当大的份额。

## 23.1　老块少拿一点，新块合起来多拿一些

取 $\theta>0$、$0\le\alpha<1$，对 $\{1,\ldots,n\}$ 的分区，记块数为 $K_n=k$，各块大小为 $n_1,\ldots,n_k$。规定下一条记录
$$
\Pr(\text{入旧块 }j\mid\Pi_n)=\frac{n_j-\alpha}{\theta+n},\qquad
\Pr(\text{新开一块}\mid\Pi_n)=\frac{\theta+\alpha k}{\theta+n}.
\tag{23.1}
$$
$n=0$ 时只有开块，概率是一。所有项非负，总分子为 $\sum_j(n_j-\alpha)+\theta+\alpha k=n+\theta$，所以逐步定义合法。称 $\alpha$ 为折扣、$\theta$ 为集中参数。$\alpha=0$ 时恢复[第二十章](20_polya_prediction_and_exchangeable_partitions.md)的无原子基准下的 Pólya 分区。如果需要可观察标签，可以给每个新块从同一无原子分布独立赋一个标签；若基准分布有原子，不同块可获得同一个标签，按可见标签合并后就不再是本章的潜在分区。

用 $(x)^{\overline m}=x(x+1)\cdots(x+m-1)$ 记上升阶乘，空积为一。

**命题 23.1（交换分区概率）。** $\{1,\ldots,n\}$ 的**任意一份指定分区**，若块大小为 $n_1,\ldots,n_k$，则其概率是
$$
 p_{\alpha,\theta}(n_1,\ldots,n_k)=
 \frac{\prod_{r=0}^{k-1}(\theta+r\alpha)}{(\theta)^{\overline n}}\,
 \prod_{j=1}^k(1-\alpha)^{\overline{n_j-1}} .
\tag{23.2}
$$
因此分区的概率不随指标重排改变。

**证明。** 按 $1,\ldots,n$ 的实际顺序把这个**给定**分区长出来。每一步分母是 $\theta$ 加上此前样本数，乘积是 $(\theta)^{\overline n}$。新块从零块开到有 $k$ 块，分别贡献 $\theta,\theta+\alpha,\ldots,\theta+(k-1)\alpha$；某个块一旦建好，接下来的成员加入时分子依次是 $1-\alpha,\ldots,n_j-1-\alpha$。这三组因子完全收集了逐步概率，且不看块是在哪一步长大的。因此标号置换只改生长次序，不改概率。

如果要数“块大小多重集等于某种形状”，必须把每一份满足形状的分区概率加起来。(23.2) 是其中**一份**，不是这些分区的并集概率。这个区别在计算少数样本的直方图时尤为重要。

## 23.2　先精确算平均类别数，再看它的量级

**定理 23.2（平均块数的幂次）。** 若 $0<\alpha<1$，则对每个 $n\ge0$，
$$
\mathbb E K_n=\frac{\theta}{\alpha}\left[\frac{(\theta+\alpha)^{\overline n}}{(\theta)^{\overline n}}-1\right],
\qquad
\mathbb E K_n\sim\frac{\theta\Gamma(\theta)}{\alpha\Gamma(\theta+\alpha)}n^\alpha .
\tag{23.3}
$$
固定 $n$ 后再让 $\alpha\downarrow0$，平均块数趋于 $\sum_{j=0}^{n-1}\theta/(\theta+j)$。

**证明。** 令 $A_n=K_n+\theta/\alpha$。由 (23.1)，$A_{n+1}-A_n$ 是参数 $\alpha A_n/(\theta+n)$ 的条件 Bernoulli 变量。于是 $\mathbb E(A_{n+1}\mid\Pi_0,\ldots,\Pi_n)=(1+\alpha/(\theta+n))A_n$。从 $A_0=\theta/\alpha$ 乘回去即得第一式。用 $(x)^{\overline n}=\Gamma(x+n)/\Gamma(x)$，再由 Stirling 公式的固定平移版本 $\Gamma(n+a)/\Gamma(n+b)\sim n^{a-b}$，得到幂次及其系数。固定 $n$ 的零折扣极限，直接对有限乘积 $\prod_{j=0}^{n-1}(1+\alpha/(\theta+j))$ 在 $\alpha=0$ 展开并约去 $\alpha$。这一步没有交换 $n\to\infty$ 和 $\alpha\downarrow0$。

## 23.3　平均有多少块刚好只出现几次

令 $K_{n,j}$ 为恰有 $j$ 个成员的块数。

**定理 23.3（平均的大小直方图）。** 对 $1\le j\le n$，
$$
\mathbb E K_{n,j}
=\binom nj\,\frac{\theta(1-\alpha)^{\overline{j-1}}(\theta+\alpha)^{\overline{n-j}}}{(\theta)^{\overline n}}.
\tag{23.4}
$$
固定 $j$、$0<\alpha<1$，有
$$
\frac{\mathbb E K_{n,j}}{\mathbb E K_n}
\longrightarrow p_\alpha(j)=\frac{\alpha(1-\alpha)^{\overline{j-1}}}{j!}.
\tag{23.5}
$$
这些 $p_\alpha(j)$ 的总和为一；特别地，单例的平均块数在平均总块数中渐占比例 $\alpha$。

**证明。** 给定一个恰有 $j$ 个指标的集合 $B$，并要求它是完整的一块。对补集上的任一分区，(23.2) 的新块分子将 $B$ 的一份因子 $\theta$ 单独提出，余下因子与参数 $\theta+\alpha$ 的同型分区相符。旧块分子还多出 $(1-\alpha)^{\overline{j-1}}$。因此该联合概率等于补集分区在 $(\alpha,\theta+\alpha)$ 下的概率乘固定因子
$$
\theta(1-\alpha)^{\overline{j-1}}(\theta+\alpha)^{\overline{n-j}}/(\theta)^{\overline n}.
$$
对补集的全部分区求和，得到 $B$ 成为块的概率；对 $\binom nj$ 个集合求和便得 (23.4)。除以 (23.3)，用固定 $j$ 的 $\binom nj\sim n^j/j!$ 及同一 Gamma 比值公式得 (23.5)。最后，$1-(1-z)^\alpha=\sum_{j\ge1}p_\alpha(j)z^j$ 可由对 $(1-z)^{\alpha-1}$ 展开再积分得到；系数非负，令 $z\uparrow1$ 得总和为一。

(23.5) 是**两个平均数之比**，不是把某份数据的 $K_{n,j}/K_n$ 用一个常数替换。平均类别的量级也不意味着样本类别数除掉这个量级之后就没有波动。[下一章](24_alpha_diversity_martingale_and_moments.md)会直接从预测规则证明它收敛到一个正的随机数。关于两参数泊松–Dirichlet 理论的另一种起点，参见 [Pitman 与 Yor（1997）](https://www.stat.berkeley.edu/~pitman/433.pdf)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十三章)

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 令 $\theta=2,\alpha=1/2,n=3$。分别求三人同块、三块各一人、以及指定分区 $\{\{1,3\},\{2\}\}$ 的概率。恰好出现两块的概率是多少？

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 从第二条记录直接计算 $\mathbb E K_2$，和 (23.3) 比较。在 $\theta$ 固定时提高 $\alpha$，这里的平均块数往哪个方向变？

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 用 (23.4) 计算单例块的平均数和整个样本只有一块的概率；说明为什么后一个量等于 $\mathbb E K_{n,n}$，而前一个量一般不是“至少有一个单例”的概率。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 固定 $n$ 和一份分区，令 $\alpha\downarrow0$。将 (23.2) 化简为 Pólya 分区概率，并核对预测规则 (23.1) 也回到同一个模型。

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 若所有新块获得的可见标签恒为同一个值，潜在分区的 $K_n$ 和可见类别数会有什么关系？观测到相同标签，是否就能断定两条记录来自同一个潜在块？

</div>
