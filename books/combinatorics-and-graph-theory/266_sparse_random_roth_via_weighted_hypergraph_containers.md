# 第二百六十六章　随机稀疏集合中的 Roth 定理：少量随机留下的整数还能强迫正密度子集含等差数列吗？

在完整整数区间中，每个固定正密度子集含三项等差数列；若先随机删除绝大多数整数，再在留下的稀疏集合中寻找占固定比例的子集，原来的确定性密度定理便不能直接使用。容器法的作用在于，每个避开三项等差数列的子集都可以由两个大小约为平方根的指纹与一个很小的剩余区域决定。在随机集合中，指定的指纹不仅必须存在于整个区间，还必须全部被随机选中。将这一概率代价计入指纹数量，而非直接对所有容器作粗略并界，就能达到正确的稀疏尺度。

## 266.1 随机集合模型与容器的确定性前提

令 $[n]_p$ 表示一个随机子集，各整数独立地以概率 $p\in[0,1]$ 被保留。记 $a=np$ 为其期望大小。我们要控制是否存在 $I\subseteq[n]_p$，满足 $|I|\ge\delta a$ 且不含三项非平凡等差数列。

取固定 $0<\delta<1$。选一个足够小的常数
$$
 \alpha=\frac{\delta}{8e},
$$
其中 $e$ 为自然对数的底。根据[上一章的 Varnavides 超饱和](265_varnavides_arithmetic_progression_supersaturation.md)，存在常数 $c=c(\alpha)>0$，使充分大的 $n$ 中，每个人数超过 $\alpha n$ 的集合在三项等差超图 $\mathcal P_n$ 中的最大诱导度至少为 $3cn$。而 $\mathcal P_n$ 的共同度至多三。

以 $D=\lceil\sqrt n\rceil$、$T=\lfloor cn\rfloor$ 应用[第 263 章容器定理](263_three_uniform_hypergraph_link_graph_containers.md)。对充分大的 $n$，$T\ge cn/2$，所以存在只依赖于 $\alpha$ 的常数 $K\ge1$，每个独立集均有两个不交指纹 $S_2,S_3$，各自大小至多
$$
 m=\lceil K\sqrt n\rceil.
$$
例如第一指纹大小至多 $n/(D+1)$，第二指纹大小至多 $3n(D+3)/T=O_\alpha(\sqrt n)$，取 $K$ 足够大即可。每个可实现的指纹对确定一个剩余候选集 $U$，满足 $|U|\le\alpha n$、$U\cap(S_2\cup S_3)=\varnothing$，且相应独立集包含于 $S_2\cup S_3\cup U$。

## 266.2 一个给定指纹对所必须满足的随机事件

我们要求 $p\ge C/\sqrt n$，其中 $C$ 稍后取一个依赖于 $\delta$ 的充分大常数。因为 $m\le2K\sqrt n$，只要 $C\ge8K/\delta$，就有
$$
 |S_2\cup S_3|\le2m\le\delta a/2 .
$$
假设某个独立集 $I\subseteq[n]_p$ 大小至少 $\delta a$，并取其生成的指纹 $S_2,S_3$。那么这些指纹本身必须全部被保留，且相应候选集 $U$ 中的随机保留点数量必须至少为 $\delta a/2$，因为它需要容纳 $I$ 在两个指纹之外的所有点。

固定一对可实现指纹，设 $S=S_2\cup S_3$。考察事件
$$
 S\subseteq[n]_p,\qquad |U\cap[n]_p|\ge\delta a/2.
$$
这两个事件依赖的顶点集合不交，所以独立。第一个概率为 $p^{|S_2|+|S_3|}$。第二个事件中，令 $k=\lceil\delta a/2\rceil$，若 $|U|<k$，其概率为零；否则对所有可能保留的 $k$ 元子集作并界，
$$
 \mathbb P(|U\cap[n]_p|\ge k)
 \le\binom{|U|}{k}p^k
 \le \left(\frac{e|U|p}{k}\right)^k
 \le\left(\frac{2e\alpha}{\delta}\right)^k=4^{-k}.
 \tag{266.1}
$$
其中标准二项式估计 $\binom{u}{k}\le(eu/k)^k$ 可由 $\binom{u}{k}\le u^k/k!$ 及 $\log(k!)\ge\int_1^k\log x\,dx=k\log k-k+1$ 得到。故该概率至多 $\exp(-\delta a\ln4/2)$，同时保留指纹的概率仍提供一个额外乘子 $p^{|S_2|+|S_3|}$。

## 266.3 加权指纹数使并界仍然足够小

如果直接计算大小至多 $m$ 的指纹数量，其对数可达 $O(\sqrt n\log n)$；当 $p$ 为 $n^{-1/2}$ 的常数倍时，$np$ 只与 $\sqrt n$ 同阶，单凭这样的粗计数不足以保证并界成功。但含有某个指纹的概率还有 $p$ 的幂，因此我们应按大小给指纹加权。

当 $a=np\ge m$ 时，
$$
 \sum_{j=0}^{m}\binom njp^j
 \le(m+1)\left(\frac{ea}{m}\right)^m.
 \tag{266.2}
$$
证明是对 $j\ge1$ 用 $\binom njp^j\le(ea/j)^j$，而函数 $x\mapsto x\ln(ea/x)$ 在 $0<x\le a$ 上递增（导数为 $\ln(a/x)\ge0$），所以不超过其在 $m$ 处的值；$j=0$ 的项为一，也不超过右侧的单项界。

现在对所有可实现的指纹对的事件作并界。由于每对指纹各自至多有 $m$ 个点，放宽为任取两个至多 $m$ 的子集（包括不一定可实现的对），得到
$$
 \begin{aligned}
 \mathbb P(\exists I\subseteq[n]_p\text{ 独立},\ |I|\ge\delta a)
 &\le\exp(-\delta a\ln4/2)
 \left(\sum_{j=0}^m\binom nj p^j\right)^2\\
 &\le\exp\left[-\delta a\ln4/2+
 2m\ln(ea/m)+2\ln(m+1)\right].
 \tag{266.3}
 \end{aligned}
$$
这一步虽然在非负加权和中加入了不可实现指纹对，但没有对它们应用之前的随机事件公式；公式只对真实指纹对使用，然后用更大的代数和作上界。

令 $r=a/m$。因为 $p\ge C/\sqrt n$ 且 $m\le2K\sqrt n$，有 $r\ge C/(2K)$。选 $C$ 充分大使对所有 $r\ge C/(2K)$，
$$
 \frac{2\ln(er)}r\le\delta\ln4/8
$$
且 $r\ge1$，这是可行的，因为 $\ln(er)/r\to0$。这样 $2m\ln(ea/m)\le\delta a\ln4/8$；另外 $2\ln(m+1)=O(\log n)=o(a)$，充分大时也不超过 $\delta a\ln4/8$。于是式 (266.3) 至多为 $\exp(-\delta a\ln4/4)$，由于 $a\ge C\sqrt n\to\infty$，该概率趋于零。

## 266.4 随机 Roth 结论及稀疏尺度的必要性

**定理（随机 Roth 的充分稀疏尺度）。** 对每个固定 $0<\delta<1$，存在 $C(\delta)>0$，使任意满足 $p\ge C(\delta)n^{-1/2}$ 的概率序列中，随着 $n\to\infty$，以趋于一的概率，$[n]_p$ 的每个大小至少 $\delta np$ 的子集都包含非平凡三项等差数列。

**证明。** 不含三项等差数列的子集恰是 $\mathcal P_n$ 的独立集，前一节已经证明存在所述大小的独立集的概率趋零。证毕。

由于 $|[n]_p|$ 的均值为 $np$、方差为 $np(1-p)\le np$，且 $np\to\infty$，Chebyshev 不等式说明 $|[n]_p|/(np)\to1$（依概率）。因此也能将结论写成保留集合的实际大小中的任意固定正比例：对固定比例 $\varepsilon\in(0,1)$，在定理中取 $\delta=\varepsilon/2$ 并使用实际大小至少为 $np/2$ 的高概率事件即可。

一方面，证明中的常数 $C$ 不要求最优。另一方面，若 $p=o(n^{-1/2})$ 且 $np\to\infty$，随机集合内三项等差数列数 $Z$ 的期望至多为 $n^2p^3$，因为这样的不同三元组在完整区间内最多 $n^2$ 个，每一个全部被保留的概率是 $p^3$。于是
$$
 \frac{\mathbb EZ}{np}\le np^2\to0.
$$
Markov 不等式给 $Z/(np)\to0$（依概率）。从随机集合的每条原有三项等差数列删去一个成员，最多删 $Z$ 个点，且剩余集合不含任何等差数列，因为删除不可能产生新的三元组。结合实际大小的集中性，对于任意固定 $0<\varepsilon<1$，以趋于一的概率存在大小至少 $(1-\varepsilon)|[n]_p|$ 的无等差子集。这说明在本问题的自然尺度上，$n^{-1/2}$ 既是有容器方法保证的充分阶，也确实不能改为 $o(n^{-1/2})$。

## 习题

<div data-mb-exercise="ch266-ex01">

若 $p=C/\sqrt n$ 且 $m=\lceil K\sqrt n\rceil$，给出 $np/m$ 的充分大 $n$ 下界，并说明如何选 $C$ 保证两个指纹的总点数至多 $\delta np/2$。

</div>

<div data-mb-exercise="ch266-ex02">

证明二项式估计 $\binom uk\le(eu/k)^k$ 对正整数 $k\le u$ 成立。再对大小 $u$ 的固定集合中的独立 $p$-保留，利用并界证明其中至少有 $k$ 个保留者的概率不超过 $\binom uk p^k$。

</div>

<div data-mb-exercise="ch266-ex03">

固定 $a\ge m\ge1$，证明函数 $x\ln(ea/x)$ 在 $0<x\le m$ 上递增，由此核对式 (266.2)。为什么 $j=0$ 的项也能用最大项的那个上界控制？

</div>

<div data-mb-exercise="ch266-ex04">

为什么式 (266.3) 中固定指纹的保留概率和其剩余候选集中的保留点数事件可以相乘？如果容器只是给一个可能包含指纹点的剩余区域，而不保证二者分离，这个论证哪一步会失效？

</div>

<div data-mb-exercise="ch266-ex05">

令 $p=n^{-2/3}$。计算随机集合保留点数的期望与原有三项等差数列数的期望上界。结合 Markov 不等式与删除一条三元组中一个成员的策略，证明依概率可以从随机集合中保留比例趋于一的无等差子集。

</div>
