# 第二百六十章　布尔格的超饱和与 Dedekind 数：所有反链的数量为何由最大的中间层决定？

幂集偏序的最大反链是所有同样大小且位于中间层的子集，这就是 Sperner 型极值现象。若问所有反链有多少个，任意取中间层的一部分立即给出大量答案；困难在于证明跨多个层的反链虽然还存在很多形状，却不会使对数规模显著超过最大层。这里用随机极大链衡量一个顶点区域内可比较的集合对，再应用上一章的独立集容器方法，证明 Dedekind 数的经典一阶对数渐近。

## 260.1 反链与布尔格比较图

定义 $[n]=\{1,\ldots,n\}$，其幂集 $2^{[n]}$ 按集合包含关系构成布尔格。反链是一族互不严格包含的子集，包括空族。令 $\mathcal D(n)$ 为布尔格中所有反链的数量（Dedekind 数），记最大层的大小为
$$
 M_n=\binom{n}{\lfloor n/2\rfloor}.
$$
同样大小的不同子集不可能互相包含，所以中间层的任意子族均为反链，共有 $2^{M_n}$ 个，给
$$
 \log_2\mathcal D(n)\ge M_n.
 \tag{260.1}
$$

为了给上界，将布尔格看成图：顶点是全体子集，两不同子集若可比较（其中一个严格包含另一个）就连边。反链恰是此图的独立集。我们会将大多数顶点限制在宽的中心区域
$$
 W_n=\{A\subseteq[n]:n/4\le |A|\le3n/4\},
$$
然后对诱导比较图使用容器界。

## 260.2 均匀随机极大链的两种概率

均匀从 $[n]$ 的所有排列 $\pi$ 中选择一个，定义相应极大链
$$
 \varnothing,\ \{\pi_1\},\ \{\pi_1,\pi_2\},\ldots,[n].
$$
对固定集合 $A$，随机链经过它当且仅当前 $|A|$ 个元素的集合恰为 $A$。因此
$$
 \mathbb P(A\text{ 在链上})=\frac1{\binom n{|A|}} .
 \tag{260.2}
$$
若 $A\subsetneq B$，在链已经经过 $A$ 的条件下，其余 $n-|A|$ 个元素的后缀顺序仍然均匀，故
$$
 \mathbb P(B\text{ 在链上}\mid A\text{ 在链上})
 =\frac{1}{\binom{n-|A|}{|B|-|A|}} .
 \tag{260.3}
$$

对 $A,B\in W_n$ 的严格包含情形，有 $1\le|B|-|A|\le n-|A|-1$（因为 $|B|<n$）。对任意 $m\ge2$ 和 $1\le r\le m-1$，二项式系数 $\binom mr\ge m$，因为这段区间上的最小值位于两端 $r=1,m-1$。又 $n-|A|\ge n/4$，故从式 (260.3) 得
$$
 \mathbb P(B\text{ 在链上}\mid A\text{ 在链上})\le4/n.
 \tag{260.4}
$$
此处仅在 $W_n$ 内有严格包含的集合对时使用该估计；小规模下若不存在这样的对，则相应求和为空。

## 260.3 中心区域的强制可比较度数

**引理（中心区域度数超饱和）。** 固定 $\varepsilon>0$，设 $F\subseteq W_n$ 且 $|F|>(1+\varepsilon)M_n$，那么其诱导比较图具有最大度数
$$
 \Delta(F)\ge\frac{\varepsilon n}{4(1+\varepsilon)}.
 \tag{260.5}
$$

**证明。** 令 $X$ 为随机极大链经过 $F$ 中成员的数量。由期望线性性及式 (260.2)，
$$
 \mathbb EX=\sum_{A\in F}\frac1{\binom n{|A|}}
 \ge\frac{|F|}{M_n}>1+\varepsilon.
$$
对任何非负整数 $x$，有 $\binom x2\ge x-1$，所以 $\mathbb E\binom X2\ge\mathbb EX-1$。同一条链上的不同成员必可比较；每一对可比较集合恰可按小集合与大集合的顺序写成 $A\subsetneq B$。因此
$$
 \begin{aligned}
 \mathbb E\binom X2
 &=\sum_{A,B\in F:\ A\subsetneq B}
 \mathbb P(A,B\text{ 都在链上})\\
 &\le\frac4n\sum_{A\in F}
 \mathbb P(A\text{ 在链上})\,|\{B\in F:A\subsetneq B\}|\\
 &\le\frac{4\Delta(F)}n\,\mathbb EX.
 \end{aligned}
$$
最后一步用这个向上的邻点数不超过比较图中该点的度数。合并两式并除以正的 $\mathbb EX$，得
$$
 \Delta(F)\ge\frac n4\left(1-\frac1{\mathbb EX}\right)
 >\frac{\varepsilon n}{4(1+\varepsilon)}.
$$
这强于式 (260.5)。证毕。

这就是将超过最大反链层的集合数量变成线性于 $n$ 的局部高连接度的关键。

## 260.4 容器法给 Dedekind 数的对数渐近

**定理。**
$$
 \log_2\mathcal D(n)=(1+o(1))M_n
 \qquad(n\to\infty).
 \tag{260.6}
$$

**证明。** 固定 $\varepsilon>0$。令 $N=|W_n|\le2^n$、$D=\lceil\varepsilon n/[4(1+\varepsilon)]\rceil$，并取 $L=(1+\varepsilon)M_n$。由式 (260.5) 和度数整数性，每个 $F\subseteq W_n$ 若有 $|F|>L$，其最大度至少为 $D$，所以满足[上一章](259_graph_independent_set_fingerprints_and_containers.md)的定理条件。中心区域的所有反链数至多为
$$
 2^{(1+\varepsilon)M_n}
 \sum_{j\le\lfloor N/(D+1)\rfloor}\binom Nj .
$$
由式 (259.4)，求和因子的以二为底对数为 $O_\varepsilon(2^n\log n/n)+O(n)$，因为 $D$ 随 $n$ 线性增长。

下面核对这个额外成本以及中心区域之外的顶点数都是 $o(M_n)$。取均匀随机集合，大小 $Y$ 的分布是 $\operatorname{Bin}(n,1/2)$，均值 $n/2$、方差 $n/4$。由 Chebyshev 不等式，
$$
 \mathbb P(|Y-n/2|>n/4)\le 4/n.
$$
故 $|2^{[n]}\setminus W_n|\le4\cdot2^n/n$。另一方面，$\mathbb P(|Y-n/2|<\sqrt n)\ge3/4$。长度 $2\sqrt n$ 的实区间内至多 $2\sqrt n+1$ 个整数，每个整数 $y$ 的二项概率不超过 $M_n/2^n$，因此
$$
 \frac34\le(2\sqrt n+1)M_n/2^n.
$$
这证明 $2^n/M_n=O(\sqrt n)$，进而 $2^n/n=o(M_n)$、$2^n\log n/n=o(M_n)$，且 $n=o(M_n)$。

任意全布尔格反链均由中心区域内的反链和外部选取的一个子集决定；无论是否相互可比较，外部选法最多是 $2^{|2^{[n]}\setminus W_n|}$ 种。这一松弛计数足够给出上界，因此
$$
 \log_2\mathcal D(n)\le(1+\varepsilon)M_n+o_\varepsilon(M_n).
$$
先让 $n\to\infty$，再令固定 $\varepsilon\downarrow0$，与式 (260.1) 合并便证得式 (260.6)。证毕。

这个结论找到了反链数量的指数主尺度 $2^{M_n(1+o(1))}$；它并不是一般有限 $n$ 的精确公式，也未断言所有反链必集中在单个中间层。证明只是将其他形状的反链压缩为少量指纹加上近似最大层大小的自由选择区域，从而控制总数的对数。

## 习题

<div data-mb-exercise="ch260-ex01">

令 $n=4,A=\{1\},B=\{1,2,3\}$。分别计算随机极大链经过 $A$ 的概率、已知经过 $A$ 时再经过 $B$ 的条件概率及两者同时经过的概率。用排列数核对。

</div>

<div data-mb-exercise="ch260-ex02">

对非负整数 $x$，证明 $\binom x2\ge x-1$。为什么这个不等式可直接用于随机链上成员数的期望比较，而不用知道这个数量的完整分布？

</div>

<div data-mb-exercise="ch260-ex03">

固定 $\varepsilon=1/3$。若 $F\subseteq W_n$ 且 $|F|>(4/3)M_n$，计算引理 (260.5) 所给最大度数下界，并写出相应的整数阈值 $D$。

</div>

<div data-mb-exercise="ch260-ex04">

使用方差为 $n/4$ 的二项分布说明 $|2^{[n]}\setminus W_n|=O(2^n/n)$；再用 $M_n\ge c2^n/\sqrt n$（对某常数 $c>0$）证明这一外部顶点数为 $o(M_n)$。

</div>

<div data-mb-exercise="ch260-ex05">

若某个容器过程给出剩余集大小不超过 $(1+\varepsilon)M_n$、指纹数至多为 $2^{o_\varepsilon(M_n)}$，且外部顶点数为 $o(M_n)$，证明它和中间层反链构造可以夹出 Dedekind 数的对数渐近。说明两次极限的次序。

</div>
