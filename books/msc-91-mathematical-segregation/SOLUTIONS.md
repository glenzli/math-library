# 习题解答

## 第一章　差异指数与聚合

<div data-mb-solution="solution-dissimilarity-maximizing-subsets" data-mb-for="dissimilarity-maximizing-subsets">

**练习 1.1 解答。** 两组总数为 $8,4$，故

$$
p=(3/4,1/4,0),\qquad q=(1/4,1/4,1/2).
$$

逐项差为 $(1/2,0,-1/2)$，所以 $D=1/2$。单元 $2$ 的差为零，可任意取舍。取 $1$ 而不取 $3$ 时，集合差为 $1/2$，得到 $\{1\}$、$\{1,2\}$。取 $3$ 而不取 $1$ 时，集合差为 $-1/2$，得到 $\{3\}$、$\{2,3\}$。若同时取 $1,3$ 或同时舍去它们，两个相反差都被抵消或都没有计入，集合差为零。因此前四个集合恰好穷尽所求。

</div>

<div data-mb-solution="solution-dissimilarity-empty-unit" data-mb-for="dissimilarity-empty-unit">

**练习 1.2 解答。** 原来 $p=(1,0,0)$、$q=(0,1,0)$，逐项差是 $(1,-1,0)$，故 $D=1$。合并单元 $1,3$ 只把正差与零相加，两个剩余差是 $1,-1$，仍有 $D=1$，符合定理 1.2 的等号条件。再合并时正差与负差进入同一粗单元，抵消量 $\min(1,1)=1$，粗分布都集中在唯一单元，$D=0$。

</div>

<div data-mb-solution="solution-dissimilarity-absolute-local-deviation" data-mb-for="dissimilarity-absolute-local-deviation">

**练习 1.3 解答。** 对非空单元，$a_j=m_j\alpha_j$、$b_j=m_j(1-\alpha_j)$。又 $a=n\alpha$、$b=n(1-\alpha)$，所以

$$
p_j-q_j=w_j\left(\frac{\alpha_j}{\alpha}
-\frac{1-\alpha_j}{1-\alpha}\right)
=\frac{w_j(\alpha_j-\alpha)}{\alpha(1-\alpha)}.
$$

$\alpha\in(0,1)$，所以取绝对值时分母保留为正。空单元两组计数皆为零，本来对 $D$ 的贡献就是零。对所有非空单元求和，再除以 $2$ 得公式。

题设中 $a=b=5$，全表比例为 $1/2$，单元权重为 $(2/5,2/5,1/5)$，局部比例为 $(3/4,1/4,1/2)$。加权绝对偏差为 $(2/5)(1/4)+(2/5)(1/4)=1/5$，分母 $2\alpha(1-\alpha)=1/2$，因此 $D=2/5$。

</div>

<div data-mb-solution="solution-dissimilarity-two-coarsenings" data-mb-for="dissimilarity-two-coarsenings">

**练习 1.4 解答。** 两组总数均为 $6$，逐项差为 $(1/3,-1/3,1/3,-1/3)$，细指数为 $2/3$。按 $\{1,2\},\{3,4\}$ 合并时，每个组内的 $1/3$ 都与 $-1/3$ 抵消，粗差为 $(0,0)$，粗指数为 $0$，损失为 $2/3$。按 $\{1,3\},\{2,4\}$ 合并时，两个原像内各只有一个符号，粗差为 $(2/3,-2/3)$，粗指数为 $2/3$，损失为零。

</div>

<div data-mb-solution="solution-dissimilarity-triangle-equality" data-mb-for="dissimilarity-triangle-equality">

**练习 1.5 解答。** 在每个坐标上，$p_j-r_j=(p_j-q_j)+(q_j-r_j)$，因此

$$
|p_j-r_j|\le |p_j-q_j|+|q_j-r_j|.
$$

加总再乘 $1/2$ 即得三角不等式。两个实数的绝对值三角不等式取等，当且仅当它们同号或有一个为零。这里这恰好要求 $p_j\ge q_j\ge r_j$ 或 $p_j\le q_j\le r_j$。因为每一坐标的非负损失不会被另一坐标抵消，总式取等当且仅当所有坐标都满足此条件。

</div>

## 第二章　多组熵差与细化

<div data-mb-solution="solution-entropy-empty-row-and-unit" data-mb-for="entropy-empty-row-and-unit">

**练习 2.1 解答。** 全表标签分布是 $(3/4,1/4,0)$，故

$$
H(G)=\frac34\log_2(4/3)+\frac12.
$$

第一单元只含 $A$，权重 $1/2$、熵为零。第二单元中 $A,B$ 各半，权重 $1/2$、熵为一比特。第三单元全空，略去。故 $H(G\mid J)=1/2$、$I(G;J)=\frac34\log_2(4/3)$。归一化熵差为

$$
R=\frac{\frac34\log_2(4/3)}{\frac34\log_2(4/3)+\frac12}.
$$

$C$ 标签的全表概率和所有已定义的单元条件概率均为零，所以不产生熵项。第三单元没有条件标签分布，因此在条件熵求和时连同其零权重一起略去。

</div>

<div data-mb-solution="solution-entropy-pure-and-mixed" data-mb-for="entropy-pure-and-mixed">

**练习 2.2 解答。** 全表六张卡片中每种标签两张，$H(G)=\log_2 3$。前三个单元各为单一标签，熵为零。第四单元的三种标签等频，熵为 $\log_2 3$，权重为 $3/6=1/2$。因此

$$
H(G\mid J)=\frac12\log_2 3,\qquad
I(G;J)=\frac12\log_2 3,\qquad R=\frac12.
$$

前三个非空单元的标签分布不同于全表，因此下界不取等。第四单元含三种标签，因此上界也不取等。

</div>

<div data-mb-solution="solution-entropy-refinement-equality" data-mb-for="entropy-refinement-equality">

**练习 2.3 解答。** 前两个单元的标签分布均为 $(3/4,1/4,0)$。它们合并后的加权平均也等于此分布，余下的粗单元只含一个细单元，内部的分布没有改变。定理 2.2 的等号条件成立，熵差不降。

第一、第三单元的分布分别为 $(3/4,1/4,0)$ 和 $(0,1/4,3/4)$，两单元大小都为 $4$，合并后分布是 $(3/8,1/4,3/8)$，与两者各自的分布都不相同。因此对应的粗单元有严格正的内部增量。舍去细分层后，粗熵差严格小于细熵差。

</div>

<div data-mb-solution="solution-entropy-conditioned-cancellation" data-mb-for="entropy-conditioned-cancellation">

**练习 2.4 解答。** 层 $L$ 内 $A,B$ 的类型 $1$ 比例为 $2/8=1/4$ 与 $1/6$，层 $H$ 内为 $5/6$ 与 $6/8=3/4$，两层都由 $A$ 的比例较大。合并后 $A$ 有 $2+5=7$ 个类型 $1$、共 $8+6=14$ 个，$B$ 有 $1+6=7$ 个类型 $1$、共 $6+8=14$ 个，两者的比例均为 $1/2$。

于是每个类型中有 $A,B$ 各七个，标签分布 $(1/2,1/2)$ 与全表相同。由命题 2.1，$I(G;T)=0$。在保留层与类型的交叉表中，单元 $(L,1)$ 内两种标签的计数为 $2,1$，分布为 $(2/3,1/3)$，与全表分布不同。因此 $I(G;(K,T))>0$。

</div>

<div data-mb-solution="solution-entropy-normalized-scale-weights" data-mb-for="entropy-normalized-scale-weights">

**练习 2.5 解答。** 定理 2.2 给出 $I(G;J)-I(G;K)=\sum_{k:W_k>0}W_k I_k(G;J)$。命题 2.1 作用于各条件表有 $0\le I_k(G;J)\le H_k$。所以 $H_k=0$ 时对应的增量为零，略去该项，无需定义 $R_k$。其他项可用 $I_k(G;J)=H_k R_k$，两侧除以 $H(G)$ 后得到

$$
R_{\rm fine}-R_{\rm coarse}=
\sum_{\substack{k:W_k>0\\H_k>0}}\frac{W_k H_k}{H(G)}R_k.
$$

由于权重为零的项不会改变和，这些权重相加等于 $H(G\mid K)/H(G)=1-R_{\rm coarse}$。

</div>

## 第三章　固定边际的随机基线

<div data-mb-solution="solution-random-baseline-three-by-three" data-mb-for="random-baseline-three-by-three">

**练习 3.1 解答。** 分母为 $\binom63=20$，且 $\mathbb P_0(X_1=x)=\binom3x\binom3{3-x}/20$。用总数关系 $X_2=3-X_1$ 和两边相同的均值 $3/2$，得 $D=(2/3)|X_1-3/2|$。

| $x$ | $0$ | $1$ | $2$ | $3$ |
| --- | --- | --- | --- | --- |
| $\mathbb P_0(X_1=x)$ | $1/20$ | $9/20$ | $9/20$ | $1/20$ |
| $D$ | $1$ | $1/3$ | $1/3$ | $1$ |

因此 $D=1$ 的概率为 $1/10$，$D=1/3$ 的概率为 $9/10$。期望为 $(1/10)\cdot 1+(9/10)(1/3)=2/5$。

</div>

<div data-mb-solution="solution-random-baseline-unequal-label-totals" data-mb-for="random-baseline-unequal-label-totals">

**练习 3.2 解答。** 分母为 $\binom52=10$，第一个单元的计数 $x=0,1,2$。计数超几何概率为 $\binom2x\binom3{2-x}/10$，且 $\mu_1=4/5$、$\mu_2=6/5$。由 $X_2=2-X_1$，两个单元的有符号偏差互为相反数，故 $D=(5/6)|X_1-4/5|$。

| $x$ | $0$ | $1$ | $2$ |
| --- | --- | --- | --- |
| $\mathbb P_0(X_1=x)$ | $3/10$ | $6/10$ | $1/10$ |
| $D$ | $2/3$ | $1/6$ | $1$ |

加权平均得 $\mathbb E_0D=(3/10)(2/3)+(6/10)(1/6)+(1/10)\cdot 1=2/5$。若观测 $X_1=1$，观测值减去基线为 $1/6-2/5=-7/30$。

</div>

<div data-mb-solution="solution-random-baseline-dependent-counts" data-mb-for="random-baseline-dependent-counts">

**练习 3.3 解答。** 总共有 $\binom62=15$ 个等可能的 $A$ 位置对。计数向量 $(1,1,0)$ 可用 $\binom11\binom21\binom30=2$ 个位置对，故概率为 $2/15$。向量 $(1,0,1)$ 可用 $\binom11\binom20\binom31=3$ 个位置对，概率为 $1/5$。

第一个单元的唯一位置被选中，另一个位置可在余下五个中任选，故 $\mathbb P_0(X_1=1)=5/15=1/3$。$X_2=2$ 则要求把两个 $A$ 位置都指定在第二单元，概率为 $1/15$。乘积为 $1/45$。然而 $X_1=1,X_2=2$ 同时成立时，标签 $A$ 的总数至少为 $3$，超过固定总数 $2$，所以联合概率为零。

</div>

<div data-mb-solution="solution-random-baseline-strict-coarsening" data-mb-for="random-baseline-strict-coarsening">

**练习 3.4 解答。** 在同一组物理位置上抽取那 $a$ 个 $A$ 位置。细计数可按原细单元计算，粗计数也可按合并后的单元直接计算。由于两者都来自均匀抽样同一个 $a$ 元位置子集，粗表有相应粗分区的固定边际分布。对任何抽取结果，定理 1.2 给出 $D_{\rm coarse}\le D_{\rm fine}$，故期望同样有序。

假设某个粗单元合并了两个非空细单元 $i,j$。让标签 $A$ 优先填满单元 $i$，其次填入所有 $i,j$ 以外的位置，最后才填单元 $j$，到正好用掉 $a$ 个时停止。这个摆法有正概率，并给出

$$
X_i=\min(a,m_i),\qquad
X_j=\max(0,a-(n-m_j)).
$$

因为 $0<m_i<n$、$0<a<n$，所以 $a m_i/n$ 同时小于 $a$ 和 $m_i$，即 $X_i>\mu_i$。若 $X_j=0$，则 $X_j<\mu_j$，因为 $m_j>0$。若 $X_j>0$，则 $X_j=m_j-b$，而 $\mu_j=m_j-bm_j/n>m_j-b$，仍有 $X_j<\mu_j$。由定理 3.2 证明中的通分公式，两处比例差一正一负。它们应计入同一个粗单元，所以这一摆法的聚合损失严格为正。所有摆法的聚合损失都非负，故平均损失严格为正。若每个粗单元最多一个非空细单元，所有其他细单元的比例差恒为零，定理 1.2 则给出逐摆法相等。

</div>

<div data-mb-solution="solution-random-baseline-one-distinguished-label" data-mb-for="random-baseline-one-distinguished-label">

**练习 3.5 解答。** 设唯一的 $A$ 位于非空单元 $j$，则 $p_j=1$，并且该单元中的 $B$ 数为 $m_j-1$，故 $q_j=(m_j-1)/(n-1)$。其余单元的 $p$ 均为零。定理 1.1 给出

$$
D=1-q_j=\frac{n-m_j}{n-1}.
$$

选择 $A$ 位置时，$j$ 被选中的概率是 $m_j/n$。从概率零的空单元起的项可直接略去，因此

$$
\mathbb E_0D=\sum_{j:m_j>0}\frac{m_j}{n}\frac{n-m_j}{n-1}
=\frac{n^2-\sum_jm_j^2}{n(n-1)}.
$$

当 $n=6$、容量为 $(1,2,3)$ 时，平方和为 $1+4+9=14$，所以 $\mathbb E_0D=(36-14)/(6\cdot5)=11/15$。

</div>
