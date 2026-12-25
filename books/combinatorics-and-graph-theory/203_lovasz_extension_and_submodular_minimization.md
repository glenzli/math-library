# 第二百零三章　Lovász 扩张与次模最小化：把零一选择铺进立方体，为什么最优值仍可在阈值上读出

在同一集合函数上，「最大化」和「最小化」可以有很不同的工具。前两章的多线性扩张把各坐标解释成独立抽样概率，方便处理最大的覆盖；今天改为只抽一个共享阈值，所有坐标同时和它比较。得到的是另一种扩张，而次模性恰好使它凸起来，离散的最小值也不被连续化改动。

## 203.1 按坐标排序，再沿一条嵌套的集合链计价

给非空有限集 $E$，只要求 $f:2^E\to\mathbb R$ 且 $f(\varnothing)=0$；不假设单调、非负。对 $x\in\mathbb R^E$ 选一个非增坐标顺序 $x_{e_1}\ge\cdots\ge x_{e_n}$，令 $S_i=\{e_1,\ldots,e_i\}$。定义 **Lovász 扩张**
$$
 \widehat f(x)
 =x_{e_n} f(E)+\sum_{i=1}^{n-1}(x_{e_i}-x_{e_{i+1}}) f(S_i).
 \tag{203.1}
$$
若两坐标同值，换动等值段内部顺序不会影响有非零乘子的前缀，定义无歧义。把 $x=\mathbf 1_A$ 代入立刻得到 $\widehat f(\mathbf 1_A)=f(A)$。

在 $[0,1]^E$ 上，记 $A_t=\{e:x_e\ge t\}$（$0<t\le1$）。沿阈值从小到大移动，$A_t$ 在任何两个相邻的坐标值之间保持不变，且空集的值为零，故式 (203.1) 也等于
$$
 \widehat f(x)=\int_0^1 f(A_t)\,dt.
 \tag{203.2}
$$
这是一个阈值沿全体坐标共同移动的分布。相比之下，[多线性扩张](202_multilinear_extension_and_exchange_rounding.md)让各点独立入选，平均到的集合一般不是一条嵌套链。两种扩张都在 $0/1$ 向量上还原 $f$，分数点的值通常不同。

## 203.2 凸性正好相当于次模性

**定理。** $\widehat f$ 凸当且仅当 $f$ 次模。若 $f$ 次模，并设
$$
 \mathcal B(f)=\{y\in\mathbb R^E:y(A)\le f(A)\ \forall A\subseteq E,\ y(E)=f(E)\},
$$
则
$$
 \widehat f(x)=\max_{y\in\mathcal B(f)} x\cdot y.
 \tag{203.3}
$$
与单调情形不同，此处不加 $y\ge0$。

**证明。** 先设 $f$ 次模。对任意排列，沿其前缀定义 $y_{e_i}=f(S_i)-f(S_{i-1})$。在[贪心可行性证明](199_submodular_polymatroids_and_greedy_support.md)中，对任意 $A$ 的逐项边际比较仍成立；因为排列列尽 $E$，望远镜正好得到 $y(A)\le f(A)$，不再需要最后追加单调性。再由 $y(E)=f(E)$，此向量在 $\mathcal B(f)$，故其非空。每坐标上界为 $f(\{e\})$，下界由补集给 $f(E)-f(E-e)$，所以它有界闭合。

现在采用 $x$ 的排序。对任意 $y\in\mathcal B(f)$，部分求和给
$$
 x\cdot y=x_{e_n} f(E)+\sum_{i=1}^{n-1}(x_{e_i}-x_{e_{i+1}})y(S_i)
 \le\widehat f(x)
$$
（乘子均非负）；按此排序的贪心边际在所有前缀上都取等，故式 (203.3) 成立。线性函数的逐点最大值是凸函数。

反过来，若 $\widehat f$ 凸，给任意 $A,B$，在 $x=(\mathbf1_A+\mathbf1_B)/2$ 的阈值积分里，低半段看到 $A\cup B$、高半段看到 $A\cap B$。于是
$$
 f(A\cup B)+f(A\cap B)=2\widehat f(x)
 \le\widehat f(\mathbf1_A)+\widehat f(\mathbf1_B)=f(A)+f(B),
$$
这就是次模性。证毕。

## 203.3 立方体内的最小值不用向下取整猜测

令 $m_f=\min_{A\subseteq E} f(A)$。式 (203.2) 的每个被平均值至少为 $m_f$，因此立方体上的 $\widehat f$ 值无一小于 $m_f$；若取一个极小集合的指示向量又达到它。进一步，若某个分数点 $x$ 达到 $m_f$，每个正长度阈值区间上的集合都必须是离散极小集合；否则积分被严格抬高。因此它不仅保住最优值，也给一个明确的恢复办法：避开恰好等于坐标值的有限多个阈值即可。

以无向图为例，$f(A)$ 等于跨 $A$ 边界的边权和，边权非负。阈值 $t$ 恰在一条边两端的坐标之间时，这条边才贡献其权，故
$$
 \widehat f(x)=\sum_{uv\in E(G)}c_{uv}|x_u-x_v|
$$
在立方体上成立；同一表达式由式 (203.1) 在全空间也成立，因为跨边差由部分求和的坐标差望远镜得到。上式凸，亦说明图割是次模函数。若另外固定 $x_s=1,x_t=0$，每个阈值都给一个分开 $s,t$ 的割，而任一这样的离散割又给可行指示向量，故该连续问题的最优值恰等于[最小割](165_max_flow_min_cut_and_shortest_augmentation.md)。对于一般次模函数，同样有式 (203.3) 的凸支撑结构；[下一章](204_minimum_norm_bases_and_parametric_minimizers.md)会给一条直接从一个基向量读出两端极小集合的证书。

## 习题

<div data-mb-exercise="ch203-ex01">

取三点上 $f(A)=\min(2,|A|)$，$x=(3/4,1/2,1/4)$。分别计算 Lovász 扩张与独立抽样的多线性扩张，说明两者在这个分数点确实不同。

</div>

<div data-mb-exercise="ch203-ex02">

在 $\{a,b\}$ 上取 $f(\{a\})=2,\ f(\{b\})=1,\ f(\{a,b\})=2$，且 $f(\varnothing)=0$。写出 $\mathcal B(f)$ 的线段端点，并分别在 $x_a\ge x_b$ 和 $x_a<x_b$ 时求 $\widehat f(x)$。

</div>

<div data-mb-exercise="ch203-ex03">

在两点集上取单点价值均为零、全集价值为一、空集价值为零。算出其在 $[0,1]^2$ 内的 Lovász 扩张，并给一个两点间的中点检验说明它不凸。

</div>

<div data-mb-exercise="ch203-ex04">

图有三点 $s,u,t$，边 $su,ut,st$ 的容量依次为 $2,3,1$。固定 $x_s=1,x_t=0$，算出连续割表达式并最小化，核对对应的离散最小割。

</div>

<div data-mb-exercise="ch203-ex05">

设 $f(A)=-|A|$。求 $\widehat f$、$\mathcal B(f)$ 与立方体上的唯一最小点。这个例子里的基坐标为什么不能被强制为非负？

</div>
