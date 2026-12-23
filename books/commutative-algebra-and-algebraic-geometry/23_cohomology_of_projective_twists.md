# 第二十三章　沿着一个 Laurent 单项式计算所有上同调

要把局部截面粘成全局截面，只要比较两两交集；要分清更高阶的粘合障碍，还要用三重交、四重交。射影空间的标准图交集看似会越来越复杂，不过一个 Laurent 单项式能否出现在某个交集，只取决于它的负指数出现在哪里。把 Čech 复形按单项式拆开后，高次上同调只剩下一种情况。

## 23.1　负指数决定允许的交集

沿用[第二十二章](22_graded_modules_and_projective_twists.md)的 $X=\mathbf P_A^r$、$P=A[T_0,\ldots,T_r]$ 和 $\mathcal O_X(d)$。本节及下节先设 $r\ge1$。对非空 $J\subseteq\{0,\ldots,r\}$，写 $U_J=\bigcap_{i\in J}U_i$。选其中一张图后，交集由令有限多个比例可逆得到，故仍仿射。它的 $\mathcal O_X(d)$ 截面是在 $P$ 中把 $J$ 内各变量变为单位后的第 $d$ 层。

下面用两个已有的层论结果：《层论与层上同调》第十章证明了仿射概形的拟凝聚层没有正次上同调，第八章证明若覆盖的每个非空有限交上都无环，则该覆盖的 Čech 复形计算层上同调。因此，$\mathcal O_X(d)$ 的标准覆盖复形确实计算 $H^q(X,\mathcal O_X(d))$，不是仅在计算两个图的截面差。可对照 [The Stacks Project 的射影空间计算](https://stacks.math.columbia.edu/tag/01XS)。

固定总次数为 $d$ 的整指数向量 $\alpha=(\alpha_0,\ldots,\alpha_r)$。写 $T^\alpha=\prod_iT_i^{\alpha_i}$ 和负指数集
$$
N(\alpha)=\{i:\alpha_i<0\}.
$$
那么 $T^\alpha$ 能出现在 $U_J$ 的截面里，当且仅当 $N(\alpha)\subseteq J$。Čech 复形因此逐单项式分解：$T^\alpha$ 的第 $q$ 次余链由所有大小为 $q+1$ 的 $J\supseteq N(\alpha)$ 各给一份 $A$，并依靠限制映射把同一个单项式送到同一个单项式。所有 Laurent 多项式是有限和，且每次只有有限多个图的交集，故这个分解是直和而不是直积。微分和取核、取像都可逐项计算。

在增长次序 $K=(k_0<\cdots<k_{q+1})$ 上，微分写成
$$
(\delta c)_K=\sum_{i=0}^{q+1}(-1)^i c_{K\setminus\{k_i\}},
\tag{23.1}
$$
其中不满足包含条件的坐标当作零。两次删掉两个不同指标的两种顺序符号相反，故 $\delta^2=0$。

## 23.2　能增添一个无须倒置的变量，就能收缩

**引理 23.1。** 对固定单项式 $T^\alpha$，其分量的上同调如下。
- 若 $N(\alpha)=\varnothing$，只在零次有一份 $A$。
- 若 $N(\alpha)$ 非空但不是全指标集，所有上同调都为零。
- 若 $N(\alpha)=\{0,\ldots,r\}$，只在第 $r$ 次有一份 $A$。

**证明。** 先设 $N=N(\alpha)$ 非空且非全体。选 $v\notin N$；因 $N$ 非空，允许的指标集至少有一个元素。对第 $q$ 次余链 $c$，定义次数降一的映射 $h$：在大小为 $q$、含 $N$ 的 $J$ 上，若 $v\notin J$，就令
$$
(hc)_J=(-1)^{\operatorname{pos}(v,J\cup\{v\})}\,c_{J\cup\{v\}},
$$
其中位置从零开始；若 $v\in J$，则置为零。在第零次没有允许的空指标集，故此时 $h$ 的值为零。检查 $\delta h+h\delta$ 在任一允许的 $K$ 上的值：
- 若 $v\in K$，只剩 $\delta h$ 中删掉 $v$ 的项，两个相同的符号相乘为一；
- 若 $v\notin K$，在 $h\delta$ 中先添再删 $v$，得到 $c_K$。对另一个 $j\in K$，有两种路径：先删 $j$ 再添 $v$，或先添 $v$ 再删 $j$。若 $j<v$，后一条路的插入位置比前一条多一；若 $v<j$，后一条路的删除位置比前一条多一。符号相反，便抵消。若删的是 $N$ 中的元素，两项都因不再允许而为零。

故 $\delta h+h\delta=\operatorname{id}$，这分量没有上同调。若 $N=\varnothing$，允许加一个由空集索引的第 $-1$ 次项 $A$；它的微分是把同一个数送到所有单图。固定任一顶点 $v$，同样的收缩使增广后的复形全正合。去掉空集项后，原复形只保留它的像，即零次的一份 $A$。最后，若 $N$ 是全指标集，只有全交那一项存在，它位于次数 $r$，没有前后微分。因此恰有上面所列的第三种结果。

**定理 23.2。** 对 $r\ge1$，有
$$
\begin{aligned}
H^0(X,\mathcal O_X(d))&=P_d,\\
H^q(X,\mathcal O_X(d))&=0 &&(0<q<r\ \text{或}\ q>r),\\
H^r(X,\mathcal O_X(d))
&=\bigoplus_{\substack{\alpha_i<0\ (0\le i\le r)\\
\sum_{i=0}^r\alpha_i=d}} A\cdot[T^\alpha].
\end{aligned}
\tag{23.2}
$$
这里 $[T^\alpha]$ 只记这个 Laurent 单项式代表的类，并不是在 $A$ 上再添加变量。第一行约定负次数的 $P_d$ 为零。

**证明。** 非负指数全部齐备的单项式贡献零次，恰给出普通齐次多项式；非空真负集不贡献；每个指数都严格为负才贡献第 $r$ 次。故 (23.2) 由引理逐单项式得出。若 $d\ge0$，第一行的单项式数是 $\binom{d+r}{r}$；若 $d\le-r-1$，在最后一行令 $\beta_i=-\alpha_i-1\ge0$，则 $\sum_i\beta_i=-d-r-1$，所以该基有 $\binom{-d-1}{r}$ 项。其余情况下最后一行为零。这里对任意底环 $A$ 都给出了自由模的明确生成基，并不只是在域上数维数。

例如 $r=2,d=-3$ 时，三个指数都负且和为 $-3$，只能分别为 $-1$。故 $H^2(X,\mathcal O_X(-3))=A\cdot[(T_0T_1T_2)^{-1}]$，而其他次数都为零。

## 23.3　用一条「最负」的单项式读出配对

令 $\mathbf 1=(1,\ldots,1)$。$H^r(X,\mathcal O_X(-r-1))$ 有一条基 $[T^{-\mathbf 1}]$，用其系数把该群认成 $A$。由全局截面乘法，可作配对
$$
H^0(X,\mathcal O_X(d))\ \times\
H^r(X,\mathcal O_X(-d-r-1))
\longrightarrow A,\qquad d\ge0.
\tag{23.3}
$$
要计算它，只需把第一项的普通多项式乘到全交上表示第二项的 Laurent 单项式中，再取 $[T^{-\mathbf 1}]$ 的系数。在单项式基上，$T^\beta$ 的对偶正是 $[T^{-\beta-\mathbf 1}]$：匹配时乘积指数全为 $-1$；若不匹配，总次数仍是 $-r-1$，却不可能所有指数都负，所以该项的上同调类为零。因此配对在任意 $A$ 上都是有限自由模的完美配对。第二十二章的 Euler 正合列还给出 $\bigwedge^r\Omega^1_{X/A}\cong\mathcal O_X(-r-1)$，说明这个扭数正好是顶次微分的扭数。这里证明的是射影空间扭层的具体配对，不需要假设一般的对偶定理。

## 习题

[查看本章题解](SOLUTIONS.md#第二十三章)

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 求 $\mathbf P^2_{\mathbb Z}$ 上 $\mathcal O(-4)$ 的所有上同调群；把非零群的基逐项写出。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 在 $\mathbf P_A^2$ 上，单独计算次数为一的 Laurent 单项式 $T_0^{-2}T_1T_2^2$ 所对应的 Čech 复形。写出三个非零次数的模和两个微分，直接证明其正合。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 对 $r=0$，不用定理 23.2，利用唯一标准图计算每个整数 $d$ 的 $H^q(\mathbf P^0_A,\mathcal O(d))$。为什么不能把定理中「零次」和「第 $r$ 次」不加区别地照搬？

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 在 $\mathbf P_A^2$ 上以 $T_0,T_1,T_2$ 为零次截面基，写出 (23.3) 在 $d=1$ 时另一侧的一组对偶基，并计算配对矩阵。

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 证明对任意环映射 $A\to A'$，(23.2) 所涉及的上同调有自然换底同构
$$
H^q(\mathbf P_A^r,\mathcal O(d))\otimes_A A'
\cong H^q(\mathbf P_{A'}^r,\mathcal O(d))
\qquad(r\ge1).
$$
不要使用 $A'$ 平坦。作为例子，算 $\mathcal O(-5)$ 从 $\mathbf P_{\mathbb Z}^2$ 换底到 $\mathbb F_2$ 后的第 $2$ 次上同调维数。

</div>
