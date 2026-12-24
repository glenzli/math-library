# 第三十三章　Plücker 超平面怎样把一个 Schubert 簇切成重数一的边界

Schubert 胞腔的边界由允许的主元左移组成，但知道边界有哪些分量，还不知道超平面切过它们时各来了几次。本章选择一个与大胞腔配套的 Plücker 坐标，先找出它的零集，再到每个相邻主元的仿射图中检查一个局部方程。正因为每个重数都等于一，Grassmannian 的射影次数才会等于一组简单的格路数。

## 33.1　一个坐标的零集恰是整个边界

沿用上一章的记号。令 $p_a$ 为按列指标 $a_1,\ldots,a_k$ 取的 Plücker 子式。在 $C_a$ 中，右主元归一基给 $p_a=1$，故对应超平面没有切到 $C_a$。反之，若 $b<a$ 且 $W\in C_b$，则某个 $i$ 使 $b_i<a_i$；选出的 $a$ 列中至多 $i-1$ 列不超过 $b_i$，而前 $i$ 个基向量全支撑在不超过 $b_i$ 的列上，故选列后的前 $i$ 行不可能线性无关。于是 $p_a=0$。

由上一章的闭包次序，边界的不可约分量恰是 $X_b$，其中 $b$ 由 $a$ 的一个可降指标降一格得到：这些 $b$ 各降一维，且余下所有 $b'<a$ 都能放在一步下降之后的某个闭包内。记这些一步可降的序列为 $b\lessdot a$。于是集合意义上的等式是
$$
                X_a\cap\{p_a=0\}=\bigcup_{b\lessdot a}X_b .
\tag{33.1}
$$

## 33.2　在相邻主元图中求真正的局部重数

设 $b$ 由 $a$ 的第 $i$ 个指标降一格，取 Grassmann 开图 $p_b\ne0$。在这个图上，把第 $b_j$ 列归一成第 $j$ 个单位列，基向量写为
$$
        w_j=e_{b_j}+\sum_{\ell\notin b}x_{j\ell}e_\ell.
$$
对任何 $s$，$F_{a_s}$ 恰含前 $s$ 个主元列 $b_1,\ldots,b_s$，不含其余主元列。这是因为只降了一格且没有越过前一个主元。一个在 $W\cap F_{a_s}$ 内的向量，在 $w_{s+1},\ldots,w_k$ 上的系数都只能为零：看这些主元列即可。故要求交维数至少 $s$，就等价于前 $s$ 个 $w_j$ 全落在 $F_{a_s}$。对每个 $s$ 同时要求，正给出
$$
                  x_{j\ell}=0\quad\text{当 }\ell>a_j .
\tag{33.2}
$$
这个等价在矩阵秩条件里也精确成立：投影到尾部列后，$k-s$ 个单位主元已经给满允许的秩，所有剩余非主元列在前 $s$ 行的分量必须为零。由此 $X_a\cap\{p_b\ne0\}$ 是由式 (33.2) 给出的仿射空间，并没有额外方程。

与胞腔 $C_b$ 的右主元坐标比较，只增加一个自由坐标 $x_{i,a_i}$。事实上，其他行不变，第 $i$ 行允许从 $b_i=a_i-1$ 再伸至列 $a_i$。取 $a$ 子式正好把第 $b_i$ 列换成第 $a_i$ 列，其余列为单位列，故
$$
                      \frac{p_a}{p_b}=x_{i,a_i}.
\tag{33.3}
$$
因而 $X_b$ 在此图里由这一个坐标为零切出，且重数为一。这个图含 $X_b$ 的坐标点及其开胞腔，故给出了该分量的泛点重数。更低维处的边界可能不光滑；重数一不是光滑性断言。

## 33.3　射影次数是逐格下降的路径数

记 $\deg X_a$ 为 Plücker 嵌入中的射影次数。对正维的整射影簇，由不包含它的一个超平面切出 Cartier 除子。由
$$
  0\longrightarrow\mathcal O_{X_a}(-1)
   \xrightarrow{\ p_a\ }\mathcal O_{X_a}
   \longrightarrow\mathcal O_{X_a\cap\{p_a=0\}}
   \longrightarrow 0
$$
的 Hilbert 多项式差分，超平面截面的次数与原簇相同；其次数是最高维不可约分量的次数乘各自泛点重数之和。后一句也可由齐次坐标环的素滤过读出：较低维支撑不影响最高次项。因而式 (33.3) 给出
$$
              \deg X_a=\sum_{b\lessdot a}\deg X_b,\qquad
                   \deg X_{(1,2,\ldots,k)}=1 .
\tag{33.4}
$$
所以次数正是从 $a$ 每步下降一格、直到 $(1,\ldots,k)$ 的路线数。把 $a_i-i$ 倒序排列成 Young 图形，这相当于每步移去一个角格；反向逐格添入并按添入顺序编号，就得到标准 Young 表。对整个 $\operatorname{Gr}(k,\mathbb C^n)$，这张图是 $k$ 行、每行 $n-k$ 格的矩形。

以 $k=2,n\ge3$ 为例。令 $r=n-2$，矩形两行各长 $r$；添上格和下格的顺序是在所有前缀里上格数不得少于下格数的路径。从 $\binom{2r}{r}$ 条路径中，减去首度违反条件的路径；在第一次落到高度 $-1$ 处反射前缀，坏路径与 $r+1$ 个上步、$r-1$ 个下步的路径双射。故
$$
                \deg\operatorname{Gr}(2,\mathbb C^n)
                   =\binom{2r}{r}-\binom{2r}{r-1}
                   =\frac{1}{r+1}\binom{2r}{r}.
\tag{33.5}
$$
$n=4$ 给二，核对 Klein 二次超曲面；$n=5$ 给五，它不是上一章的十个 Schubert 胞腔。这类次数也是 [Sottile 等人的 Numerical Schubert Calculus](https://franksottile.github.io/research/pdf/numerical.pdf) 所讨论的经典对象；这里的递推来自一个具体子式的重数，而非宣称一次数就确定整个交叉环。

## 习题

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 对 $a=(3,5)$，列出两个一步边界。取 $b=(2,5)$ 的主元图，写出 $X_a$ 的自由坐标并算 $p_{(3,5)}/p_{(2,5)}$。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 只用次数递推计算 $X_{(3,5)}$ 的次数，并由此求 $\operatorname{Gr}(2,\mathbb C^5)$ 的次数。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 用格路差值求 $\operatorname{Gr}(2,\mathbb C^6)$ 的次数。它与上一章给出的胞腔计数如何比较？

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 利用矩形 Young 图转置，解释 $\operatorname{Gr}(3,\mathbb C^5)$ 与 $\operatorname{Gr}(2,\mathbb C^5)$ 的 Plücker 次数为何相等。说明转置在添格路线上的作用。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 在 $\operatorname{Gr}(2,\mathbb C^4)$ 的 $p_{(1,2)}\ne0$ 图，写出 $p_{(3,4)}/p_{(1,2)}$，在原点检验其零截面是否光滑。这个结论与一步边界重数一有无冲突？

</div>

[本章习题解答](SOLUTIONS.md#第三十三章)
