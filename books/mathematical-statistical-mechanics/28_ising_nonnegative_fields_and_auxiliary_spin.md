# 第二十八章　把外场接到一颗辅助自旋上，磁化就成了连通概率

零场时整体翻转自旋不改能量，所有奇数阶矩都为零；一加磁场，先前只用边奇偶的展开便不能直接处理一颗自旋的平均。可以把每个外场项改成一条连向同一个辅助顶点的耦合，再把辅助自旋固定朝上。这样整个增广图重新拥有零场的翻转对称，原来的磁化也变成了一个两点量。辅助顶点虽然不是真实物理格点，却让“哪部分区域仍只是在各自随机选符号”变成了可核对的连通事件。

## 28.1　先把外场项写成普通的两体项

设有限图 $G=(V,E)$、耦合 $K_{ij}\ge0$、外场 $h_i\ge0$。有场配分函数和期望记为
$$
 Z_h=\sum_{\sigma\in\{-1,1\}^V}
       \exp\!\left(\sum_{ij\in E}K_{ij}\sigma_i\sigma_j+\sum_i h_i\sigma_i\right),
 \qquad \langle\cdot\rangle_h .
\tag{28.1}
$$
新加顶点 $\star$，有时称鬼点或辅助顶点。原边仍用 $K_{ij}$，从 $i$ 到 $\star$ 加耦合 $h_i$ 的边，大小为零的可以省掉。在增广图 $G^+$ 上用零外场的自旋 $\tau$；此处 $\tau_\star$ 也先允许 $\pm1$，让原有零场公式可以直接使用。对 $A\subseteq V$ 记
$$
 \widehat A=
 \begin{cases}A,&|A|\text{ 偶},\\ A\cup\{\star\},&|A|\text{ 奇}.\end{cases}
\tag{28.2}
$$

**命题 28.1（有场矩的偶数阶提升）。** 增广图零场配分函数为 $Z^+=2Z_h$。对每个 $A\subseteq V$，
$$
 \langle\sigma_A\rangle_h=\langle\tau_{\widehat A}\rangle_{G^+}.
\tag{28.3}
$$
特别地，$m_i=\langle\sigma_i\rangle_h=\langle\tau_i\tau_\star\rangle_{G^+}$。

**证明。** 给定 $\tau_\star=+1$，各辅助边贡献 $h_i\tau_i$，其余项同 (28.1)。给定 $\tau_\star=-1$，得到场为 $-h$ 的模型。整体翻转所有自旋在这两组构型间双射，能量权重不变，两组各贡献 $Z_h$。乘积 $\tau_{\widehat A}$ 含偶数个自旋，整体翻转不变，因此它在两个条件下的期望相同；取 $\tau_\star=+1$ 时，辅助自旋因子等于一，所余恰是 $\sigma_A$。这一步的关键是先提升成偶数阶，并非把原图上一个奇矩直接拿到零场中继续算。

一条辅助边若有负耦合，等式 (28.3) 的代数翻转仍成立，但下一节的开边概率与[正权随机流](26_ising_even_subgraphs_and_integer_random_currents.md)不能按相同规则使用。这里要求 $h_i\ge0$，正为保住增广图上每条边的非负耦合。

## 28.2　固定一个簇的符号，其余照旧抛正反

对增广图的每条边 $e$ 令 $p_e=1-e^{-2K_e}$，这里特别有 $K_{i\star}=h_i$。对开边集 $\omega$，令 $k(\omega)$ 是增广图的开边连通分量数，包含孤立点。固定 $\tau_\star=+1$ 后的开边边缘分布可写为
$$
 \mathbb P_h^{\mathrm{RC}}(\omega)\ \propto\
      2^{k(\omega)-1}
      \prod_{e\in\omega}p_e\prod_{e\notin\omega}(1-p_e).
\tag{28.4}
$$
这与常见的 $2^{k(\omega)}$ 只相差同一个归一前常数。

**定理 28.2（鬼点簇的磁化解释）。** 在分布 (28.4) 下，
$$
 \langle\sigma_i\rangle_h=\mathbb P_h^{\mathrm{RC}}(i\leftrightarrow\star),
 \qquad
 \langle\sigma_i\sigma_j\rangle_h=\mathbb P_h^{\mathrm{RC}}(i\leftrightarrow j)
 \quad (i\ne j).
\tag{28.5}
$$
更一般地，给定开边集，条件期望 $\mathbb E(\sigma_A\mid\omega)$ 恰为“每个不含 $\star$ 的开簇里 $A$ 中顶点数均为偶”的指示数。

**证明。** 对每条边用
$$
 e^{K_e\tau_i\tau_j}=e^{K_e}\big((1-p_e)+p_e\mathbf1_{\{\tau_i=\tau_j\}}\big)
$$
展开，这就是[随机簇耦合](20_potts_random_clusters_and_edwards_sokal.md)在增广图上使用同一分解。选择第二项即开边，使所有开簇内的符号相同。固定 $\tau_\star=+1$ 后，它所在簇的符号固定，其他 $k(\omega)-1$ 个簇的符号等权、相互独立正负任选。求和得到 (28.4)。乘积 $\sigma_A$ 在自由簇内出现奇数次时，平均掉该簇符号会得零；若所有自由簇出现偶数次，其因子皆为一，固定簇里的所有因子也为一。对单点与两点就得到 (28.5)：在两个不同簇时，至少有一个自由簇只出现一次；同簇时乘积必为一。

**例 28.3（场位于另一点，磁化可以沿边传过去）。** 两点 $i,j$ 以耦合 $K$ 相连，只有 $j$ 的场为 $h>0$。增广图是路径 $i-j-\star$。树上 $k(\omega)-1$ 等于没有打开的边数，式 (28.4) 按边分解；每条边的开概率为 $p_e/[p_e+2(1-p_e)]=\tanh K_e$。因此
$$
 m_j=\tanh h,\qquad m_i=\tanh K\,\tanh h,\qquad
 \langle\sigma_i\sigma_j\rangle_h=\tanh K .
$$
这是一条有限树路径上的独立性。若增广图出现环，簇数不再只是边条数的函数，不能照搬独立开边计算。

表 (28.5) 中的两点相关用的是增广图的全部连通路径，可能绕经 $\star$。在没有原边相连的两点间，它仍能读出共同外场所造的均值乘积。下一章把这部分扣除，说明截断量为什么由另一种双流事件表示。

## 习题

<div data-mb-exercise="ch28-ex01">

**习题 28.1。** 单自旋、外场 $h\ge0$。分别从配分函数和增广开边概率求磁化，并核对两份配分函数的比例。

</div>

<div data-mb-exercise="ch28-ex02">

**习题 28.2。** 两个没有耦合边的自旋各有非负场 $h_1,h_2$。说明增广图中两条辅助边是否独立打开，算两点相关并和两个磁化的乘积比较。

</div>

<div data-mb-exercise="ch28-ex03">

**习题 28.3。** 在例 28.3 的路径里，分别求 $i$ 连鬼点、$j$ 连鬼点、两点相连的事件。若删去辅助边，为什么只影响前两类概率？

</div>

<div data-mb-exercise="ch28-ex04">

**习题 28.4。** 设某次开边后的两个分量恰为 $\{\star,a,b\}$ 与 $\{c,d\}$。分别求给定开边时 $\mathbb E(\sigma_a\sigma_c\sigma_d\mid\omega)$ 和 $\mathbb E(\sigma_a\sigma_c\mid\omega)$，并说明为什么不要求第一分量内的出现次数为偶。

</div>

<div data-mb-exercise="ch28-ex05">

**习题 28.5。** 两个无耦合自旋的场一个正、一个负。求 $\langle\sigma_1\sigma_2\rangle_h$ 的符号，解释为什么不能把它当成某个普通非负开边模型的连接概率。

</div>

[解答见本册习题解答](SOLUTIONS.md#第二十八章)。
