# 第二十九章　扣掉各自的磁化后，什么连接还算两点传递的扰动

如果两颗自旋在同一个正外场里，即使没有耦合，它们的平均积也可以为正。要问一边的微小外场能不能影响另一边，应该把两个已有的磁化乘积扣掉，留下协方差。鬼点图里的普通连通概率会把经鬼点得到的连接也算进去，于是这个扣除不能只靠“换一个图画图”。随机流的切换给出了精确做法：用一份源把两个观测点连接起来，再看它们在双流支撑中是否避开鬼点。

## 29.1　有限体积求导时，究竟响应于什么

沿用[上章](28_ising_nonnegative_fields_and_auxiliary_spin.md)的有限铁磁图、非负场与增广图 $G^+$。令 $m_i=\langle\sigma_i\rangle_h$，定义截断两点函数
$$
 C_h(i,j)=\langle\sigma_i\sigma_j\rangle_h-m_i m_j .
\tag{29.1}
$$
因为有限图中每个权重是平滑函数，直接对 (28.1) 的归一化和求导，给任意 $i,j$
$$
 \partial_{h_j}m_i=C_h(i,j).
\tag{29.2}
$$
在边界场值 $h_j=0$，这个导数仍可从有场配分函数作为实函数计算；下面关于鬼点的表示只在当前所有辅助耦合非负时使用。特别地 $C_h(i,i)=1-m_i^2$。

## 29.2　双流切换把独立均值乘积变成一个带指示数的限制

在 $G^+$ 上写 $\mathcal Z_A,w(n)$ 为第[二十六章](26_ising_even_subgraphs_and_integer_random_currents.md)的整数流源配分与权重。令 $U=\{i\}\triangle\{j\}$，当 $i=j$ 时其为空集。事件 $i\not\leftrightarrow\star$ 始终指总重数里正边的支撑图，不指原图。

**定理 29.1（鬼点断开表示）。** 在上述模型中，
$$
 C_h(i,j)=\frac1{\mathcal Z_\varnothing^2}
      \sum_{\partial n_1=U,\,\partial n_2=\varnothing}
        w(n_1)w(n_2)\,\mathbf1_{\{i\not\leftrightarrow\star
                                    \text{ 于 }n_1+n_2\}}\ \ge0 .
\tag{29.3}
$$
若 $\mathcal Z_U>0$，也可写成 $\langle\sigma_i\sigma_j\rangle_h$ 乘一份源为 $U$、一份空源的独立流合起来使 $i$ 与鬼点断开的概率。若 $\mathcal Z_U=0$，使用求和式而不对零质量事件作条件化。

**证明。** 由偶数阶提升，$\langle\sigma_i\sigma_j\rangle_h=\mathcal Z_U/\mathcal Z_\varnothing$，而 $m_i m_j=\mathcal Z_{\{i,\star\}}\mathcal Z_{\{j,\star\}}/\mathcal Z_\varnothing^2$。在[切换引理](27_random_current_switching_and_truncated_four_point.md)中取 $A=\{i,\star\}, B=\{j,\star\}$，两份原源自动变为 $(U,\varnothing)$，指示事件变为 $j\leftrightarrow\star$。若 $i\ne j$，总流只有这两个奇点，它们必在同一支撑分量，故这个事件等价于 $i\leftrightarrow\star$；若 $i=j$，两写法自然相同。把乘积从不带指示的原两点相关中扣去，剩下鬼点断开的指示，得到 (29.3)。所有权重非负，因此协方差非负。

在图上受强制辅助边牵住的共同偏正，能够支持普通两点相关，却不自动支持截断相关。式 (29.3) 的好处是把“扣掉共同偏正”变成了非负的权重计数，而不是两个接近的正数做相减。

## 29.3　统一加一点外场，方差怎样量出总体响应

设所有场为同一 $h\ge0$，定义总磁化 $M=\sum_i\sigma_i$。平均磁化的导数为
$$
 \chi_N(h)=\frac{d}{dh}\frac{\langle M\rangle_h}{|V|}
 =\frac1{|V|}\sum_{i,j}C_h(i,j)
 =\frac1{|V|}\operatorname{Var}_h(M).
\tag{29.4}
$$
第一式逐点用 (29.2) 再求和；第二式是直接展开方差。有限图且系数都有限时，每个自旋构型权重为正；若 $|V|\ge1$，至少全正与全负两种总磁化不同，故 $\chi_N(h)>0$。这不保证当图增大时 $\chi_N$ 保持有界，也不保证极限可同求导交换。

足够大的局部正场还给一个简单的幅度估计。记 $H_i=h_i-\sum_{j\sim i}K_{ij}$。给其他点自旋后，
$$
 \mathbb E_h(\sigma_i\mid\sigma_{V\setminus\{i\}})
 =\tanh\!\left(h_i+\sum_{j\sim i}K_{ij}\sigma_j\right)\ge\tanh H_i .
\tag{29.5}
$$
因此若 $H_i\ge0$，有 $1-m_i^2\le\operatorname{sech}^2 H_i\le4e^{-2H_i}$。再用协方差的 Cauchy–Schwarz 与 $1-m_j^2\le1$，便得 $0\le C_h(i,j)\le2e^{-H_i}$。这是给定一个点快被场钉住时的幅度界，不是距它足够远时的空间衰减定理；二者要分开说。

**例 29.2（场使相关不等于响应）。** 无相互作用时，各点自旋独立。若 $h>0$，两个不同点的两点相关是 $\tanh^2 h$，却有 $C_h(i,j)=0$；只有对角上的 $\operatorname{sech}^2 h$。此时磁化率为 $\operatorname{sech}^2 h$，不是把所有正相关都求和。增广图中，两点若相连必经 $\star$，于是 (29.3) 中它们与 $\star$ 断开的事件为空，和独立计算完全一致。

## 习题

<div data-mb-exercise="ch29-ex01">

**习题 29.1。** 只有一颗自旋且场为 $h\ge0$。从双空源流算它与鬼点断开的概率，并与 $C_h(i,i)$ 及磁化导数比较。

</div>

<div data-mb-exercise="ch29-ex02">

**习题 29.2。** 两点耦合 $K>0$，只有 $j$ 的场 $h>0$。用 $\partial_h m_i$ 计算 $C_h(i,j)$，再在增广路径上用 (29.3) 核对。

</div>

<div data-mb-exercise="ch29-ex03">

**习题 29.3。** 两点耦合强度 $K$，两场为 $h_i,h_j\ge0$。设 $t=\tanh K,\ s_i=\tanh h_i,\ s_j=\tanh h_j$。直接展开两点权重，求两个磁化、两点相关和截断关联。

</div>

<div data-mb-exercise="ch29-ex04">

**习题 29.4。** $N$ 个互不耦合的自旋各受同一场 $h\ge0$。直接算总磁化方差与每点磁化率，说明普通两点相关若不截断会怎样误报响应。

</div>

<div data-mb-exercise="ch29-ex05">

**习题 29.5。** 若一个点 $i$ 的外场满足 $h_i\ge\sum_{j\sim i}K_{ij}+2$，用局部条件期望给 $C_h(i,i)$ 和其他 $C_h(i,j)$ 写两个统一上界。这个上界是否告诉你 $i,j$ 距离越远相关就必越小？

</div>

[解答见本册习题解答](SOLUTIONS.md#第二十九章)。
