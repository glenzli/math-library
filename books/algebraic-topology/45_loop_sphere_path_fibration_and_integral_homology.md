# 第四十五章　总空间什么也没留下，球面的圈空间却每隔几维留下一个生成元

考虑所有从球面基点出发的路径，不限制终点。把每条路径缩回出发时刻，整个空间就缩成一点。但若只看终点也在基点的路径，得到的圈空间并不平凡。Serre 谱序列中的两列正好把这两件事牵在一起：总空间若要没有高次同调，纤维就必须不断提供新的群来与底球的最高胞腔配对。

**先修。** [纤维列及圈空间](10_higher_homotopy_and_fibrations.md)、[同调 Serre 谱序列](12_serre_spectral_sequence.md)、普遍系数公式。以下 $n\ge2$，系数为 $\mathbb Z$。

## 45.1　一张路空间，只有两个可能出现的底空间次数

令 $PS^n$ 为从固定基点出发、终点任意的连续路径，$\Omega S^n$ 为其中的基点回路。终点评价是路径纤维化

$$
\Omega S^n\longrightarrow PS^n\xrightarrow{\operatorname{ev}_1}S^n .
$$

总空间以 $\gamma(s)\mapsto\gamma(ts)$ 变形收缩到常值路径。纤维则因 $S^n$ 单连通而道路连通，故 $H_0(\Omega S^n)=\mathbb Z$。记 $A_q=H_q(\Omega S^n;\mathbb Z)$，约定 $q<0$ 时为零。

底空间单连通，局部系数为常值。对任何阿贝尔群 $A$，$H_p(S^n;A)$ 只在 $p=0,n$ 为 $A$（用球面的一只零胞腔和一只 $n$ 胞腔即可看出）。所以 $E^2_{p,q}$ 只有 $p=0,n$ 两列，两列相应各项都是 $A_q$。从一列到另一列的唯一可能非零微分为

$$
d_n:E^n_{n,q}=A_q\longrightarrow E^n_{0,q+n-1}=A_{q+n-1}. \tag{45.1}
$$

在此之前不存在别的列可以接收微分，之后也没有。因此 $E^{n+1}=E^\infty$。

## 45.2　总空间可缩迫使这支微分成为移位同构

第 $n$ 列上每格的总次数都是正的；没有进来的微分，故其稳定项是 (45.1) 的核。这些稳定项必须为零。第零列在 $q>0$ 时的稳定项是来自第 $n$ 列的余核；若 $0<q<n-1$ 则根本无源项。故

$$
d_n:A_q\xrightarrow{\ \cong\ }A_{q+n-1}\quad(q\ge0),\qquad
A_q=0\quad(0<q<n-1).
$$

这由 $A_0=\mathbb Z$ 完全决定：

$$
H_q(\Omega S^n;\mathbb Z)=
\begin{cases}
\mathbb Z,&q=k(n-1),\ k=0,1,2,\ldots,\\
0,&\text{其他}.
\end{cases} \tag{45.2}
$$

这些群来自谱序列**输入列**之间的逐行同构，因此无需从稳定项的过滤商重建它们。

由 (45.2)，每个 $A_j$ 都是自由阿贝尔群。整数上同调的普遍系数短正合列为

$$
0\longrightarrow \operatorname{Ext}^1_{\mathbb Z}(A_{j-1},\mathbb Z)
\longrightarrow H^j(\Omega S^n;\mathbb Z)
\longrightarrow \operatorname{Hom}_{\mathbb Z}(A_j,\mathbb Z)
\longrightarrow 0\qquad(j\ge0).
$$

左端因 $A_{j-1}$ 自由而为零，其中 $j=0$ 使用 $A_{-1}=0$。所以在同调类上求值给出 $H^j(\Omega S^n;\mathbb Z)\cong\operatorname{Hom}_{\mathbb Z}(A_j,\mathbb Z)$。这给出与 (45.2) 相同的次数和群，杯积结构仍需另行计算。

## 45.3　底球的次数如何逐次传给生成元

定向底球，将第 $n$ 列写成 $[S^n]\otimes A_q$。在 $A_0$ 选标准生成元 $b_0$，依次用 $b_{k+1}=d_n([S^n]\otimes b_k)$ 选定 $A_{(k+1)(n-1)}$ 的生成元。若 $f:S^n\to S^n$ 是保持基点、次数为 $d$ 的映射，后复合给路径纤维化的映射。在第 $n$ 列，自然性同时作用在底球生成元与圈空间生成元；若 $(\Omega f)_*b_k=d^kb_k$，便得

$$
(\Omega f)_*b_{k+1}
=d_n\bigl(d[S^n]\otimes d^k b_k\bigr)
=d^{k+1}b_{k+1}.
$$

在 $k=0$，作用恒为一，故归纳成立。这样即使不先写圈空间的乘法，次数也已经可以逐层计算。

## 习题

[查看本章题解](SOLUTIONS.md#第四十五章)

<div data-mb-exercise="ch45-ex01">

**练习 45.1。** 写出 $\Omega S^2$ 的整同调群；再用圈空间的同伦群说明其 $H_1$ 为何是 $\mathbb Z$，作为另一个检验。

</div>

<div data-mb-exercise="ch45-ex02">

**练习 45.2。** 对 $\Omega S^3$，列出次数不超过六的整同调与整上同调群，说明普遍系数公式为什么不添加挠项。

</div>

<div data-mb-exercise="ch45-ex03">

**练习 45.3。** 在 $\Omega S^4\to PS^4\to S^4$ 的谱序列中，列出 $d_4$ 从纤维次数 $q=0,3,6$ 三格出发的起点与终点，并指出哪些稳定项留下。

</div>

<div data-mb-exercise="ch45-ex04">

**练习 45.4。** 若 $f:S^5\to S^5$ 次数为 $-2$ 且保持基点，求 $(\Omega f)_*$ 在 $H_0,H_4,H_8,H_{12}$ 上的乘数。

</div>

<div data-mb-exercise="ch45-ex05">

**练习 45.5。** 为什么不能把上述结论直接套到 $n=1$？用 $\mathbb R\to S^1$ 提升回路，独立描述 $\Omega S^1$ 的分量及同调。

</div>
