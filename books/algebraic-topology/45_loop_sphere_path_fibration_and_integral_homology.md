# 第四十五章　总空间什么也没留下，球面的圈空间却每隔几维留下一个生成元

球面的基点路径空间可缩，其终点评价映射的纤维为基点圈空间。利用同调 Serre 谱序列的收敛性和自然性，本章计算正维单连通球面的圈空间的整系数同调及上同调群，并确定保持基点的球面自映射在这些同调群上的作用。

**先修。** [纤维列及圈空间](10_higher_homotopy_and_fibrations.md)、[同调 Serre 谱序列](12_serre_spectral_sequence.md)、普遍系数公式。以下 $n\ge2$，系数为 $\mathbb Z$。

## 45.1　一张路空间，只有两个可能出现的底空间次数

令 $PS^n$ 为从固定基点出发、终点任意的连续路径，$\Omega S^n$ 为其中的基点回路。终点评价映射给出路径纤维化

$$
\Omega S^n\longrightarrow PS^n\xrightarrow{\operatorname{ev}_1}S^n .
$$

约定路径与圈空间具有紧开拓扑；由于定义域区间紧且球面可度量，此拓扑与一致收敛拓扑相同。总空间通过 $\gamma(s)\mapsto\gamma(ts)$ 强形变回缩至常值路径（参数由一趋零，常值路径全程固定）。该同伦连续，可由固定路径的一致连续性及一致距离估计直接验证。圈空间的道路分量对应基点回路的基点同伦类：区间到圈空间的连续路径与方形上的连续基点回路同伦相互对应，由紧开拓扑的指数律得到此对应。纤维因 $S^n$ 单连通而道路连通，故 $H_0(\Omega S^n)=\mathbb Z$。记 $A_q=H_q(\Omega S^n;\mathbb Z)$，约定 $q<0$ 时为零。

底空间单连通，故所用局部系数系统为常值系统。对任何阿贝尔群 $A$，$H_p(S^n;A)$ 只在 $p=0,n$ 为 $A$（用球面的一个零维胞腔及一个 $n$ 胞腔即可计算）。所以 $E^2_{p,q}$ 只有 $p=0,n$ 两列，两列相应的项均为 $A_q$。从一列到另一列的唯一可能非零微分为

$$
d_n:E^n_{n,q}=A_q\longrightarrow E^n_{0,q+n-1}=A_{q+n-1}. \tag{45.1}
$$

在其他页上不存在可使这两列间相连的非零微分。因此 $E^{n+1}=E^\infty$。

## 45.2　总空间可缩迫使这支微分成为移位同构

第 $n$ 列中每一项的总次数均为正；不存在进入该列的非零微分，故其终页对应项是 (45.1) 的核。由总空间的可缩性，终页这些项均为零。第零列在 $q>0$ 时的终页对应项是来自第 $n$ 列的余核；若 $0<q<n-1$，则不存在对应的微分源项。故

$$
d_n:A_q\xrightarrow{\ \cong\ }A_{q+n-1}\quad(q\ge0),\qquad
A_q=0\quad(0<q<n-1).
$$

上述同构由 $A_0=\mathbb Z$ 完全确定相应的各次同调群：

$$
H_q(\Omega S^n;\mathbb Z)=
\begin{cases}
\mathbb Z,&q=k(n-1),\ k=0,1,2,\ldots,\\
0,&\text{其他}.
\end{cases} \tag{45.2}
$$

上述同调群直接由谱序列初始两列之间的移位同构确定，因而不存在从终页过滤商重建群的扩张问题。

由 (45.2)，每个 $A_j$ 都是自由阿贝尔群。整数上同调的普遍系数短正合列为

$$
0\longrightarrow \operatorname{Ext}^1_{\mathbb Z}(A_{j-1},\mathbb Z)
\longrightarrow H^j(\Omega S^n;\mathbb Z)
\longrightarrow \operatorname{Hom}_{\mathbb Z}(A_j,\mathbb Z)
\longrightarrow 0\qquad(j\ge0).
$$

左端因 $A_{j-1}$ 自由而为零，其中 $j=0$ 使用 $A_{-1}=0$。所以在同调类上求值给出 $H^j(\Omega S^n;\mathbb Z)\cong\operatorname{Hom}_{\mathbb Z}(A_j,\mathbb Z)$。这确定上同调群与 (45.2) 的同调群均为自由阿贝尔群且秩相同，杯积结构仍需另行计算。

## 45.3　底球的次数如何逐次传给生成元

选取底空间球面的定向，将第 $n$ 列写成 $[S^n]\otimes A_q$。在 $A_0$ 选标准生成元 $b_0$，依次用 $b_{k+1}=d_n([S^n]\otimes b_k)$ 定义 $A_{(k+1)(n-1)}$ 的生成元。若 $f:S^n\to S^n$ 是保持基点、次数为 $d$ 的映射，后复合给路径纤维化的映射。在第 $n$ 列中，谱序列自然性给出底空间生成元与纤维生成元上的相应作用；若 $(\Omega f)_*b_k=d^kb_k$，便得

$$
(\Omega f)_*b_{k+1}
=d_n\bigl(d[S^n]\otimes d^k b_k\bigr)
=d^{k+1}b_{k+1}.
$$

在 $k=0$ 时，连通性保证该作用为恒等，故归纳成立。因此不必使用圈空间的乘法也可确定上述诱导同态。

## 习题

[查看本章题解](SOLUTIONS.md#第四十五章)

<div data-mb-exercise="ch45-ex01">

**练习 45.1。** 写出 $\Omega S^2$ 的整系数同调群；再用圈空间的同伦群说明其 $H_1$ 为何是 $\mathbb Z$，作独立核对。

</div>

<div data-mb-exercise="ch45-ex02">

**练习 45.2。** 对 $\Omega S^3$，列出次数不超过六的整系数同调与整系数上同调群，说明普遍系数公式为何无非零扩张项。

</div>

<div data-mb-exercise="ch45-ex03">

**练习 45.3。** 在 $\Omega S^4\to PS^4\to S^4$ 的谱序列中，列出 $d_4$ 对纤维次数 $q=0,3,6$ 的三个相应微分的源与目标，并确定非零的终页项。

</div>

<div data-mb-exercise="ch45-ex04">

**练习 45.4。** 若 $f:S^5\to S^5$ 次数为 $-2$ 且保持基点，求 $(\Omega f)_*$ 在 $H_0,H_4,H_8,H_{12}$ 上的乘数。

</div>

<div data-mb-exercise="ch45-ex05">

**练习 45.5。** 为什么上述论证不适用于 $n=1$？用 $\mathbb R\to S^1$ 提升回路，直接计算 $\Omega S^1$ 的分量及同调。

</div>
