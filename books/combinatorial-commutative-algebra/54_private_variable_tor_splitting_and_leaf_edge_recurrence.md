# 第五十四章　私有变量怎样使 Tor 映射消失：叶边的完整 Betti 递推

森林的正则度可以由诱导匹配数计算，但正则度只保留了最小自由分解中最大的次数差，其余信息仍未得到。对于带叶子的图，能不能直接算出全部分次 Betti 数？诀窍是不要删叶子的邻点，而是只删叶边：这个叶子变量从此不再出现在任何极小单项式生成元中，因而将叶边加回时，相关的 Tor 映射可分解为一个被系数域消去的变量乘法。这一消失使原先只给出不等式的长正合列变成逐分次的维数等式，也就是无抵消的 Betti 递推。它适用于任意具有叶子的简单图，而不要求整个图无环。

## 54.1 私有变量的分裂引理

设 $S=K[x_1,\ldots,x_n]$，$J\subsetneq S$ 是单项式理想，记其中一个变量为 $v$。假定 $v$ 不出现在 $J$ 的任何极小生成元中。若 $m$ 是不含 $v$ 的单项式，且 $m\notin J$，记其次数为 $d$，定义 $I=J+(vm)$。

因为 $J$ 的生成元均不含 $v$，逐个检查单项式的整除可知
$$
 (J:vm)=(J:m).
$$
于是有标准分次正合列
$$
 0\longrightarrow S/(J:m)(-d-1)
   \xrightarrow{\ \cdot vm\ } S/J
   \longrightarrow S/I\longrightarrow0 .
$$
注意左端到中间的映射可分解为两个次数零的映射：
$$
 S/(J:m)(-d-1)
 \xrightarrow{\ \cdot m\ } S/J(-1)
 \xrightarrow{\ \cdot v\ } S/J .
$$
第一个映射良定义，正是因为 $(J:m)$ 中的元素乘 $m$ 会进入 $J$。对第二个映射，选 $S/J$ 的任意分次自由分解 $F_\bullet$，从移位分解 $F_\bullet(-1)$ 到 $F_\bullet$ 逐项乘 $v$，即得到该映射的链提升。张量 $K=S/(x_1,\ldots,x_n)$ 之后，逐项乘 $v$ 变为零映射，因此第二个映射在每个 $\operatorname{Tor}_i^S(-,K)$ 上都为零。这说明原正合列左端到中间所诱导的全部 Tor 映射也为零。

由长正合列，对每个同调次数 $i$、总次数 $j$ 都有向量空间短正合列
$$
 0\longrightarrow \operatorname{Tor}_i^S(S/J,K)_j
 \longrightarrow \operatorname{Tor}_i^S(S/I,K)_j
 \longrightarrow \operatorname{Tor}_{i-1}^S(S/(J:m),K)_{j-d-1}
 \longrightarrow0,
$$
其中负同调次数定义为零。于是得到无抵消的等式
$$
 \beta_{i,j}(S/I)=\beta_{i,j}(S/J)
         +\beta_{i-1,j-d-1}(S/(J:m)).
$$
若记 $P_R(u,t)=\sum_{i,j}\beta_{i,j}(R)u^it^j$（均按当前多项式环计算），该等式就是
$$
 P_{S/I}=P_{S/J}+ut^{d+1}P_{S/(J:m)}.
$$
这里 $m\notin J$ 保证 $(J:m)$ 是真理想，而且 $vm$ 是一个真正新增的极小生成元。若 $m=1$，同一证明仍适用；这时只是在原商环中再令一个未被使用的变量为零。

## 54.2 一条叶边的精确递推

设 $G$ 为有限简单图，$v$ 是叶子，唯一邻点为 $w$。记 $H=G-v$ 为删去叶子的诱导子图，$Q=G-N_G[w]$ 为删掉 $w$ 及其全部邻点的诱导子图；所有边理想先自然扩张到原变量环 $S$。那么 $J=I(H)$ 不使用变量 $x_v$，而
$$
 I(G)=J+(x_vx_w).
$$
令 $r=\deg_G(w)-1$，即在 $H$ 中 $w$ 的邻点数。逐单项式检验得到
$$
 (J:x_w)=(x_z:z\in N_H(w))+I(Q).
$$
第一类生成元来自所有经过 $w$ 的边；其他边若含有 $N_H(w)$ 的某个顶点，则其生成元已被第一类线性因子整除；余下两端点都位于 $Q$ 中的边提供第二类生成元。反向包含由乘 $x_w$ 后回到 $J$ 直接可见。

记 $P_G$ 为 $K[x_v:v\in V(G)]/I(G)$ 在其自然多项式环上的 Betti 多项式。加入不受任何关系的自由变量不改 Betti 多项式：用原自由分解扩张系数环即可，它保持正合、极小。而加入一个被线性生成元杀掉的变量，则将最小自由分解张量该变量的两项分解，使 Betti 多项式乘上 $1+ut$。故 $S/J$ 的多项式为 $P_H$，$S/(J:x_w)$ 的多项式为 $(1+ut)^rP_Q$。代入私有变量分裂引理，得到
$$
 \boxed{\displaystyle
  P_G=P_{G-v}+ut^2(1+ut)^{\deg_G(w)-1}P_{G-N_G[w]}.}
$$
该公式对任意有叶子的简单图成立，森林只是可以不断使用它直至没有边的特殊情形。

## 54.3 两个极端位置与一个简单例子

因为递推右边的全部系数非负，没有来自两项相消的可能。对非零多项式 $P_G$，投射维数是 $u$ 指数的最大值，正则度是 $t$ 指数减 $u$ 指数的最大值。于是
$$
\begin{aligned}
 \operatorname{pd}G
 &=\max(\operatorname{pd}H,\ 1+r+\operatorname{pd}Q),\\
 \operatorname{reg}G
 &=\max(\operatorname{reg}H,\ 1+\operatorname{reg}Q).
\end{aligned}
$$
这里 $\operatorname{pd}G,\operatorname{reg}G$ 都指边理想的**商环**，不是理想自身。第二式与[第十四章森林正则度](14_edge_ideal_regularity_and_induced_matchings.md)的诱导匹配方法相容，但递推本身提供了更多的信息。

例如中心点有 $a$ 个叶子的星图 $K_{1,a}$，记其多项式为 $F_a$，约定 $F_0=1$。删一个叶子得到较小星图，而删中心闭邻域得到空图，所以
$$
 F_a=F_{a-1}+ut^2(1+ut)^{a-1}.
$$
将 $a$ 次递推求和，得
$$
 F_a=1+ut^2\sum_{k=0}^{a-1}(1+ut)^k
     =1+\sum_{i=1}^a\binom ai u^it^{i+1}.
$$
最后一式利用 $\sum_{k=0}^{a-1}\binom{k}{i-1}=\binom ai$。当 $a\ge1$ 时，投射维数恰为 $a$，正则度为一。这正是星图边理想的商环只有一个非平凡线性次数差的具体表现。

## 习题

<div data-mb-exercise="ch54-ex01">

取 $S=K[a,b,c]$、$J=(ab)$、$m=b$、私有变量 $v=c$。求 $(J:m)$，再用私有变量引理计算 $S/(ab,bc)$ 的全部分次 Betti 数。

</div>

<div data-mb-exercise="ch54-ex02">

说明在私有变量分裂引理中，为什么不能只凭原映射具有正次数就断言其在 Tor 上为零。再明确给出本引理保证消失的链提升。

</div>

<div data-mb-exercise="ch54-ex03">

一个图由三角形 $abc$ 及悬挂边 $av$ 构成。按叶边递推计算该图边理想商环的 Betti 多项式（可先计算三角形的商环）。

</div>

<div data-mb-exercise="ch54-ex04">

用递推求星图 $K_{1,4}$ 的全部非零分次 Betti 数、投射维数及正则度。

</div>

<div data-mb-exercise="ch54-ex05">

证明在所有底域中，同一个森林的边理想商环具有相同的总分次 Betti 数。证明应使用完整递推而不只是正则度的公式。

</div>
