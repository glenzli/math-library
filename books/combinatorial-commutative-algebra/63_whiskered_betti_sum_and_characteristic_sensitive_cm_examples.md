# 第六十三章　加叶图的全部 Betti 求和与具有特征跳变的 Cohen–Macaulay 环

上一章把 Artinian 图代数的每个多分次同调化为剩余诱导子图的独立集同调。现在对所有多分次求和，就能写出加叶图商环的完整 Betti 多项式：只需遍历原图独立集，对邻点以一个二项式计数，并乘上删闭邻域的普通边理想商环的 Betti 多项式。这个公式不仅能快速得到完全图和无边图的闭式，还揭示了一个容易被忽略的现象：Cohen–Macaulay 性质在所有特征中成立，并不意味着自由分解的全部 Betti 数分布都不依赖于特征。借助之前构造的旗 Moore 复形，我们可以把任意有限素数集合的 Betti 跳变移植到一个不论特征都 Cohen–Macaulay 的平方自由二次理想商环中。

## 63.1 按双次数独立集求和

记 $P_H(u,t)$ 为普通边理想商环 $K[x_v:v\in V]/I(H)$ 的总分次 Betti 多项式，记 $Q_H(u,t)$ 为 Artinian 图代数 $A_H$ 的总分次 Betti 多项式。对非空独立集 $D$，令 $N_H[D]=D\cup N_H(D)$；对空集开闭邻域均为空。

固定 $D$，将一次次数顶点集 $W$ 唯一分成
$$
 B=W\cap N_H(D),\qquad C=W\setminus N_H[D].
$$
二者是邻域与剩余顶点的任意子集，且 $W=B\sqcup C$（因为 $D,W$ 不交）。对独立的 $D$，开邻域与 $D$ 不交。上一章多分次公式表明剩余图 $H-N_H[D]$ 在平方自由多分次 $C$ 上的某个非零 Betti 项 $\beta_{i_0,C}$，恰对应 $A_H$ 在二重次数集 $D$、一次次数集 $B\cup C$ 上的 Betti 项，其同调次数与总次数分别为
$$
 i=|D|+|B|+i_0,\qquad
 j=2|D|+|B|+|C|.
$$
改变 $B$ 只是从邻点中任选一些顶点，每个选择给同调次数与总次数各增加一。因此固定 $D$ 后，对所有 $B,C$ 求和得
$$
 (ut^2)^{|D|}(1+ut)^{|N_H(D)|}P_{H-N_H[D]}(u,t).
$$
所有可能的 $D$ 恰为独立集，故
$$
 \boxed{\displaystyle
 Q_H(u,t)=\sum_{D\in\operatorname{Ind}(H)}
       (ut^2)^{|D|}(1+ut)^{|N_H(D)|}P_{H-N_H[D]}(u,t).}
$$
空集项就是 $P_H$。该式的每一项都来自不同的多分次选择，不存在人为相消。由[团加叶保持总分次 Betti](60_clique_whiskering_and_betti_invariant_artinian_reduction.md)，任何全团分割加叶所得面环的总分次 Betti 多项式均是此 $Q_H$。

## 63.2 两类图的完整闭式

若 $H$ 无边，任何集合 $D$ 独立，邻域为空，所有剩余图也无边，故 $P_{H-N[D]}=1$，公式变为
$$
 Q_H(u,t)=(1+ut^2)^{|V|}.
$$
这与 $A_H$ 为平方变量理想的完全交相符。

若 $H=K_n$ 为完全图（$n\ge1$），除空集外独立集只有 $n$ 个单点。每个单点的邻域有 $n-1$ 个顶点，剩余图为空，故
$$
 Q_{K_n}=P_{K_n}+n ut^2(1+ut)^{n-1}.
$$
普通完全图边理想商环的独立集复形为 $n$ 个离散点。对于大小为 $j\ge2$ 的顶点集，其诱导复形约化零维同调维数为 $j-1$，故
$$
 P_{K_n}=1+\sum_{i=1}^{n-1}i\binom{n}{i+1}u^it^{i+1}.
$$
再将第二项的二项式展开，$u^it^{i+1}$ 的附加系数为 $n\binom{n-1}{i-1}=i\binom ni$。因此
$$
 Q_{K_n}=1+\sum_{i=1}^n i\binom{n+1}{i+1}u^it^{i+1}.
$$
此即 $K[x_1,\ldots,x_n]/(x_1,\ldots,x_n)^2$ 的完整 Betti 多项式。

## 63.3 在所有底域都 Cohen–Macaulay 的环中精确制造特征跳变

第52章构造了旗 Moore 复形 $Z_m$：它有 $n=24m+7$ 个顶点，完整约化整数同调唯一可能的非零群为 $\widetilde H_1=\mathbb Z/m\mathbb Z$，而任何真诱导子复形的整数约化同调均无挠。取其一维骨架的补图 $H_m$。由于 $Z_m$ 是旗复形，原复形正是 $\operatorname{Ind}(H_m)$。所以普通边理想商环的 Betti 多项式在素特征 $p\mid m$ 相对于特征零的差为
$$
 \delta P_{H_m}(u,t)=
 (u^{n-2}+u^{n-3})t^n.
$$
若 $p\nmid m$，差为零。这里使用的是[完整诱导子复形的精确特征差](52_moore_complexes_proper_subcomplexes_and_exact_betti_defect.md)，而不是只知道完整顶点集的同调有挠。

现在在求和公式中考察任意非空独立集 $D$。剩余图 $H_m-N[D]$ 使用的顶点严格少于原图，且它的任意诱导子图也都是原图的真诱导子图。故原复形的对应诱导子复形全部无挠，Hochster 公式表明该剩余图在全部特征中具有相同 Betti 多项式。于是求和式中只有空集 $D=\varnothing$ 的项能产生特征差，精确得到
$$
 \delta Q_{H_m}
 =
 \begin{cases}
 (u^{n-2}+u^{n-3})t^n,&p\mid m,\\
 0,&p\nmid m .
 \end{cases}
$$
对 $H_m$ 逐点加叶或采用任意全团分割加叶后，所得面环仍是由平方自由二次单项式定义的环，在所有域上 Cohen–Macaulay；但其全部总分次 Betti 表在且仅在 $p\mid m$ 时出现上述两处额外项。取 $m$ 为任意有限素数集合的乘积，就得到精确指定跳变特征的 Cohen–Macaulay 环。这些环的投射维数始终为 $n$，其正则度始终为 $\alpha(H_m)=3$（原旗复形为纯二维）。两种数值在改变特征时不变，末端 Betti 数也不变，但中间的自由模秩会变。这说明 Cohen–Macaulay、固定正则度乃至固定 type 都不能单独决定 Betti 表的底域独立性。

## 习题

<div data-mb-exercise="ch63-ex01">

令原图为一条边。按独立集 $D$ 的求和公式计算 $Q_H$，列出全部非零 Betti 数，并与两个变量平方及其乘积生成的理想商环对应。

</div>

<div data-mb-exercise="ch63-ex02">

原图为三点路径 $1-2-3$。逐个独立集写出相应邻域数与剩余图，并求得完整 $Q_H$ 多项式。

</div>

<div data-mb-exercise="ch63-ex03">

从 $Q_{K_n}$ 的系数公式计算 $n=4$ 的全部非零 Betti 数，求投射维数与正则度，并核对末端 Betti 数与原完全图的极大独立集计数一致。

</div>

<div data-mb-exercise="ch63-ex04">

取 $m=5$，先构造旗 Moore 复形，再在其补图上逐点加叶。计算最终面环的变量数、维数、投射维数、正则度，以及特征五相对于特征零的全部非零总分次 Betti 差。

</div>

<div data-mb-exercise="ch63-ex05">

证明第63.3节构造的 Betti 差不会出现在末端同调次数，也不会改变 Hilbert 分子。解释为何这不与 Cohen–Macaulay type 和 Hilbert 级数的特征独立性矛盾。

</div>
