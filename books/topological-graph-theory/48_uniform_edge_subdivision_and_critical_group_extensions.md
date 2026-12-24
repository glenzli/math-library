# 第四十八章　每条边都细分成若干段：旧临界群怎样嵌进新临界群

在每条边上平均增加几个二度顶点，没有增加原图可独立绕行的圈数，但每个单位环流都要沿更长的路径行进。把原图的整数循环基搬到新图，会看到整个 Gram 矩阵恰好乘上同一个数。于是临界群的变化不只是生成树数乘上一项，而是每一个旧的不变量因子都跟着放大，连原来等于一而未必显眼的因子也开始产生新的循环群。本章还要把新旧群之间的两个自然映射写出来，弄清什么时候可以把新群理解为两个独立的部分。

## 48.1 复制环流与放大 Gram 矩阵

设 $G$ 是有限连通图，允许重边、自环。将其每条有向边替换为一致定向的 $k$ 段单位边链，得到图 $G_k$；其中 $k$ 为正整数，自环则成为同样段数的闭链。记 $\Lambda$ 为原图的整循环格，秩 $g=|E|-|V|+1$，取标准边点积。设整基的 Gram 矩阵为 $S$。

在新增的二度顶点处，流量守恒迫使两侧环流系数相同；故将原分量逐段复制给出 $\Lambda$ 与新图整循环格的同构。新点积对原向量的值为
$$
 (x,y)_k=k(x,y).
$$
新 Gram 矩阵便为 $kS$。根据[圈格的判别配对](43_integral_cycle_cut_discriminants_and_planar_anti_isometry.md)，原临界群与 $\Lambda^\#/\Lambda$ 同构，新临界群与放大点积下的对偶格模原格同构，其中原来的临界群配对恰是判别配对的负号。用原实空间表示新的对偶格，它就是 $(1/k)\Lambda^\#$。

**定理。** 若 $S$ 的全部正 Smith 不变量因子为 $d_1\mid\dots\mid d_g$，其中包含等于一的因子，则
$$
 K(G_k)\cong\bigoplus_{i=1}^{g}\mathbb Z/(kd_i)\mathbb Z,\qquad
 |K(G_k)|=k^g|K(G)|.
$$

**证明。** 用整数可逆矩阵 $P,Q$ 使 $PSQ=\operatorname{diag}(d_1,\ldots,d_g)$，便有 $P(kS)Q=\operatorname{diag}(kd_1,\ldots,kd_g)$。整除次序未变，而新判别群可写成 $\mathbb Z^g/(kS)\mathbb Z^g$。由圈格与临界群的同构得结论。树的循环格秩为零，两个群都平凡，公式采用空直和与空乘积约定。

## 48.2 两条自然正合列

令 $A=\Lambda^\#/\Lambda$，$A_k=(1/k)\Lambda^\#/\Lambda$，可定义
$$
 j:A\longrightarrow A_k,\quad [x]\longmapsto[x],
 \qquad
 q:A_k\longrightarrow A,\quad [x]\longmapsto[kx].
$$
第一条为包含映射诱导的单射；第二条为满射，因为 $x/k$ 是 $[x]$ 的原像。合成 $qj$ 恰为 $A$ 上乘 $k$ 的映射。第一条映射的余核为 $(1/k)\Lambda^\#/\Lambda^\#\cong\Lambda^\#/k\Lambda^\#$；第二条的核为 $(1/k)\Lambda/\Lambda\cong\Lambda/k\Lambda$。于是得到
$$
 0\longrightarrow A\xrightarrow{j}A_k\longrightarrow(\mathbb Z/k\mathbb Z)^g\longrightarrow0,
$$
$$
 0\longrightarrow(\mathbb Z/k\mathbb Z)^g\longrightarrow A_k\xrightarrow{q}A\longrightarrow0.
$$
这里两份看似相同的核或余核分别由原格与对偶格给出，不能不经说明就将它们当成同一个子群。

这两条列能否分裂，可以由原群的阶判断。若 $\gcd(k,|A|)=1$，则乘 $k$ 在 $A$ 上为自同构，$q$ 在 $j(A)$ 上正好是这个同构。因此 $j(A)$ 与 $\ker q$ 给出新群的直和，两条正合列都分裂。若 $\gcd(k,|A|)>1$，则 $g\ge1$，原群指数（所有元素阶的最小公倍数）为 $d_g$，新群指数为 $kd_g$。任何上述序列的分裂都会给 $A_k\cong A\oplus(\mathbb Z/k\mathbb Z)^g$，其指数应为 $\operatorname{lcm}(k,d_g)$，严格小于 $kd_g$，因为 $k,d_g$ 有共同素因子。矛盾说明两条列都不分裂。

## 48.3 包含映射怎样改变分数配对

旧群和新群在所述判别群模型中的临界配对分别为原点积取负后模整数、放大点积取负后模整数。因此对 $a,b\in A$，
$$
 \langle j(a),j(b)\rangle_{G_k}=k\langle a,b\rangle_G .
$$
这里等号在 $\mathbb Q/\mathbb Z$ 中成立，并不表示包含一定保留原配对。例如三角形每边分成两段，变成六边形。旧群的生成元自配对为 $2/3$，在新群中该嵌入元素的自配对变为 $1/3$。用六边形边差生成元的自配对 $5/6$ 也可核对：三阶子群的生成元是其两倍，故自配对为 $4\cdot5/6\equiv1/3\bmod\mathbb Z$。

## 习题

<div data-mb-exercise="ch48-ex01">

将五边形每条边分为三段。求两个临界群、两个自然映射所在的正合列，并判断是否分裂。

</div>

<div data-mb-exercise="ch48-ex02">

两个顶点之间有三条平行边。以第一、第二条边分别减去第三条，作为循环格的一组基。将每边分为四段，求新旧 Gram 矩阵、原不变量因子和新群。判断分裂。

</div>

<div data-mb-exercise="ch48-ex03">

一个三角形与一个四边形通过一条桥连接。将每边分为二段，求新群的阶及不变量因子。桥增加的二度顶点是否有独立贡献？

</div>

<div data-mb-exercise="ch48-ex04">

假设旧圈的长度为五，每边分为二段。利用配对放大式求嵌入后的生成元自配对，再用十边形的生成元核对。

</div>

<div data-mb-exercise="ch48-ex05">

假设一个图的循环 Gram 矩阵不变量因子为 $1,2,6$。分别将每边分为二段、五段，比较两个新群的指数及其对应的正合列是否分裂。

</div>
