# 第二百九十三章　拟阵基的行列式测度与实稳定性：为什么矩阵投影可以同时编码大量基之间的竞争关系？

对于实可表示拟阵，其基由一个矩阵的非零最大子式决定。若给每个基赋以相应行列式平方和元素权重的乘积，就可以将所有基的总权重压缩为一个小矩阵行列式。进一步，该行列式多项式具有实稳定性，基的随机选择具有明显的负相关结构：两个元素同时出现的概率可以由一个投影矩阵的二阶主子式计算。本章将这些联系通过 Cauchy–Binet 公式、行列式换元和简单的复数内积论证完整导出。

## 293.1 基多项式的行列式表示

设 $A$ 是满行秩的实矩阵，大小为 $r\times n$，其中 $1\le r\le n$。记第 $i$ 列为 $a_i$，基指标集为所有满足 $|I|=r$ 且 $\det A_I\ne0$ 的 $I\subseteq[n]$，$A_I$ 为由这些列组成的方阵。取各元素正权重 $w_i>0$，定义基权
$$
 q(I)=(\det A_I)^2\prod_{i\in I}w_i .
$$
非基的对应权为零。记 $W=\operatorname{diag}(w_1,\ldots,w_n)$，则由 Cauchy–Binet 公式，
$$
 Z(w)=\sum_{|I|=r}q(I)=\det(AWA^{\mathsf T}).
 \tag{293.1}
$$
这是因为乘积矩阵的每一个阶数为 $r$ 的选列子式与选行子式之积恰为 $(\det A_I)^2\prod_{i\in I}w_i$。矩阵 $M=AWA^{\mathsf T}$ 正定：对非零向量 $v\in\mathbb R^r$，
$$
 v^{\mathsf T}Mv=\sum_i w_i|a_i^{\mathsf T}v|^2>0,
$$
其中严格性来自 $A$ 满行秩。故 $Z(w)>0$，可将 $q(I)/Z(w)$ 作为随机基 $B$ 的概率。

若 $A$ 为满行秩的全一模矩阵，即所有方子式均为 $0,\pm1$，则对每个基 $I$ 有 $(\det A_I)^2=1$。此时随机基的权仅为各元素权的乘积；特别取 $w_i=1$ 时，就是该矩阵拟阵的均匀随机基。一般实可表示拟阵的任意实矩阵表示不必具有这一等权性质，所以不能仅因为可表示便声称它的均匀基分布必有下述所有行列式性质。

## 293.2 实稳定性

考虑多元多项式
$$
 P(z_1,\ldots,z_n)=\det\left(\sum_{i=1}^n z_i a_i a_i^{\mathsf T}\right).
$$
由式 (293.1) 的多项式恒等式，它是齐次的 $r$ 次多重仿射多项式，系数非负，其中每个非零单项式恰对应一个基，系数为其最大子式平方。

**定理。** 该多项式实稳定：当全部 $\operatorname{Im}z_i>0$ 时，有 $P(z)\ne0$。

**证明。** 设 $M(z)=\sum_i z_i a_i a_i^{\mathsf T}$。若它奇异，则存在非零复向量 $v\in\mathbb C^r$ 使 $M(z)v=0$。以共轭转置 $v^*$ 左乘得到
$$
 0=v^*M(z)v=\sum_i z_i|a_i^{\mathsf T}v|^2.
$$
取虚部，
$$
 0=\sum_i(\operatorname{Im}z_i)|a_i^{\mathsf T}v|^2.
$$
每个系数严格正，故所有 $a_i^{\mathsf T}v$ 均为零。列向量张成实空间 $\mathbb R^r$，也张成其复化空间 $\mathbb C^r$；因此 $v=0$，矛盾。证毕。

这给出一组具体的实稳定多项式，而不是断言任意拟阵的未经加权基生成多项式都是实稳定的。全一模表示之所以重要，恰是因为它能把系数统一成基的共同单位权。

## 293.3 投影矩阵与全部包含概率

给定正权重，令 $C=AW^{1/2}$，于是 $M=CC^{\mathsf T}$。定义 $n\times n$ 的矩阵
$$
 K=C^{\mathsf T}(CC^{\mathsf T})^{-1}C .
 \tag{293.2}
$$
它是实对称的，且
$$
 K^2=C^{\mathsf T}M^{-1}(CC^{\mathsf T})M^{-1}C=K .
$$
故它是到 $C$ 的行空间的正交投影，秩为 $r$。特征值全在 $\{0,1\}$，从而 $0\le K_{ii}\le1$、$\sum_i K_{ii}=r$。

**定理（包含概率）。** 对任意 $S\subseteq[n]$，随机基 $B$ 满足
$$
 \mathbb P(S\subseteq B)=\det K_{S,S},
 \tag{293.3}
$$
其中 $K_{S,S}$ 为相应主子矩阵，空矩阵行列式按一计。

**证明。** 引入变量 $t_i$，将各权替换为 $w_i(1+t_i)$。分子分母同用式 (293.1) 得
$$
 \begin{aligned}
 \mathbb E\prod_{i\in B}(1+t_i)
 &=\frac{\det(M+C\operatorname{diag}(t)C^{\mathsf T})}{\det M}\\
 &=\det(I_r+M^{-1}C\operatorname{diag}(t)C^{\mathsf T})\\
 &=\det(I_n+K\operatorname{diag}(t)).
 \end{aligned}
 \tag{293.4}
$$
最后一步用 Sylvester 行列式恒等式 $\det(I+UV)=\det(I+VU)$（可以对块矩阵 $\left[\begin{smallmatrix}I&U\\-V&I\end{smallmatrix}\right]$ 从两个不同单位对角块消元求行列式来证明）。

左侧通过展开乘积，$\prod_{i\in S}t_i$ 的系数为 $\mathbb P(S\subseteq B)$。右侧按列多重线性展开，每一列选择单位矩阵的对应列或 $t_i K$ 的对应列。当恰选择集合 $S$ 中的后一类列时，沿其他单位列展开行列式，剩余行、列皆为 $S$，且符号为正（删除相同索引的行列），得到系数 $\det K_{S,S}$。逐项比较系数即得式 (293.3)。证毕。

本证明不仅求出一个元素出现的概率 $K_{ii}$，也统一求得任意多个指定元素同时出现的概率。若 $|S|>r$，其概率必为零，而 $K$ 的秩为 $r$ 也保证相应行列式为零。

## 293.4 两点负相关与三元素例子

取不同的 $i,j$，令 $X_i=\mathbf 1_{\{i\in B\}}$。式 (293.3) 给
$$
 \mathbb E X_i=K_{ii},\qquad
 \mathbb E X_iX_j=K_{ii}K_{jj}-K_{ij}^2.
$$
因此
$$
 \operatorname{Cov}(X_i,X_j)=-K_{ij}^2\le0.
 \tag{293.5}
$$
等号恰当 $K_{ij}=0$。这明确说明矩阵型基分布具有两点负相关；更一般的负关联命题涉及任意两个不交元素集上的单调函数，本式本身还没有证明该强性质。

考虑矩阵
$$
 A=\begin{pmatrix}1&0&1\\0&1&1\end{pmatrix},\qquad W=I_3.
$$
三个二元列子集的行列式都为 $\pm1$，因此三个基等可能。计算 $M=\left[\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right]$，得到
$$
 K=\frac13\begin{pmatrix}2&-1&1\\-1&2&1\\1&1&2\end{pmatrix}.
$$
每个元素的包含概率均为 $2/3$，每对的联合包含概率为 $(4-1)/9=1/3$，恰好吻合直接计数。协方差均为 $-1/9$，也等于式 (293.5) 给出的 $-(1/3)^2$。

## 习题

<div data-mb-exercise="ch293-ex01">

取 $A=(1,2,3)$、$w=(1,1,1)$，写出所有秩一基的概率和矩阵 $K$。解释为什么这个可表示拟阵的随机基不等于均匀随机基。

</div>

<div data-mb-exercise="ch293-ex02">

设 $A$ 为满行秩 $r\times n$ 实矩阵，$w_i>0$。证明式 (293.2) 的核矩阵 $K$ 的行空间和 $C$ 的行空间相同，并核对 $\operatorname{tr}K=r$。

</div>

<div data-mb-exercise="ch293-ex03">

对第 293.4 节三元素例，计算 $\det K_{\{1,3\},\{1,3\}}$ 和 $\det K$，解释这两个数的概率含义。

</div>

<div data-mb-exercise="ch293-ex04">

由式 (293.5) 以及 $K^2=K$，证明固定一个元素 $i$ 时，
$$
 \sum_{j\ne i}\operatorname{Cov}(X_i,X_j)
 =-\operatorname{Var}(X_i).
$$
再用随机基总是含有 $r$ 个元素解释同一等式为何也可由常数和推出。

</div>

<div data-mb-exercise="ch293-ex05">

在实稳定性证明中，如果只假设每个 $\operatorname{Im}z_i\ge0$，结论是否还必然成立？给出一个反例，并指出严格正虚部用于哪一步。

</div>
