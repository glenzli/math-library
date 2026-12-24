# 第一百七十一章　Hoffman–Wielandt 谱匹配定理

当正规矩阵发生扰动时，不仅单个特征值可能变化，整个谱点集合的排列也可能改变。例如复平面上的特征值没有自然的大小次序，因此不能在没有额外选择的情况下逐项比较两个特征值列表。本章通过两组酉特征基之间的双随机重叠矩阵，证明 Hoffman–Wielandt 谱匹配定理：对于正规矩阵，总可以找到一个特征值配对，使所有配对误差的平方和不超过矩阵扰动的 Frobenius 范数平方。之后我们考察 Hermitian 矩阵的有序配对及非正规失效例子。

## 171.1 两组特征基的距离公式

设 $A,B\in\mathbb C^{n\times n}$ 均正规，其中 $n\ge1$。由正规谱定理可分别选酉特征基 $(u_i)$、$(v_j)$，使
$$
Au_i=\alpha_i u_i,\qquad Bv_j=\beta_j v_j.
$$
两组特征值均按代数重数列出，不作复数大小排序。定义重叠系数
$$
p_{ij}=|u_i^*v_j|^2.
$$
由于两组都是整个空间的正交归一基，Parseval 恒等式给
$$
\sum_j p_{ij}=1,\qquad \sum_i p_{ij}=1.
$$
所以 $P=(p_{ij})$ 是双随机矩阵。这与第167章奇异向量重叠中的双次随机矩阵不同：此处正规方阵的两个特征基均完整，故行列和严格等于1。

**引理171.1。** Frobenius 距离满足
$$
\|A-B\|_F^2=\sum_{i,j=1}^n p_{ij}|\alpha_i-\beta_j|^2.
\tag{171.1}
$$

**证明。** 由酉不变性与迹展开，
$$
\|A-B\|_F^2
=\operatorname{tr}(A^*A)+\operatorname{tr}(B^*B)
-2\operatorname{Re}\operatorname{tr}(A^*B).
$$
正规谱分解给
$$
\operatorname{tr}(A^*A)=\sum_i|\alpha_i|^2,\qquad
\operatorname{tr}(B^*B)=\sum_j|\beta_j|^2.
$$
进一步 $A^*=\sum_i\overline{\alpha_i}u_i u_i^*$ 和 $B=\sum_j\beta_j v_jv_j^*$，由秩一矩阵乘积的迹公式，
$$
\operatorname{tr}(A^*B)=\sum_{i,j}\overline{\alpha_i}\beta_j p_{ij}.
$$
利用 $P$ 行列和恰为1，可将前两个平方和分别写成 $\sum_{i,j}|\alpha_i|^2p_{ij}$ 和 $\sum_{i,j}|\beta_j|^2p_{ij}$。代入并按复数距离平方展开，恰为 (171.1)。$\square$

这个公式把矩阵 Frobenius 距离表示成复数谱点之间距离平方的加权和。权重并不是某个特征值本身的概率分布，而是两组正交特征基之间的方向重叠。

## 171.2 从双随机权重选择一份匹配

**定理171.2（Hoffman–Wielandt 定理）。** 对任意两个同型正规矩阵 $A,B$，存在排列 $\pi\in S_n$ 使
$$
\sum_{i=1}^n|\alpha_i-\beta_{\pi(i)}|^2\le\|A-B\|_F^2.
\tag{171.2}
$$

**证明。** 第25章的双随机多面体定理表明，双随机矩阵是排列矩阵的凸组合。故存在有限组排列 $\pi_1,\ldots,\pi_m$ 及非负系数 $\theta_\ell$，满足 $\sum_\ell\theta_\ell=1$，且
$$
p_{ij}=\sum_{\ell=1}^m\theta_\ell
\boldsymbol 1_{\{j=\pi_\ell(i)\}}.
$$
代入 (171.1) 即得
$$
\|A-B\|_F^2=
\sum_{\ell=1}^m\theta_\ell
\left(\sum_{i=1}^n|\alpha_i-\beta_{\pi_\ell(i)}|^2\right).
$$
右边是有限个配对代价的凸组合，故其中至少有一个代价不超过该平均值。取对应的排列便得 (171.2)。$\square$

这个证明不需要构造所有排列中的最优排列。凸组合中的某一个排列足以给出上界。如果需要实际匹配，则可另行解代价矩阵 $C_{ij}=|\alpha_i-\beta_j|^2$ 的最小权完美匹配问题；定理保证它的最优代价不超过原矩阵扰动平方。

## 171.3 Hermitian 特征值的有序匹配

当 $A,B$ 均 Hermitian 时，特征值为实数，可约定
$$
\alpha_1\ge\cdots\ge\alpha_n,\qquad
\beta_1\ge\cdots\ge\beta_n.
$$

**推论171.3。** 对以上有序特征值，有
$$
\sum_{i=1}^n|\alpha_i-\beta_i|^2\le\|A-B\|_F^2.
\tag{171.3}
$$

**证明。** 由于任意配对代价平方和等于
$$
\sum_i\alpha_i^2+\sum_i\beta_i^2-2\sum_i\alpha_i\beta_{\pi(i)},
$$
最小化代价等价于最大化最后的乘积和。若某个排列使 $i<j$ 但 $\beta_{\pi(i)}<\beta_{\pi(j)}$，交换这两项将乘积和改变量记为
$$
(\alpha_i-\alpha_j)(\beta_{\pi(j)}-\beta_{\pi(i)})\ge0.
$$
通过不断交换逆序项，可将配对中的 $\beta$ 按非增序排回；乘积和不会下降，因此排序配对具有最小平方代价。定理171.2保证存在某个代价不超过 $\|A-B\|_F^2$ 的排列，排序配对的代价更不大于它，故得 (171.3)。$\square$

注意实谱排序适用于 Hermitian 矩阵，不会要求特征值非负。即使存在负特征值，排序交换证明仍然只使用两序列各自非增。

## 171.4 固定正规谱的最小酉轨道距离

**命题171.4。** 对同型正规矩阵 $A,B$，
$$
\min_{U^*U=I}\|A-UBU^*\|_F^2
=\min_{\pi\in S_n}\sum_{i=1}^n|\alpha_i-\beta_{\pi(i)}|^2.
\tag{171.4}
$$

**证明。** 对任意酉矩阵 $U$，$UBU^*$ 仍正规且其特征值与 $B$ 相同，由定理171.2知右端是 $\|A-UBU^*\|_F^2$ 的下界。反过来选右端的一个最优排列 $\pi$（有限集合上最小值必达到）。令 $U$ 将 $v_{\pi(i)}$ 映到 $u_i$，因它将一组正交归一基对应到另一组正交归一基，故为酉矩阵。于是 $UBU^*$ 在基 $(u_i)$ 中的对角元素为 $\beta_{\pi(i)}$，而 $A$ 在同基中对角元素 $\alpha_i$，故距离平方恰为所选最优代价。得到等号。$\square$

正规矩阵与一般矩阵不同，在酉共轭下可以匹配完整的特征基。因此固定正规谱的最小 Frobenius 距离问题恰好还原成有限个复平面谱点之间的匹配问题；对于 Hermitian 矩阵，甚至只需排序配对。

## 171.5 非正规矩阵的失效

取
$$
A=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
B=\begin{pmatrix}0&1\\\varepsilon&0\end{pmatrix},
\qquad 0<\varepsilon<1.
$$
两矩阵都非正规（对 $A$ 及 $B$ 比较各自 $T^*T$ 与 $TT^*$ 即可）。$A$ 的特征值为两个零，而 $B$ 的特征值为 $\pm\sqrt{\varepsilon}$。任何配对的平方代价均为
$$
|\sqrt{\varepsilon}|^2+|-\sqrt{\varepsilon}|^2=2\varepsilon.
$$
与此同时 $\|A-B\|_F^2=\varepsilon^2$。因为 $2\varepsilon>\varepsilon^2$，(171.2) 不成立。这表明正规性是本定理不可简单省略的前提：非正规的特征值可能对很小的 Frobenius 扰动发生平方根量级的偏移。

## 习题

<div data-mb-exercise="ch171-ex01">

**171.1** 对正规对角矩阵 $A=\operatorname{diag}(1+i,\,2-i)$、$B=\operatorname{diag}(2-i,\,1+i)$，求原 Frobenius 距离平方及最优谱点配对代价。

</div>

<div data-mb-exercise="ch171-ex02">

**171.2** 设 $A=\operatorname{diag}(3,1)$，$B=Q\operatorname{diag}(2,0)Q^{\mathsf T}$，其中 $Q=\frac15\begin{pmatrix}3&-4\\4&3\end{pmatrix}$。计算双随机重叠矩阵、Frobenius 距离平方和排序配对代价。

</div>

<div data-mb-exercise="ch171-ex03">

**171.3** 对实数列 $\alpha=(4,1,-2)$、$\beta=(3,0,-1)$，计算非增排序配对的平方代价，再与反序配对代价比较，说明交换排序如何减少代价。

</div>

<div data-mb-exercise="ch171-ex04">

**171.4** 设正规矩阵 $A,B$ 的特征值集合按重数相同，证明存在酉矩阵 $U$ 使 $A=UBU^*$，并说明正规性在该结论中为何重要。

</div>

<div data-mb-exercise="ch171-ex05">

**171.5** 对本章非正规例子取 $\varepsilon=1/100$，求最小谱匹配误差的平方根及 Frobenius 扰动范数，验证 Hoffman–Wielandt 界确实失败。

</div>
