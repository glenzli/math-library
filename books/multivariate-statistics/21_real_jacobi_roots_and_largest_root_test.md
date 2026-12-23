# 第二十一章　最大的典型相关多大才算异常：实 Jacobi 根

上一章把一整组平方典型相关压成了一个行列式比。这个比值适合整体检验，但不能区分“只有一个方向很强”和“许多方向各强一点”。如果关心最大的一项，就必须知道各根是怎么一起分布的，不应把它们当作几次独立的 Beta 抽样。本章从两份高斯散布出发，先给出整张归一化矩阵的密度，再把它拆成方向和根。最后选一个很小的参数组合，精确算出最大根概率，以便实际核对本章密度如何变成一个检验门槛。

## 21.1　从三角坐标推回散布矩阵

沿用[第二十章](20_null_cca_projection_and_exact_wilks.md)的双 Wishart 模型，在本章要求 $p\ge q$ 且 $\nu=m-p\ge q$，因此 $A,B$ 都几乎必然正定。先把要用的 Wishart 密度从高斯构造推出，避免把矩阵密度和特征根密度混用。对实对称矩阵，以其上三角独立坐标的 Lebesgue 测度为基准。

**引理 21.1（实 Wishart 密度）。** 若 $Z$ 为 $r\times q$ 的独立标准正态矩阵、$r\ge q$，则 $W=Z^\mathsf TZ$ 在正定锥上有密度
$$
w\longmapsto \mathrm{const}\,(\det w)^{(r-q-1)/2}\exp[-\operatorname{tr}(w)/2].
\tag{21.1}
$$

**证明。** 对 $Z$ 的列作 Gram–Schmidt，得到上三角 $R$，使 $W=R^\mathsf T R$、对角元 $R_{jj}>0$。给定前 $j-1$ 列，在它们生成的正交列上，新列的投影坐标是独立标准正态；与这些坐标独立的余空间分量平方长度服从 $\chi^2_{r-j+1}$。这个联合条件律不依赖此前列，故逐列得到三角坐标的联合密度
$\mathrm{const}\,\prod_j R_{jj}^{r-j}\exp[-\operatorname{tr}(R^\mathsf TR)/2]$。

再将每一列 $j$ 的 $R$ 坐标换成 $W_{1j},\ldots,W_{jj}$。给定前列，前 $j-1$ 项由 $R$ 左上角的 $(j-1)$ 阶三角块的转置作用于本列上段，Jacobian 为 $\prod_{i<j}R_{ii}$；最后的对角项是本列平方和，对 $R_{jj}$ 的导数为 $2R_{jj}$，其余输出不含 $R_{jj}$。各列依序给总因子 $2^q\prod_j R_{jj}^{q-j+1}$。将原密度除以该因子，余下 $\prod_j R_{jj}^{r-q-1}=(\det W)^{(r-q-1)/2}$，即得 (21.1)。

## 21.2　先得到矩阵 Beta，再得到 Jacobi 根

设 $a=(p-q-1)/2$、$b=(\nu-q-1)/2$。由联合密度 (21.1)，$A,B$ 分别带因子 $(\det A)^a,(\det B)^b$，指数只依赖 $\operatorname{tr}(A+B)$。

**定理 21.2（矩阵比值与有序根的密度）。** 在上述条件下，$S=A+B$ 与 $C=S^{-1/2}AS^{-1/2}$ 相互独立；$C$ 的密度在 $0\prec C\prec I$ 上正比于
$$
(\det C)^a(\det(I-C))^b .
\tag{21.2}
$$
其次，按 $\lambda_1>\cdots>\lambda_q$ 降序排列的根，在 $1>\lambda_1>\cdots>\lambda_q>0$ 上的联合密度正比于
$$
\prod_{i=1}^q \lambda_i^{a}(1-\lambda_i)^b
  \prod_{1\le i<j\le q}(\lambda_i-\lambda_j).
\tag{21.3}
$$
这是这里所用归一化的实 Jacobi 密度。

**证明。** 从 $(A,B)$ 换到 $(S,A)$ 的整体 Jacobian 绝对值是一。固定 $S$ 后，由 $A=S^{1/2}CS^{1/2}$ 换回 $C$：将 $S$ 旋转成对角，若其特征值为 $s_1,\ldots,s_q$，对角坐标 $C_{ii}$ 乘 $s_i$，上三角坐标 $C_{ij}$ 乘 $\sqrt{s_is_j}$，合起来是 $(\det S)^{(q+1)/2}$。即使 $S$ 也变化，总 Jacobian 仍是这个数，因为整体导数对 $(S,C)$ 按块三角，$S$ 自身的块为单位。于是联合密度拆成
$$
\bigl[(\det S)^{(p+\nu-q-1)/2}e^{-\operatorname{tr}(S)/2}\bigr]
\bigl[(\det C)^a(\det(I-C))^b\bigr].
$$
支撑恰是 $S\succ0,\ 0\prec C\prec I$ 的直积，两个因子归一化后给出独立性与 (21.2)。

再写 $C=U\operatorname{diag}(\lambda)U^\mathsf T$，$U$ 正交。重复根集合是判别式为零的集合，在对称矩阵空间上是零测集。对不同根，在局部正交坐标 $\Omega=U^\mathsf T dU$（反对称）中，$U^\mathsf T dC U=d\operatorname{diag}(\lambda)+[\Omega,\operatorname{diag}(\lambda)]$。故对角微分是 $d\lambda_i$，每个上三角微分是 $(\lambda_j-\lambda_i)\Omega_{ij}$。从而体积因子带一份 $\prod_{i<j}|\lambda_i-\lambda_j|$；排序已选定，特征向量的正负号只引入与根无关的倍数。正交方向用不变体积计量，而 (21.2) 只依赖根；积分掉方向即得 (21.3)。

乘积 $\prod_{i<j}(\lambda_i-\lambda_j)$ 是根之间的耦合，说明“每个根都在零与一之间”不等于“各根独立”。若 $q=1$，这个乘积为空，密度就退化为第二十章的一元 Beta。若 $p<q$，则 $A$ 有确定的零根、矩阵密度不适用；只要同一问题交换两组后满足条件，可以改用较小维数计算非零根。

## 21.3　从有序密度算出最大的根

设 $f_{\rm ord}$ 是 (21.3) 归一化后的有序密度。最大根的零分布是在整个有序区域上再加 $\lambda_1\le x$ 后的积分：
$$
\Pr_{H_0}(\lambda_1\le x)
=\int_{0<\lambda_q<\cdots<\lambda_1\le x} f_{\rm ord}(\lambda)\,d\lambda .
$$
检验观察到的最大根时要看**上尾**，与上一章 $\Lambda$ 的低尾方向对应。密度存在消除了分位点上的原子，这里不必靠随机化处理并列。

**例 21.3（两根时的一个精确答案）。** 取 $q=2,p=\nu=3$（若均值未知，则 $n=7$）。两端指数 $a=b=0$，有序密度为 $6(\lambda_1-\lambda_2)$，因为
$\int_0^1\int_0^u (u-v)\,dv\,du=1/6$。于是给定 $0\le x\le1$，
$$
\Pr_{H_0}(\lambda_1\le x)
=6\int_0^x\int_0^u (u-v)\,dv\,du=x^3.
$$
样本最大平方相关若为 $0.95$，相应的精确上尾概率是 $1-0.95^3$，并不小到足以在 $5\%$ 水平拒绝；这个水平的门槛是 $0.95^{1/3}$。在这个近饱和的小样本例中，不必假设真有关联，也可能看到很高的样本根。

更高维或其他参数下，积分一般不再是这一条幂函数；在适当的大维比例下的最大根近似见 [Johnstone（2008）](https://pmc.ncbi.nlm.nih.gov/articles/PMC2821031/)。本章例子的精确校准仍要求第二十章的独立高斯块零模型。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 对 $q=2$，直接列出从 $R=(r_{11},r_{12},r_{22})$ 到 $W=(W_{11},W_{12},W_{22})$ 的坐标公式，核对引理 21.1 中的 Jacobian。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 取 $q=1$，从 (21.3) 写出 $\lambda_1$ 的两个 Beta 参数。用一维两个独立 $\chi^2$ 的比值核对。若把 $\Lambda_{\mathrm{CCA}}$ 写成 $1-\lambda_1$，两个参数怎样变换？

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 在例 21.3 中，求间隙 $G=\lambda_1-\lambda_2$ 的密度和 $\Pr(G\le\varepsilon)$，其中 $0\le\varepsilon\le1$。两根很近的概率是 $\varepsilon$ 级还是 $\varepsilon^2$ 级？

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 若 $p=\nu$，说明 $C$ 与 $I-C$ 同分布。对有序根，这意味着哪两组数同分布？据此给 $\mathbb E\operatorname{tr}(C)$。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 在 $q=2,p=4,\nu=2$ 的模型中，写出 $a,b$。当较大根在 $(0,1)$ 内远离端点、另一根向零趋近时，密度关于较小根的主阶是多少？若让较大根趋向一，而较小根固定在内部，端点奇性可积吗？指出哪个原始矩阵只刚好达到正定所需自由度。

</div>
