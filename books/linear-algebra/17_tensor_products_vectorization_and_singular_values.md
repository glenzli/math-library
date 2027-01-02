# 第十七章　张量积、Kronecker 积与向量化

向量空间的直和容纳两个独立的向量分量，而张量积刻画双线性映射。本章采用有限维空间的基对构造张量积并证明其泛性质，再研究线性映射的张量积、Kronecker 积的秩与奇异值，以及矩阵向量化公式。

## 17.1 张量积的构造及泛性质

在同一数域 $\mathbb F$ 上取有限维向量空间 $U,V$，基分别为 $(e_i)_{i\in I}$、$(f_j)_{j\in J}$。构造一个以 $e_i\otimes f_j$（$(i,j)\in I\times J$）为基的向量空间，定义
$$
u\otimes v=\sum_{i\in I}\sum_{j\in J}u_i v_j\,e_i\otimes f_j .
$$
上述定义关于 $u,v$ 双线性。单个 $u\otimes v$ 称为简单张量；一般张量是有限个简单张量的和，但未必为简单张量。

**定理 17.1（张量积的泛性质）。** 对任一双线性映射 $b:U\times V\to W$，存在唯一线性映射 $\widetilde b:U\otimes V\to W$，满足 $\widetilde b(u\otimes v)=b(u,v)$。因此这个构造不依赖于基，准确地说不同构造间有保持所有简单张量的唯一线性同构。

**证明。** 在基上指定 $\widetilde b(e_i\otimes f_j)=b(e_i,f_j)$，再作线性延拓。由双线性，$b(u,v)$ 等于同一双重求和，故条件成立，任何满足条件的线性映射在基上的取值均相同。用另一组基作构造，由泛性质，两个构造之间各有一个保持简单张量的线性映射；复合在所有简单张量上都是恒等，因此两映射互逆。

## 17.2 张量积的核、像与奇异值

给线性映射 $A:U\to U'$、$B:V\to V'$，由通用性质定义 $A\otimes B$，使 $(A\otimes B)(u\otimes v)=Au\otimes Bv$。基上的矩阵称为 Kronecker 积。

**定理 17.2（核、像与内积）。** 自然地有
$$
\begin{aligned}
\operatorname{im}(A\otimes B)&=(\operatorname{im}A)\otimes(\operatorname{im}B),\\
\ker(A\otimes B)&=(\ker A)\otimes V+U\otimes(\ker B).
\end{aligned}
$$
因而秩为两个秩之积。若各空间为实或复内积空间，取乘积内积，则非零奇异值恰为两个因子非零奇异值的所有乘积，含重数。

**证明。** 将 $U,V$ 各分为核与一个线性补空间，并将两组分解中的基向量分别作张量积，得到四个子空间的基。至少含一个核因子的三个子空间均被映为零；其余子空间的基的像由两个像空间的基向量的张量积构成，彼此独立且张成整个像。此处的子空间张量积可自然嵌入原空间的张量积中，因为可将各子空间的基延成环境基。由此得到核、像的公式及秩的乘积公式。

有内积时，令两组标准正交基的乘积仍为标准正交基。这样简单张量之间的内积等于两个内积的乘积，故不依赖所选正交基。

实或复内积空间之间的线性映射 $T$ 所需的奇异向量，可以由[第十六章](16_polar_decomposition_and_nearest_orthogonal_matrices.md)的矩形极分解 $T=U_TP_T$ 构造。取 $P_T=(T^*T)^{1/2}$ 的一组标准正交特征基 $(v_i)$，将正特征值 $\sigma_i$ 排在前面。对应的 $v_i$ 属于 $(\ker T)^\perp$，故部分等距因子给出的 $u_i=U_Tv_i$ 构成标准正交组，且 $Tv_i=\sigma_i u_i$。将这些 $u_i$ 扩充为陪域的标准正交基。其余 $v_i$ 属于 $\ker T$，均被 $T$ 映为零。这两组基便给出 $T$ 的矩形奇异值分解。若 $T=0$，则左右两组基可各自任取。

在 $A,B$ 上分别取这样的基。若两个右奇异向量的奇异值都为正，其张量积的像等于相应左奇异向量的张量积乘以 $\sigma_i(A)\sigma_j(B)$。至少含一个零奇异值方向的右基张量均映为零。左右两组乘积基均为标准正交基。因此，按奇异值大小重排对应基向量后，就得到张量映射的奇异值分解。

## 17.3 矩阵向量化与 Kronecker 积

令 $X\in\mathbb F^{n\times m}$，把其列从左到右堆成 $\operatorname{vec}X$。设 $A\in\mathbb F^{p\times n}$、$B\in\mathbb F^{q\times m}$，则
$$
\operatorname{vec}(AXB^T)=(B\otimes A)\operatorname{vec}(X).
$$
这里是转置，不是共轭转置。理由是第 $j$ 列 $x_j$ 在列展开中占据 $f_j\otimes x_j$ 的位置；$Bf_j$ 的第 $\ell$ 个系数，正是右乘 $B^T$ 时旧第 $j$ 列进入新第 $\ell$ 列的系数。按列顺序向量化时，作用于列索引的 $B$ 是 Kronecker 积的第一个因子。如果右乘改作 $B^*$，因子应改为 $\bar B\otimes A$。因此因子次序及是否取共轭由所用向量化约定和右乘矩阵决定。

## 习题

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 在 $\mathbb R^2\otimes\mathbb R^2$ 中，证明 $e_1\otimes f_1+e_2\otimes f_2$ 不是简单张量。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 若 $A:\mathbb R^3\to\mathbb R^2$ 的秩为二，$B:\mathbb R^4\to\mathbb R^2$ 的秩为一，计算 $A\otimes B$ 的秩和核维数，并解释两个核项的交。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 若 $A,B$ 的正奇异值分别为 $3,1$ 与 $4,2$，写出张量积的全部正奇异值及其算子范数。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 取 $A=(1,2)$、$X=\bigl(\begin{smallmatrix}1&0&2\\3&-1&1\end{smallmatrix}\bigr)$、$B=\bigl(\begin{smallmatrix}0&1&1\\1&1&0\end{smallmatrix}\bigr)$。用原式与列展开两种办法算 $AXB^T$。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 给一维复数反例，说明在 $AXB^*$ 的列展开式中若遗漏对 $B$ 的共轭，结果会不同。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
