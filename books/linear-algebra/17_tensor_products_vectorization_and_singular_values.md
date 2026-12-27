# 第十七章　两个独立方向怎样合在一个线性空间里

若把两组坐标简单接成一条长向量，只会得到两个原空间的直和，无法记录某个坐标在两个方向上的共同变化。张量积给每一对坐标各留一格，因此更适合双线性映射和矩阵的左右乘法。本章从这张坐标表证明张量积的通用性质，再用它检查 Kronecker 积的秩、奇异值和向量化的因子顺序。

## 17.1 为每一对基向量保留一个位置

在同一数域 $\mathbb F$ 上取有限维向量空间 $U,V$，基分别为 $(e_i)_{i\in I}$、$(f_j)_{j\in J}$。构造一个以 $e_i\otimes f_j$（$(i,j)\in I\times J$）为基的向量空间，定义
$$
u\otimes v=\sum_{i\in I}\sum_{j\in J}u_i v_j\,e_i\otimes f_j .
$$
这个规定对 $u,v$ 双线性。单个 $u\otimes v$ 称为简单张量；一般张量是简单张量的和，不必还能写成一个简单张量。

**定理 17.1（把双线性变成线性）。** 对任一双线性映射 $b:U\times V\to W$，存在唯一线性映射 $\widetilde b:U\otimes V\to W$，满足 $\widetilde b(u\otimes v)=b(u,v)$。因此这个构造不依赖于基，准确地说不同构造间有保持所有简单张量的唯一线性同构。

**证明。** 在基上指定 $\widetilde b(e_i\otimes f_j)=b(e_i,f_j)$，再线性扩张。双线性把 $b(u,v)$ 展成同一个双重求和，故条件成立，而任何满足者必须有同样的基值。用另一组基作构造，两个双线性映射各自经对方的线性图因子化；复合在所有简单张量上都是恒等，因此两映射互逆。

## 17.2 两个映射的秩相乘

给线性映射 $A:U\to U'$、$B:V\to V'$，由通用性质定义 $A\otimes B$，使 $(A\otimes B)(u\otimes v)=Au\otimes Bv$。基上的矩阵称为 Kronecker 积。

**定理 17.2（核、像与内积）。** 自然地有
$$
\begin{aligned}
\operatorname{im}(A\otimes B)&=(\operatorname{im}A)\otimes(\operatorname{im}B),\\
\ker(A\otimes B)&=(\ker A)\otimes V+U\otimes(\ker B).
\end{aligned}
$$
因而秩为两个秩之积。若各空间为实或复内积空间，取乘积内积，则非零奇异值恰为两个因子非零奇异值的所有乘积，含重数。

**证明。** 将 $U,V$ 各分为核与一个线性补空间，并把四个部分的基分别相乘。含某一核因素的三部分都被送到零；剩下部分的基则被送到由两个像的基组成的简单张量基，彼此独立且张成整个像。此处的子空间张量积确可放进环境张量积，因为可将各子空间的基延成环境基。两式及秩随即成立。

有内积时，令两组正交归一基的乘积仍为正交归一。这样简单张量之间的内积等于两个内积的乘积，故不依赖所选正交基。

实或复内积空间之间的线性映射 $T$ 所需的奇异向量，可以由[第十六章](16_polar_decomposition_and_nearest_orthogonal_matrices.md)的矩形极分解 $T=U_TP_T$ 构造。取 $P_T=(T^*T)^{1/2}$ 的一组正交归一特征基 $(v_i)$，将正特征值 $\sigma_i$ 排在前面。对应的 $v_i$ 属于 $(\ker T)^\perp$，故部分等距因子给出的 $u_i=U_Tv_i$ 彼此正交归一，且 $Tv_i=\sigma_i u_i$。把这些 $u_i$ 补成目标空间的正交归一基。其余 $v_i$ 属于 $\ker T$，都被 $T$ 送到零。这两组基便给出 $T$ 的矩形奇异值分解。若 $T=0$，则左右两组基可各自任取。

在 $A,B$ 上分别取这样的基。若两个右奇异向量的奇异值都为正，它们的张量积就被送到对应左向量的张量积乘 $\sigma_i(A)\sigma_j(B)$。含有任一零方向的右基张量被送到零。左右两边的乘积基仍正交归一。因此，按奇异值大小重排对应基向量后，就得到张量映射的奇异值分解。

## 17.3 列展开决定了哪一个因子在前

令 $X\in\mathbb F^{n\times m}$，把其列从左到右堆成 $\operatorname{vec}X$。设 $A\in\mathbb F^{p\times n}$、$B\in\mathbb F^{q\times m}$，则
$$
\operatorname{vec}(AXB^T)=(B\otimes A)\operatorname{vec}(X).
$$
这里是转置，不是共轭转置。理由是第 $j$ 列 $x_j$ 在列展开中占据 $f_j\otimes x_j$ 的位置；$Bf_j$ 的第 $\ell$ 个系数，正是右乘 $B^T$ 时旧第 $j$ 列进入新第 $\ell$ 列的系数。先按列标签选块，就应把作用在列标签的 $B$ 放前面。如果右乘改作 $B^*$，因子应改为 $\bar B\otimes A$。这不是换个书写习惯而已：次序或共轭弄错，会得到另一个线性映射。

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
