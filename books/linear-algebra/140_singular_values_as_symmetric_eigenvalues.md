# 第一百四十章　奇异值的对称增广表示与残差界

奇异值通常通过矩阵 $A^{\mathsf T}A$ 的非负特征值的平方根得到，这是由奇异值分解直接得到的表示。然而构造 Gram 矩阵可能放大最大与最小正奇异值之间的相对尺度差异，而且左右奇异向量的关系未在 Gram 矩阵中同时显式表示。另一种方法是构造一个对称分块矩阵，使每个正奇异值直接作为一个正特征值出现，并与其相反数配对出现。本章证明这种增广矩阵的完整谱结构、左右奇异向量的对应关系以及对近似奇异值和奇异向量的残差证书。

## 140.1 Gram 矩阵的谱与条件数

设 $A\in\mathbb R^{m\times n}$，秩为 $r$。正奇异值按非增顺序写作 $\sigma_1\ge\cdots\ge\sigma_r>0$。由奇异值分解，$A^{\mathsf T}A$ 的全部特征值为
$$
\sigma_1^2,\ldots,\sigma_r^2,
\underbrace{0,\ldots,0}_{n-r\text{ 个}}.
$$
若 $A$ 列满秩（此时 $m\ge n$，$r=n$），$A^{\mathsf T}A$ 正定，且
$$
\kappa_2(A^{\mathsf T}A)
=\frac{\sigma_1^2}{\sigma_n^2}
=\left(\frac{\sigma_1}{\sigma_n}\right)^2.
\tag{140.1}
$$
对可逆方阵，括号中的量就是 $\kappa_2(A)$；对列满秩矩形矩阵，它等于 $\|A\|_2\|A^\dagger\|_2$。若 $r<n$（包括行满秩的宽矩阵），则 $A^{\mathsf T}A$ 奇异，不能把普通可逆条件数当成有限值；若 $r>0$，仍可单独讨论正奇异值之比。

公式 (140.1) 并不意味着平方谱的计算结果一定不准确，而是说明平方后最大与最小正谱值之比等于原正奇异值之比的平方。因此小奇异值的数值计算需要特别考虑精度。

## 140.2 对称增广矩阵

构造实对称方阵
$$
\mathcal A=\begin{pmatrix}
0_{m\times m}&A\\
A^{\mathsf T}&0_{n\times n}
\end{pmatrix}.
\tag{140.2}
$$
它作用在 $\mathbb R^m\oplus\mathbb R^n$ 上，将 $(u,v)$ 变为 $(Av,A^{\mathsf T}u)$。

**定理 140.1（增广矩阵的谱）。** 矩阵 $\mathcal A$ 的特征值按重数计为
$$
\sigma_1,\ldots,\sigma_r,\quad
-\sigma_1,\ldots,-\sigma_r,\quad
\underbrace{0,\ldots,0}_{m+n-2r\text{ 个}}.
\tag{140.3}
$$
如果 $Av_i=\sigma_i u_i,\ A^{\mathsf T}u_i=\sigma_i v_i$ 是一对单位奇异向量，则 $(u_i,v_i)^{\mathsf T}/\sqrt2$ 和 $(u_i,-v_i)^{\mathsf T}/\sqrt2$ 分别为 $\mathcal A$ 对应 $\sigma_i,-\sigma_i$ 的单位特征向量。

**证明。** 用 $A$ 的奇异值分解取两组正交归一奇异向量 $\{u_i\}_{i=1}^r,\{v_i\}_{i=1}^r$，各自满足所给的两条奇异向量方程。将它们代入 $\mathcal A$ 的作用，
$$
\mathcal A\binom{u_i}{v_i}
=\binom{\sigma_i u_i}{\sigma_i v_i}
=\sigma_i\binom{u_i}{v_i},
\quad
\mathcal A\binom{u_i}{-v_i}
=-\sigma_i\binom{u_i}{-v_i}.
$$
归一化后这 $2r$ 个向量正交归一，因为两组奇异向量分别正交归一，且同一 $i$ 的正负组合内积为 $(1-1)/2=0$。对零特征值，任意 $(u,v)$ 在 $\ker\mathcal A$ 中当且仅当 $A^{\mathsf T}u=0,\ Av=0$，故
$$
\ker\mathcal A=\ker A^{\mathsf T}\oplus\ker A.
$$
其维数 $(m-r)+(n-r)=m+n-2r$。这里的零特征空间与前述非零特征向量正交，维数之和为 $m+n$，所以已涵盖全部谱。$\square$

反过来，若 $\mathcal A(u,v)^{\mathsf T}=\lambda(u,v)^{\mathsf T}$，且 $\lambda>0$，则 $Av=\lambda u,\ A^{\mathsf T}u=\lambda v$。由
$$
\lambda\|u\|^2=u^{\mathsf T}Av=v^{\mathsf T}A^{\mathsf T}u
=\lambda\|v\|^2,
$$
知两部分长度相等；由于特征向量非零，两个部分也均非零。分别归一化便得到一组对应于奇异值 $\lambda$ 的左右单位奇异向量。由此可从增广矩阵的正特征对恢复原矩阵的奇异向量对。

当 $m+n>2r$ 时，$\mathcal A$ 本身奇异，不能把它作为可逆矩阵的普通条件数当成有限值；当 $r>0$ 时，如果只比较非零特征值的最大模和最小模，则其比值为 $\sigma_1/\sigma_r$，并未平方；$r=0$ 时没有这种非零谱比值。这与 Gram 矩阵的正谱比值 $(\sigma_1/\sigma_r)^2$ 形成区别。

## 140.3 双对角矩阵的对称三对角增广表示

设 $m\ge n$，$B$ 为第139章的上双对角矩阵，其对角元 $d_j=B_{jj}$、上对角元 $e_j=B_{j,j+1}$。在 $\mathbb R^m\oplus\mathbb R^n$ 的标准基中，分别记左坐标基为 $\{u_i\}_{i=1}^m$、右坐标基为 $\{v_j\}_{j=1}^n$（此处仅为坐标基，不是 $B$ 的奇异向量）。

构造 $\mathcal B=\begin{pmatrix}0&B\\B^{\mathsf T}&0\end{pmatrix}$。按照顺序
$$
v_1,u_1,v_2,u_2,\ldots,v_n,u_n,\ u_{n+1},\ldots,u_m
$$
重新排列这一标准基。系数 $d_j$ 对应于第 $j$ 对 $(v_j,u_j)$，而 $e_j$ 对应于相邻对间的 $(u_j,v_{j+1})$。因此 $\mathcal B$ 在该顺序下的矩阵是实对称三对角矩阵，其对角元全零，次对角元依次为
$$
d_1,e_1,d_2,e_2,\ldots,e_{n-1},d_n,
$$
之后若存在附加的左坐标，它们的耦合全为零。排列矩阵是正交矩阵，这种排列不改变谱。因此原矩阵的正奇异值恰为该实对称三对角矩阵的正特征值，按重数计入；若按 $n=\min(m,n)$ 个奇异值的约定列出，则在这 $r$ 个正值之后补上 $n-r$ 个零，而不是把增广矩阵的全部 $m+n-2r$ 个零特征值都计入。这样无须先构成平方 Gram 矩阵。

若 $d_j$ 或 $e_j$ 中出现零值，所得三对角矩阵为可约结构，可以按第136章的方法先分块再计数。不同块的正特征值可能重合，这正对应了矩形矩阵的重复奇异值。

![四行三列上双对角矩阵的五个可能非零位置，在对称增广矩阵中构成 v₁,u₁,v₂,u₂,v₃,u₃ 的交替坐标链。主对角元和上对角元交替成为次对角元；额外左坐标 u₄ 孤立，增广主对角全为零。](assets/bidiagonal-symmetric-augmentation.svg)

图 140.1　双对角矩阵的对称增广重排示意（行数为四、列数为三）。边标为对应的潜在非零系数；如果系数为零，则相应耦合消失。额外左坐标的行列均为零。

## 140.4 近似奇异向量对的残差界

取任意单位向量 $u\in\mathbb R^m$、$v\in\mathbb R^n$，以及给定正实数 $\tau$，定义两条奇异方程的残差
$$
r_u=Av-\tau u,\qquad r_v=A^{\mathsf T}u-\tau v.
$$

**定理 140.2（奇异值残差界）。** 定义 $\delta=\sqrt{(\|r_u\|^2+\|r_v\|^2)/2}$。若 $\delta<\tau$，则原矩阵至少有一个正奇异值 $\sigma$ 满足
$$
|\sigma-\tau|\le\delta.
\tag{140.4}
$$

**证明。** 取增广单位向量 $w=(u,v)^{\mathsf T}/\sqrt2$，则
$$
\mathcal A w-\tau w=\tfrac1{\sqrt2}\binom{r_u}{r_v},
$$
所以相应对称特征方程的残差范数为 $\delta$。取 $\mathcal A$ 的正交归一特征基并展开 $w$，由对称谱的残差邻近证书（第123章），至少有一个 $\lambda\in\operatorname{spec}(\mathcal A)$ 满足 $|\lambda-\tau|\le\delta$。若 $\delta<\tau$，则区间 $[\tau-\delta,\tau+\delta]$ 完全位于正半轴，所以 $\lambda>0$。由定理 140.1，该特征值恰为 $A$ 的正奇异值，因而得到 (140.4)。$\square$

若 $\delta\ge\tau$，增广矩阵的残差谱邻近性结论仍成立，但它所定位的谱值可能为零或负值，不能从这一证明无条件断言存在满足该误差界的正奇异值。当近似奇异值接近零时尤其需要注意这一条件。

## 习题

<div data-mb-exercise="ch140-ex01">

**140.1** 对 $A=\operatorname{diag}(3,1)$，构造增广矩阵 $\mathcal A$，写出其全部特征值和一组对应的正交归一特征向量，并比较平方 Gram 谱的条件数。

</div>

<div data-mb-exercise="ch140-ex02">

**140.2** 对矩形矩阵 $A=(3,4)^{\mathsf T}\in\mathbb R^{2\times1}$，求 $\mathcal A$ 的三个特征值，并给出正特征值和零特征值各自的一个单位特征向量。

</div>

<div data-mb-exercise="ch140-ex03">

**140.3** 取 $B=\begin{pmatrix}2&1\\0&3\end{pmatrix}$。按 $v_1,u_1,v_2,u_2$ 的坐标顺序写出增广矩阵，并求其特征多项式（可采用 $\det(tI-\mathcal B)$ 的记号）。

</div>

<div data-mb-exercise="ch140-ex04">

**140.4** 对 $A=\operatorname{diag}(2,5)$，取单位向量 $u=v=e_2$ 和近似奇异值 $\tau=9/2$。计算两个奇异残差、$\delta$，并由定理 140.2 给出正奇异值定位区间。

</div>

<div data-mb-exercise="ch140-ex05">

**140.5** 对零矩阵 $A\in\mathbb R^{m\times n}$（$m,n\ge1$），取任意单位向量 $u,v$ 及 $\tau>0$，求 $\delta$ 并说明定理 140.2 中严格条件 $\delta<\tau$ 为什么不可一般换成 $\delta\le\tau$。

</div>
