# 第一百六十九章　矩阵外幂、奇异值乘积与对数优序

上一章由奇异值部分和得到矩阵和的弱优序关系。本章考察矩阵乘积的奇异值，通过外幂映射的体积伸缩性质建立前若干项奇异值的乘积不等式。对可逆方阵，这些乘积不等式导出对数优序及末若干项奇异值乘积的下界。

## 169.1 外幂的算子范数

设线性映射 $T:E\to F$ 在有限维实或复内积空间之间，记 $r=\min(\dim E,\dim F)$，奇异值为
$$
\sigma_1(T)\ge\cdots\ge\sigma_r(T)\ge0.
$$
外幂映射 $\bigwedge^k T:\bigwedge^k E\to\bigwedge^k F$ 在可分解外向量上的作用为
$$
(\bigwedge^k T)(x_1\wedge\cdots\wedge x_k)
=Tx_1\wedge\cdots\wedge Tx_k.
$$
对于 $1\le k\le r$，按第18章的外幂内积，其算子范数满足
$$
\left\|\bigwedge^k T\right\|_{\mathrm{op}}
=\prod_{i=1}^k\sigma_i(T).
\tag{169.1}
$$
该公式由奇异值分解得到：令 $(v_i)$、$(u_i)$ 分别为定义域和值域的正交归一奇异向量基，满足 $Tv_i=\sigma_i(T)u_i$（$i\le r$），且 $Tv_i=0$（$i>r$）。对严格递增指标 $i_1,\ldots,i_k$，若 $i_k\le r$，其楔积基向量映为 $(\prod_{j=1}^k\sigma_{i_j}(T))u_{i_1}\wedge\cdots\wedge u_{i_k}$；若 $i_k>r$，则像为零。不同非零像所对应的楔积基向量两两正交归一，故算子范数为这些乘积的最大值，即前 $k$ 项之积；若秩小于 $k$，则所有像为零。

对可复合的线性映射 $A:F\to H$、$B:E\to F$，有
$$
\bigwedge^k(AB)=(\bigwedge^k A)(\bigwedge^k B),
\tag{169.2}
$$
因为两边对每个可分解外向量的作用结果均为 $ABx_1\wedge\cdots\wedge ABx_k$，而这些外向量张成整个外幂空间。由此可将算子范数的次乘性用于外幂映射。

## 169.2 矩阵乘积的奇异值乘积不等式

**定理 169.1（奇异值乘积不等式）。** 设 $A\in\mathbb C^{m\times n}$、$B\in\mathbb C^{n\times p}$，$m,n,p\ge1$。将三个矩阵的奇异值序列都在末尾补零到长度 $N=\max\{m,n,p\}$，并按非增序排列。则对每个 $1\le k\le N$，
$$
\prod_{i=1}^k\sigma_i(AB)
\le
\left(\prod_{i=1}^k\sigma_i(A)\right)
\left(\prod_{i=1}^k\sigma_i(B)\right).
\tag{169.3}
$$

**证明。** 先设 $k\le\min(m,n,p)$，此时三个映射的 $k$ 次外幂均作用于相应的非零外幂空间。由 (169.1)、(169.2) 与算子范数次乘性，
$$
\begin{aligned}
\prod_{i=1}^k\sigma_i(AB)
&=\|\bigwedge^k(AB)\|_{\mathrm{op}}\\
&=\|(\bigwedge^k A)(\bigwedge^k B)\|_{\mathrm{op}}\\
&\le\|\bigwedge^k A\|_{\mathrm{op}}
\|\bigwedge^k B\|_{\mathrm{op}}\\
&=\left(\prod_{i=1}^k\sigma_i(A)\right)
\left(\prod_{i=1}^k\sigma_i(B)\right).
\end{aligned}
$$
若 $k>\min(m,n,p)$，则由于 $\operatorname{rank}(AB)\le\min(m,n,p)$，左边至少有一个因子为零，所以不等式成立。$\square$

当 $k=1$ 时，(169.3) 即通常的算子范数次乘性 $\|AB\|_{\mathrm{op}}\le\|A\|_{\mathrm{op}}\|B\|_{\mathrm{op}}$。较大的 $k$ 给出多个奇异值乘积的约束，仅反复应用 $k=1$ 的上界无法得到同样精确的乘积估计。

例如 $A=\operatorname{diag}(4,1)$、$B=\operatorname{diag}(1,3)$，两者最大奇异值之积为 $4\cdot3=12$，而 $AB=\operatorname{diag}(4,3)$ 的最大奇异值为4。但 $k=2$ 时，左端 $4\cdot3=12$，右端 $(4\cdot1)(3\cdot1)=12$ 恰好取等。可见，第一项乘积估计为严格不等式并不意味着其他编号的乘积估计也严格。

## 169.3 可逆方阵的对数优序

设 $A,B$ 为同型 $n\times n$ 可逆方阵。它们及乘积的所有奇异值均严格正，由
$$
\prod_{i=1}^n\sigma_i(T)=\sqrt{\det(T^*T)}=|\det T|
$$
可知 $k=n$ 时 (169.3) 取等，因为行列式乘法。因此将 (169.3) 对两边取对数，得到
$$
\sum_{i=1}^k\log\sigma_i(AB)
\le\sum_{i=1}^k\bigl(\log\sigma_i(A)+\log\sigma_i(B)\bigr)
\quad(1\le k\le n),
$$
并在 $k=n$ 时取等。由于所有序列按非增序排列，对数保持排序，右侧两个非增序列之和仍为非增序列。因此按照第25章通常优序的定义，
$$
(\log\sigma_i(AB))_{i=1}^n
\preceq_{\mathrm{maj}}
(\log\sigma_i(A)+\log\sigma_i(B))_{i=1}^n.
\tag{169.4}
$$
这一结论称为奇异值的对数优序。

若矩阵不可逆，零奇异值无法直接取实对数，不能直接使用 (169.4) 的实向量优序关系；此时应保留不含对数的乘积形式 (169.3)。下一章将在严格正的奇异值范围内使用相应的弱对数优序关系。

## 169.4 末若干奇异值乘积的下界

**推论 169.2（末项乘积下界）。** 对同型可逆方阵 $A,B\in\mathbb C^{n\times n}$，任意 $1\le k\le n$，
$$
\prod_{i=n-k+1}^n\sigma_i(AB)
\ge
\left(\prod_{i=n-k+1}^n\sigma_i(A)\right)
\left(\prod_{i=n-k+1}^n\sigma_i(B)\right).
\tag{169.5}
$$

**证明。** 当 $k=n$ 时由行列式乘法得到等号。若 $k<n$，将行列式绝对值恒等式除以前 $n-k$ 项乘积，得到
$$
\prod_{i=n-k+1}^n\sigma_i(AB)
=\frac{|\det A|\,|\det B|}{\prod_{i=1}^{n-k}\sigma_i(AB)}.
$$
所有分母均严格正。由定理169.1，分母不超过 $\prod_{i=1}^{n-k}\sigma_i(A)\prod_{i=1}^{n-k}\sigma_i(B)$，以该正上界替换分母即可得到原分式的下界。该下界等于 (169.5) 的右边。$\square$

特别当 $k=1$ 时，
$$
\sigma_n(AB)\ge\sigma_n(A)\sigma_n(B).
$$
因此定义二范数条件数 $\kappa_2(T)=\sigma_1(T)/\sigma_n(T)$，便得
$$
\kappa_2(AB)\le\kappa_2(A)\kappa_2(B).
$$
条件数乘积界由最大和最小奇异值的估计导出，而式 (169.3) 与 (169.5) 分别给出任意允许项数的乘积界。

## 习题

<div data-mb-exercise="ch169-ex01">

**169.1** 对 $A=\operatorname{diag}(6,3,1)$ 和 $B=\operatorname{diag}(2,5,4)$，计算两者及 $AB$ 的有序奇异值，再验证 $k=1,2,3$ 的乘积不等式。

</div>

<div data-mb-exercise="ch169-ex02">

**169.2** 设矩形 $A=\begin{pmatrix}2&0\\0&3\\0&0\end{pmatrix}$，$B=\begin{pmatrix}1&0&0\\0&4&0\end{pmatrix}$，计算 $AB$ 的奇异值，验证补零后的 (169.3)。

</div>

<div data-mb-exercise="ch169-ex03">

**169.3** 若 $A,B$ 为同型可逆方阵，证明 $\prod_i\sigma_i(AB)=\prod_i\sigma_i(A)\prod_i\sigma_i(B)$，并说明为何该总乘积的相等条件不能推出每个前缀乘积都相等。

</div>

<div data-mb-exercise="ch169-ex04">

**169.4** 在 $A=\operatorname{diag}(10,1)$、$B=\operatorname{diag}(1,10)$ 的例子中计算各自的二范数条件数以及乘积条件数，说明条件数乘积上界与实际值可能相差较大。

</div>

<div data-mb-exercise="ch169-ex05">

**169.5** 设 $A,B$ 为同型 $n\times n$ 方阵，且 $1\le k\le n$。若其中一个矩阵的秩小于 $k$，证明 $AB$ 的前 $k$ 个奇异值的乘积为零，并用外幂映射的复合恒等式说明这一结果。

</div>
