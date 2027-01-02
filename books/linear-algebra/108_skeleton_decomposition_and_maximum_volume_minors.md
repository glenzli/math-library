# 第一百零八章　矩阵骨架分解、Schur 补与最大体积子式

矩阵骨架分解由选定的行、列及其非奇异交叉块构造矩阵表示，也称 CUR 分解。交叉块阶数等于原矩阵秩时可得到精确分解，低阶交叉块对应的近似残差则由 Schur 补表示。本章还证明行列式绝对值最大的子矩阵所对应的行列插值系数界，并区分该局部估计与全局最优低秩逼近。

## 108.1 非奇异交叉块与精确骨架分解

设 $A\in\mathbb F^{m\times n}$，其中 $\mathbb F=\mathbb R$ 或 $\mathbb C$，且 $\operatorname{rank}A=r>0$。按有序行索引集合 $I$、有序列索引集合 $J$ 选取一个 $r\times r$ 的非奇异子矩阵
$$
W=A_{I,J}.
$$
由秩的子式刻画，存在这样的非奇异子矩阵。记
$$
C=A_{:,J}\in\mathbb F^{m\times r},\qquad
R=A_{I,:}\in\mathbb F^{r\times n}.
$$
其中冒号表示保留相应维度的全部索引，各子矩阵均使用同一 $I,J$ 次序。

**定理 108.1（精确骨架分解）。**
$$
A=CW^{-1}R.
\tag{108.1}
$$

**证明。** $W$ 可逆，蕴含 $C$ 的 $r$ 列线性无关；由于 $\operatorname{rank}A=r$，它们构成列空间的一组基。故存在唯一的系数矩阵 $T\in\mathbb F^{r\times n}$ 使 $A=CT$。取索引 $I$ 的各行得到
$$
R=WT.
$$
由 $W$ 可逆，$T=W^{-1}R$，代入即得结论。$\square$

若 $r=0$，$A$ 就是零矩阵，相应空行列选取给出零矩阵的空乘积分解，无须非零阶矩阵求逆。该分解亦称 CUR 分解，在上述精确选取下中间因子为 $W^{-1}$。

同理，$R$ 的各行构成 $A$ 的行空间的一组基。左侧插值系数是 $C W^{-1}$，右侧插值系数是 $W^{-1}R$；前者在所选 $I$ 行上是单位矩阵，后者在所选 $J$ 列上是单位矩阵。

## 108.2 低阶骨架近似与 Schur 补残差

给定希望保留的阶数 $1\le k\le r=\operatorname{rank}A$。由秩的子式刻画可选取一个非奇异的 $k\times k$ 交叉块 $W=A_{I,J}$（若 $k=r$ 则回到精确分解；若 $k<r$ 则研究近似）。仍令
$$
\widetilde A=A_{:,J}W^{-1}A_{I,:}.
$$
由乘积秩界，$\widetilde A$ 的秩至多 $k$。该矩阵未必等于 $A$，但可精确恢复 $A$ 的所选行与列：取 $I$ 行得到 $WW^{-1}A_{I,:}=A_{I,:}$，取 $J$ 列得到 $A_{:,J}W^{-1}W=A_{:,J}$。特别地，其交叉块仍为非奇异矩阵 $W$，故 $\operatorname{rank}\widetilde A\ge k$，结合上界得到 $\operatorname{rank}\widetilde A=k$。

将所选行、列分别移到最前面，写成分块形式
$$
A=\begin{pmatrix}W&F\\D&E\end{pmatrix},
$$
其中 $W$ 为 $k\times k$。则
$$
\widetilde A=
\binom WD W^{-1}(W\ \ F)=
\begin{pmatrix}W&F\\D&DW^{-1}F\end{pmatrix},
$$
故误差矩阵为
$$
A-\widetilde A=
\begin{pmatrix}0&0\\0&E-DW^{-1}F\end{pmatrix}.
\tag{108.2}
$$
其中 $E-DW^{-1}F$ 为 $W$ 的 Schur 补。由于行、列置换矩阵均保欧氏内积，Frobenius 范数和欧氏诱导算子范数在这种重排下不变，因此对这两种范数均有
$$
\|A-\widetilde A\|=\|E-DW^{-1}F\|.
$$
进一步，令 $L_0=\begin{pmatrix}I&0\\-DW^{-1}&I\end{pmatrix}$、$R_0=\begin{pmatrix}I&-W^{-1}F\\0&I\end{pmatrix}$，它们均为可逆矩阵（对角单位块维数与相应行、列分块一致）。直接乘法给出 $L_0 A R_0=\operatorname{diag}(W,E-DW^{-1}F)$，故 $\operatorname{rank}A=k+\operatorname{rank}(E-DW^{-1}F)$。因而 Schur 补的秩为 $r-k$：当 $k=r$ 时为零矩阵，当 $k<r$ 时必非零。若剩余行或列为空，相应 Schur 补按空矩阵解释，其秩和两种范数均为零。

## 108.3 最大体积选取与插值系数

对固定 $k\ge1$ 且 $k\le\operatorname{rank}A$，在所有 $k\times k$ 子矩阵中，选取使行列式绝对值最大的子矩阵 $W$，即使 $|\det W|$ 达到最大值。由于候选子矩阵数目有限且至少存在一个非零子式，最大值严格为正，所选 $W$ 可逆。此处体积指子矩阵行列式的绝对值。

**定理 108.2（最大体积选取的插值系数界）。** 在上述选取下，矩阵
$$
T=W^{-1}A_{I,:},\qquad S=A_{:,J}W^{-1}
$$
的所有元素的绝对值都不超过一。

**证明。** 任取列索引 $j$，设 $t=W^{-1}A_{I,j}$。由 Cramer 法则，其第 $\ell$ 个坐标为
$$
t_\ell=\frac{\det W[\ell\leftarrow A_{I,j}]}{\det W},
$$
其中分子方阵由 $W$ 的第 $\ell$ 列替换为 $A_{I,j}$ 得到。若 $j$ 已属于 $J$，替换后或者仍为 $W$，或者存在重复列，行列式为零。若 $j$ 不属于 $J$，则该方阵是保持行索引不变、另取 $k$ 个不同列得到的子矩阵（列次序可能相差一个置换），其行列式绝对值不超过 $|\det W|$。两种情形均有 $|t_\ell|\le1$。上述结论对任意 $j,\ell$ 成立，所以 $T$ 的全部元素满足该界。

对于 $S$ 的各行，在转置矩阵上应用相同论证：$W^\top$ 是 $A^\top$ 的行列式绝对值最大的子矩阵之一，而相应的右系数矩阵是 $S^\top$，故 $S$ 的每个元素绝对值也不超过一。$\square$

当 $k=r$ 时，上述估计即为精确骨架分解的行、列插值系数界。当 $k<r$ 时，该界仍适用于恢复所选行、列的插值系数，但不能仅据此推出 $\widetilde A$ 必是全局最优秩 $k$ 近似。近似误差仍由 (108.2) 的 Schur 补残差决定。最大体积选取是有限组合优化问题，候选数目可能很大；贪心选取并不由上述定理保证得到最大体积子矩阵。

## 习题

<div data-mb-exercise="ch108-ex01">

**108.1** 对 $A=\begin{pmatrix}1&0&1\\0&1&1\\1&1&2\end{pmatrix}$，求秩，取前两行和前两列作交叉块，写出 $C,W,R$ 并验证 (108.1)。

</div>

<div data-mb-exercise="ch108-ex02">

**108.2** 对秩一矩阵 $\begin{pmatrix}2&4\\3&6\end{pmatrix}$，选绝对值最大的元素作为 $W$，计算精确骨架分解，并核对其行列插值系数的绝对值上界。

</div>

<div data-mb-exercise="ch108-ex03">

**108.3** 对 $A=\begin{pmatrix}2&1\\1&3\end{pmatrix}$，选择第一行第一列的交叉块 $W=(2)$，求秩一骨架近似、Schur 补与 Frobenius 误差。

</div>

<div data-mb-exercise="ch108-ex04">

**108.4** 对 $A=\begin{pmatrix}2&0&1\\0&3&-3\end{pmatrix}$，验证前两列形成的二阶子矩阵是最大体积选项之一。计算第三列的插值系数，并核对定理 108.2 的界。

</div>

<div data-mb-exercise="ch108-ex05">

**108.5** 对 $A=\operatorname{diag}(1,2)$，分别选择两个不同的一阶非零交叉块形成骨架近似，比较其残差，判断哪一个同时是由奇异值分解给出的最佳秩一近似。

</div>
