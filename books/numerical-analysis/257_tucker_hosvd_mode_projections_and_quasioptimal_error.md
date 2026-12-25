# 第二百五十七章 Tucker 张量分解与 HOSVD 的逐模投影误差

矩阵低秩逼近通过一个奇异值分解就可以控制最佳 Frobenius 误差。对于多维数据，例如空间、时间和参数同时离散后得到的数组，希望每个方向都能分别缩减自由度，这时普通矩阵秩不再充分描述要保留的结构。本章建立 Tucker 分解和高阶奇异值分解 HOSVD 的数学基础，并说明逐模截断的误差为何可以认证、为何一般只是准最优。

## 257.1 张量的展开与沿一个模作用矩阵

设实 $d$ 阶张量 $\mathcal A=(a_{i_1,\ldots,i_d})$，其中 $1\le i_j\le n_j$。定义 Frobenius 范数

$$
\|\mathcal A\|_F^2=\sum_{i_1,\ldots,i_d}|a_{i_1,\ldots,i_d}|^2 .
$$

第 $i$ 模展开 $A_{(i)}$ 是一个 $n_i$ 行、$\prod_{j\ne i}n_j$ 列的矩阵：将第 $i$ 个指标作为行指标，其余指标按固定次序组合为列指标。这只是元素重排，所以 $\|A_{(i)}\|_F=\|\mathcal A\|_F$。需保留完整的次序约定，以保证以后矩阵乘积与张量重排一致。

如果 $M\in\mathbb R^{p\times n_i}$，定义模作用 $\mathcal B=\mathcal A\times_i M$，其第 $i$ 个维度变为 $p$，元素为

$$
b_{i_1,\ldots,i_{i-1},h,i_{i+1},\ldots,i_d}
=\sum_{j=1}^{n_i}M_{hj}a_{i_1,\ldots,i_{i-1},j,i_{i+1},\ldots,i_d}.
$$

由定义 $B_{(i)}=M A_{(i)}$，所以 $\|\mathcal A\times_i M\|_F\le\|M\|_2\|\mathcal A\|_F$。对不同模的作用可以交换，因为两个指标方向上的有限求和可以交换顺序。对同一模连续施加两个矩阵，则对应矩阵乘法的通常复合顺序。

张量的多线性秩定义为向量 $(\operatorname{rank}A_{(1)},\ldots,\operatorname{rank}A_{(d)})$。一般不同模的秩可以不同，不能简单用一个特征值分解同时描述所有方向的最优截断问题。

## 257.2 Tucker 核心和正交投影近似

给定目标多线性秩 $r_i$，其中 $1\le r_i\le n_i$。选取每个模的一组正交列 $U_i\in\mathbb R^{n_i\times r_i}$，$U_i^TU_i=I$。Tucker 核心和近似张量定义为

$$
\mathcal G=\mathcal A\times_1U_1^T\cdots\times_d U_d^T,\qquad
\widehat{\mathcal A}
=\mathcal G\times_1U_1\cdots\times_dU_d .
$$

核心尺寸变为 $r_1\times\cdots\times r_d$，而因子尺寸为 $n_i\times r_i$。若所有 $r_i$ 较小，储存量为 $\prod_i r_i+\sum_i n_i r_i$，无需保存原来完整的 $\prod_i n_i$ 个元素。

记 $P_i=U_iU_i^T$，在张量空间中将模作用 $\times_i P_i$ 看作线性算子 $\mathcal P_i$。由矩阵正交投影的自伴与幂等性质（沿第 $i$ 模展开即可核对），每个 $\mathcal P_i$ 都是关于 Frobenius 内积的正交投影，并且不同的 $\mathcal P_i$ 可交换。因此 $\mathcal P_1\cdots\mathcal P_d$ 也是正交投影，恰好投影到所有模方向都位于相应列空间的张量子空间。刚定义的近似张量为

$$
\widehat{\mathcal A}=\mathcal P_1\cdots\mathcal P_d\mathcal A .
$$

所以当因子列空间固定时，核心 $\mathcal G$ 给出的近似就是在这些列空间约束下的最佳 Frobenius 范数近似。它每个模的展开秩至多为 $r_i$，因为其该模展开的列均属于 $\operatorname{ran}U_i$。

## 257.3 截断 HOSVD 的多模误差平方之和

截断 HOSVD 为每个 $U_i$ 选取原始展开 $A_{(i)}$ 的前 $r_i$ 个左奇异向量（如果展开列数较少或秩不足，可用剩余正交方向补足列数）。记

$$
\delta_i^2=\sum_{j>r_i}\sigma_j(A_{(i)})^2 .
$$

由矩阵奇异值截断的 Frobenius 最优性，$\|(I-\mathcal P_i)\mathcal A\|_F=\delta_i$。利用投影可交换且正交，可以将总误差展开为

$$
\mathcal A-\mathcal P_1\cdots\mathcal P_d\mathcal A
=\sum_{i=1}^d\mathcal P_1\cdots\mathcal P_{i-1}(I-\mathcal P_i)\mathcal A .
$$

对于第 $i$ 项和第 $j$ 项（$i<j$），前者落在 $(I-\mathcal P_i)$ 的值域，后者落在 $\mathcal P_i$ 的值域；这两个空间正交。因此平方范数恰好等于这 $d$ 项的平方范数之和。各先前投影均为收缩，于是

$$
\|\mathcal A-\widehat{\mathcal A}\|_F^2
=\sum_{i=1}^d\|
\mathcal P_1\cdots\mathcal P_{i-1}(I-\mathcal P_i)\mathcal A
\|_F^2
\le \sum_{i=1}^d\delta_i^2 .
$$

这个不等式使各模独立的奇异值尾部成为总误差的可计算证书。若希望总误差不超过 $\varepsilon$，例如分配 $\delta_i\le\varepsilon/\sqrt d$ 的截断预算就足够；也可以根据不同模的尺寸和谱衰减分配不均等预算，只要平方和不超过 $\varepsilon^2$ 即可。

## 257.4 HOSVD 为什么是准最优而不总是全局最优

对于任何满足各模展开秩不超过 $r_i$ 的候选张量 $\mathcal X$，矩阵秩逼近的 Eckart–Young 最优性给

$$
\|\mathcal A-\mathcal X\|_F
=\|A_{(i)}-X_{(i)}\|_F\ge\delta_i .
$$

因此截断 HOSVD 的总误差至多为最佳同类张量逼近误差的 $\sqrt d$ 倍。这称为准最优误差界。它不是说抽象最佳张量已经由各模独立的最优子空间给出；各模子空间同时选择时，存在相互影响的联合优化问题。

例如考虑 $2\times2\times2$ 张量，非零元素为 $a_{112}=a_{121}=a_{211}=1$。每个模展开的两行互相正交，其行范数分别为 $\sqrt2$ 和1。因此目标多线性秩 $(1,1,1)$ 的截断 HOSVD 在每个模中都唯一选择方向 $e_1$（至符号），而核心元素 $a_{111}=0$。于是重构的近似为零，误差范数 $\sqrt3$。

另一方面取单位向量 $u=(\sqrt{2/3},1/\sqrt3)^T$，考虑张量 $u\otimes u\otimes u$ 所张成的一维空间。它与原张量的内积为 $3u_1^2u_2=2/\sqrt3$，其单位 Frobenius 范数为1。取最优投影近似 $\mathcal X=(2/\sqrt3)u\otimes u\otimes u$，则误差平方为 $3-4/3=5/3$，明显小于 HOSVD 的误差平方3。这个例子表明，即使每个模的最大奇异方向没有重根歧义，独立选最优方向也未必产生联合最优张量。

## 257.5 顺序截断与实际误差验收

顺序截断 HOSVD（ST-HOSVD）不一定从同一个原始张量的所有展开分别选取方向，而是依次处理各模。设 $\mathcal A_0=\mathcal A$，在第 $i$ 步按当前张量 $\mathcal A_{i-1}$ 的第 $i$ 模展开取前 $r_i$ 个左奇异向量，然后投影 $\mathcal A_i=\mathcal P_i\mathcal A_{i-1}$。这在实现中可对已缩小模用 $U_j^T$ 压缩储存，因为这些映射在保留子空间中等距。

令阶段尾部误差 $\widehat\delta_i=\|\mathcal A_{i-1}-\mathcal A_i\|_F$。对最终选定的全部 $P_i$，正交投影仍然可交换，所以望远镜展开中的各个阶段损失互相正交，得到

$$
\|\mathcal A-\mathcal A_d\|_F^2
=\sum_{i=1}^d\widehat\delta_i^2 .
$$

此外 $\widehat\delta_i\le\delta_i$：第 $i$ 模最优投影误差不超过使用原始 HOSVD 第 $i$ 模投影产生的误差，而由于先前不同模投影可交换且为收缩，后者不超过原张量的 $\delta_i$。因此顺序截断同样具有前述准最优界，并且每步可以记录实际尾误差用于合计认证。不同模的处理顺序可能造成不同最后因子；精确误差平方之和仍成立，但计算成本和实际质量需要另外比较。

以上等式都针对正交因子和准确的展开及收缩关系。在有限精度下，还要检查因子的正交缺陷、所保存核心的实际重构残量，以及每个截断奇异值尾部的可靠性，才能对实际输出提出相应误差保证。

## 习题

<div data-mb-exercise="ch257-ex01">

设三阶张量尺寸为 $10\times20\times30$，目标 Tucker 秩为 $(3,4,5)$。求各模展开的尺寸、核心与因子所需储存元素数及原张量元素数。

</div>

<div data-mb-exercise="ch257-ex02">

三模 HOSVD 截断的奇异值尾平方和分别为 $0.01,0.04,0.09$。求总 Frobenius 误差上界，并给出任何同目标多线性秩逼近都必须满足的误差下界。

</div>

<div data-mb-exercise="ch257-ex03">

设 $2\times2\times2$ 张量仅有 $a_{111}=4$、$a_{222}=1$ 非零。求目标秩 $(1,1,1)$ 的 HOSVD 近似、实际误差范数及根据各模尾部所得的总误差上界。

</div>

<div data-mb-exercise="ch257-ex04">

给定三个可交换的正交投影 $\mathcal P_1,\mathcal P_2,\mathcal P_3$。证明 $\mathcal P_1(I-\mathcal P_2)\mathcal A$ 与 $\mathcal P_1\mathcal P_2(I-\mathcal P_3)\mathcal A$ 正交，并说明这一事实如何用于顺序截断的误差合计。

</div>

<div data-mb-exercise="ch257-ex05">

对于非零元素 $a_{112}=a_{121}=a_{211}=1$ 的张量，计算各模展开的两个奇异值，并求沿单位向量 $u=(\sqrt{2/3},1/\sqrt3)^T$ 三重张量积的最优一维投影误差平方。比较截断 HOSVD 的误差平方。

</div>

[本章习题解答](SOLUTIONS.md#第二百五十七章)
