# 第十四章　Frobenius 特征与 Schur 特征标

在对称群里，两个排列是否共轭，只取决于它们的循环长度。对称函数的幂和基也用同一串长度作指标。Frobenius 特征把这两件事接起来：一个特征标在每类排列上的取值，变成幂和的系数；从两个较小的对称群诱导到大群，则变成对称函数的乘法。于是前面学过的 Cauchy 核和 Jacobi–Trudi 行列式，可以用来辨认对称群的全部不可约特征标。

## 14.1　循环型和幂和里的同一个权重

设 $\rho\vdash n$ 是 $n$ 的一个划分，$c_j(\rho)$ 是部件 $j$ 的重数。对称群 $S_n$ 的排列按不交循环分解，循环长度错序后所得的划分称为循环型。循环型相同的排列可以通过重标号共轭，反过来共轭也保持循环型。与型为 $\rho$ 的排列交换的排列，可以在每一类相同长度的循环之间重排，并独立旋转各循环；这些恰是全部可能，因为交换关系迫使每个轨道的像仍同长度，且首点的像确定该轨道上所有点的像。因此中心化子阶为
$$
z_\rho=\prod_{j\ge1}j^{c_j(\rho)}c_j(\rho)!,
$$
共轭类大小为 $n!/z_\rho$。这正是第六章幂和正交公式里的 $z_\rho$。

把对 $S_n$ 共轭不变的复函数称为类函数，记 $\phi(\rho)$ 是其在型 $\rho$ 上的值。定义
$$
\operatorname{ch}(\phi)=\sum_{\rho\vdash n}\frac{\phi(\rho)}{z_\rho}p_\rho .
\tag{14.1}
$$
令 $S_0$ 为平凡群，空划分对应 $p_\varnothing=z_\varnothing=1$。

**命题 14.1（Frobenius 特征是逐次等距同构）。** 类函数以
$$
\langle \phi,\psi\rangle_{S_n}
=\frac1{n!}\sum_{\sigma\in S_n}\phi(\sigma)\overline{\psi(\sigma)}
$$
为内积，稳定对称函数的 Hall 内积扩张为关于第二变量共轭线性，则 (14.1) 是到 $n$ 次齐次空间的等距同构。

**证明。** 由于幂和是基且 $z_\rho\ne0$，给定系数可唯一还原每个 $\phi(\rho)$。按共轭类将左内积求和后得到 $\sum_\rho \phi(\rho)\overline{\psi(\rho)}/z_\rho$，而右侧由 $\langle p_\rho,p_\eta\rangle=z_\rho\delta_{\rho,\eta}$ 得完全相同的式子。$\square$

## 14.2　诱导之所以变成乘法

给 $S_n$ 与 $S_m$ 的复表示 $V,W$，把 $S_n\times S_m$ 看成分别排列前 $n$ 点及后 $m$ 点的子群，记
$$
V\star W=
\operatorname{Ind}_{S_n\times S_m}^{S_{n+m}}(V\boxtimes W).
$$
这里 $V\boxtimes W$ 是向量空间 $V\otimes W$，两群分别作用在两个因子。诱导可用群代数张量积定义；选取左陪集代表后，诱导表示是由各陪集标记的 $V\otimes W$ 副本之直和。

**定理 14.2（诱导乘法）。** 若 $\chi_V,\chi_W$ 是上述表示的特征标，则
$$
\operatorname{ch}(\chi_{V\star W})
=\operatorname{ch}(\chi_V)\operatorname{ch}(\chi_W).
\tag{14.2}
$$

**证明。** 陪集可用前 $n$ 点的像来标记，即全部 $n$ 元子集。排列 $\sigma$ 若不固定某个标记，对应的直和分量没有对角迹贡献；若固定该子集，则在那一项的迹为 $\sigma$ 限制到子集及其补集的两个特征标值之积。被固定的子集恰是整条循环的不交并。设 $\sigma$ 具有循环型 $\rho$，两部分分别为型 $\mu,\nu$；可选方式为
$$
\prod_j\binom{c_j(\rho)}{c_j(\mu)}
=\frac{z_\rho}{z_\mu z_\nu},
$$
其中 $\mu\sqcup\nu=\rho$ 指合并部件重数。代入 (14.1)，该组合数除以 $z_\rho$ 恰为 $1/(z_\mu z_\nu)$，而 $p_\mu p_\nu=p_\rho$。对所有拆分求和，正是右侧乘积。$\square$

平凡表示的特征标恒为 $1$。第六章的幂和 Cauchy 公式将第二个字母表取成单变量后，得到 $h_n=\sum_{\rho\vdash n}p_\rho/z_\rho$，故 $\operatorname{ch}(\mathbf 1_{S_n})=h_n$。因此每个完全对称式乘积 $h_{\alpha_1}\cdots h_{\alpha_\ell}$ 都对应一个实际表示，其基可用把 $n$ 个点拆进这些指定大小的有序区块的方式标记。

## 14.3　用范数和正维数认出不可约表示

复有限群表示在任意 Hermitian 内积上对群平均，得到不变内积；不变子空间的正交补仍不变，因此任何表示是不可约表示的直和。还有
$$
\langle \chi_W,\chi_V\rangle_G=\dim_{\mathbb C}\operatorname{Hom}_G(V,W).
$$
具体而言，对 $\operatorname{Hom}_{\mathbb C}(V,W)$ 的作用为 $T\mapsto \rho_W(g)T\rho_V(g)^{-1}$，其迹为 $\chi_W(g)\overline{\chi_V(g)}$；对群元素取平均得到到不变映射空间的投影，迹等于该空间的维数。不可约之间，非零交织必为同构；不可约自身的复线性自同态必为标量，因为减掉一个特征值后得到一个非可逆交织。因此不可约特征标两两正交且范数为一。**虚特征标**是这些实际特征标的整数线性组合。

**定理 14.3（Schur 函数对应不可约特征标）。** 对每个 $\lambda\vdash n$，存在唯一不可约特征标 $\chi^\lambda$，满足 $\operatorname{ch}(\chi^\lambda)=s_\lambda$；这些用划分标记的特征标是全部不可约特征标。其维数为形状 $\lambda$ 的标准杨表数。

**证明。** 由 Jacobi–Trudi 行列式，$s_\lambda$ 是若干完全对称式乘积的带符号整数和（约定 $h_0=1$、$h_j=0$ 对 $j<0$）。由 (14.2) 及平凡特征标公式，这说明 $\operatorname{ch}^{-1}(s_\lambda)$ 是虚特征标。它的范数为一，因为 Schur 基在 Hall 内积下正交归一。把虚特征标写成有限个不可约特征标的整数和，范数平方等于整数系数平方和，所以它必是一个不可约特征标或其相反数。

用在恒等置换处的值来排除负号。从 (14.1) 和 $z_{(1^n)}=n!$ 读出这个值是 $\langle s_\lambda,p_1^n\rangle$。$p_1=h_1$，重复用第五章的单格 Pieri 规则，这个系数等于从空图形逐次添一格得到 $\lambda$ 的路径数；按添格次序填入 $1,\ldots,n$，恰得到全部标准杨表。至少存在一张（例如按行填写），所以维数为正。最后，$s_\lambda$ 张成目标空间，故这些不可约特征标张成全体类函数；若还存在另一个，就要与全部这些函数正交而为零，矛盾。$\square$

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 对 $S_9$ 中循环型 $\rho=(3,2,2,1,1)$，求共轭类的大小、该类的指示函数的 Frobenius 特征及其内积范数平方。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 分解 $S_4$ 在二元子集上置换所给的复表示。用固定子集同时求特征标在五类循环型 $(1^4),(2,1,1),(2,2),(3,1),(4)$ 上的取值。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 让 $S_3$ 置换 $\mathbb C^3$ 的坐标，去掉常向量的平凡子表示。求剩余表示的特征标，并直接由幂和式辨认它的 Schur 函数。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 设 $\mathrm{sgn}$ 是符号表示。证明特征标为 $\chi^\lambda$ 的表示与 $\mathrm{sgn}$ 张量后得到的特征标对应共轭划分 $\lambda'$，要求说明这个操作如何作用于每个 $p_j$。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 求正则表示 $\mathbb C[S_n]$ 的 Frobenius 特征与不可约分量的重数，进而复核 $S_4$ 的维数平方和等于 $24$。

</div>
