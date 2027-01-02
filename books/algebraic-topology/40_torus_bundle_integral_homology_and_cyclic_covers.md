# 第四十章　环面束的整同调与底圆循环覆盖

本章研究由整数可逆矩阵确定的环面束，利用外幂上的差映射和 Smith 标准形计算其整系数同调，并比较具有相同有理 Betti 数但不同整数挠子群的例子。对于底圆的有限循环覆盖，建立覆盖诱导映射与传递在一次同调上的矩阵公式。

## 40.1　由整数格读出全部整系数同调

设 $A\in\mathrm{GL}_d(\mathbb Z)$，它在 $T^d=\mathbb R^d/\mathbb Z^d$ 上定义同胚 $f_A([x])=[Ax]$。记其映射环面为 $M_A$，投影到参数圆为 $p_A:M_A\to S^1$。以下令 $D_k=\bigwedge^k A-\mathrm{id}$，在 $\bigwedge^k\mathbb Z^d$ 上取核和余核；超出 $0,\ldots,d$ 的外幂空间取零。

**定理 40.1（整同调的格子公式）。** 存在阿贝尔群同构
$$
H_k(M_A;\mathbb Z)\ \cong\
\operatorname{coker}D_k\ \oplus\ \ker D_{k-1}.
\tag{40.1}
$$
对 $k=1$，沿固定点 $0\in T^d$ 的截面给出一个明确的分裂。以 $t_A$ 表示沿该截面绕底圆一周的类，便有
$$
H_1(M_A;\mathbb Z)=
\bigl(\mathbb Z^d/(A-\mathrm{id})\mathbb Z^d\bigr)\oplus \mathbb Z t_A .
\tag{40.2}
$$

**证明。** 圆的积给环面的同调基：选取 $k$ 个坐标圆的基本类并取有序外积。相应同调群可识别为 $\bigwedge^k\mathbb Z^d$。对偶的上同调基是 $k$ 个坐标一次类的有序杯积。一次同调在 $f_A$ 诱导的同态下按 $A$ 变换，因此一次上同调按其对偶变换；由拉回保持杯积，与各基元素配对后，$k$ 次同调变换的矩阵条目正是 $A$ 的相应 $k$ 阶子式，即 $\bigwedge^k A$。于是[第三十九章的短正合列](39_mapping_torus_relative_homology_and_wang_sequence.md)两端就是（40.1）右边的两群。整数自由群的子群自由，故右端是自由群，短正合列分裂。

对 $k=1$，用投影将 $(M_A,T^d)$ 与 $(S^1,*)$ 的长正合列比较，得到（39.1）右端连接同态对应 $p_{A*}:H_1(M_A)\to H_1(S^1)$，因为连通环面上一点代表 $H_0$ 的正生成元。截面 $[0,s]$ 的投影度数为一，因而其 $t_A$ 确定该次分裂。该截面并未为其他次数指定分裂。

$d=2$ 时，$D_2$ 是整数上乘 $\det A-1$，所以
$$
\begin{aligned}
H_0(M_A)&=\mathbb Z,\\
H_1(M_A)&=\operatorname{coker}(A-\mathrm{id})\oplus\mathbb Z,\\
H_2(M_A)&\cong\mathbb Z/(\det A-1)\mathbb Z\oplus\ker(A-\mathrm{id}),\\
H_3(M_A)&\cong\ker\bigl(\det A-1:\mathbb Z\longrightarrow\mathbb Z\bigr).
\end{aligned}
\tag{40.3}
$$
这里除以零理想给 $\mathbb Z$，更高次同调群均为零。相应三维流形可定向恰当且仅当 $\det A=1$：局部由环面和参数的积定向，粘合映射仅可能改变环面方向的定向；沿固定点截面绕底圆一周可检测这一变换。

满秩二阶整数矩阵 $B$ 的余核可利用不变因子计算：令 $g$ 为所有矩阵元素的正最大公因数，则
$$
\operatorname{coker}B\cong
\mathbb Z/g\mathbb Z\oplus\mathbb Z/(|\det B|/g)\mathbb Z .
$$
这是 Smith 标准形的二阶情形。为说明该式不依赖矩阵已经对角化，可用整可逆行列变换作 Euclidean 除法：交换行、列将一个非零元素置于左上角，改变其符号使其为正，以该元素分别除同列及同行的其余元素并作整倍数相减。若出现非零余数，则交换使余数成为新的左上角元素，其绝对值严格下降；否则可将同列及同行的另一元素消为零。此时得到对角矩阵。若左上角元素尚不能整除右下角元素，将第二行加至第一行，利用同一列除法步骤产生更小的非零余数。正的左上角元素只能下降有限次，故最终得到满足整除关系的对角矩阵；满秩保证两对角元素均非零，必要时再改变符号使其为正。各变换均保持余核同构，并保持矩阵元素生成的理想及行列式的绝对值，因此第一个不变因子为该理想的正生成元，第二个由行列式的绝对值确定。因此仅由 $|\det B|$ 不能判定余核是否为循环群。

## 40.2　底圆多绕以后，一次循环的压回与搬运

对正整数 $r$，取 $M_{A^r}$ 的区间参数为 $[0,r]$，仍以 $(x,r)\sim(A^r x,0)$ 粘合。取 $s\in[0,r]$ 并写 $s=j+u$，其中 $j$ 是整数、$0\le u\le1$。在第 $j$ 段定义
$$
\pi_r([x,s])=[f_A^j(x),u]\in M_A .
$$
在分段端点，两种表示由原粘合关系识别，故相同。在底圆各小弧上选取局部平凡化，这就是底圆 $r$ 重覆盖的拉回，因而是 $r$ 重覆盖。该映射限制于固定点截面亦为 $r$ 重圆覆盖。设
$$
N_r=\mathrm{id}+A+\cdots+A^{r-1}.
$$

**定理 40.2（一次同调上的覆盖映射与传递）。** 在（40.2）的两个分裂下，覆盖所诱导的同调映射和向上的传递分别为
$$
\begin{aligned}
\pi_{r*}:&\quad ([v],m t_{A^r})\longmapsto([v],rm t_A),\\
\operatorname{tr}_r:&\quad ([v],m t_A)\longmapsto([N_r v],m t_{A^r}).
\end{aligned}
\tag{40.4}
$$
第一行的 $[v]$ 由模 $(A^r-\mathrm{id})\mathbb Z^d$ 改为模 $(A-\mathrm{id})\mathbb Z^d$；第二行相反。

**证明。** 在参数初端的纤维 $s=0$ 上，覆盖映射是恒等，而在截面上度数是 $r$。再由
$$
(A-\mathrm{id})N_r=N_r(A-\mathrm{id})=A^r-\mathrm{id},
$$
可见覆盖诱导同态和传递的纤维公式均不依赖代表元。

[第十九章](19_finite_covering_transfer_and_homology.md)所定义的传递将每条链的全部提升相加。位于原纤维 $u=0$ 的一个闭环提升至第 $j$ 个纤维 $s=j$ 时，在覆盖空间柱体的纤维坐标中，该类为 $A^{-j}v$，因为该段的覆盖映射由 $A^j$ 确定。各提升可在粘合前的柱体中沿区间参数同伦至 $s=0$，确定对应的同调类。各同调类之和为 $\sum_{j=0}^{r-1}A^{-j}v$。模 $(A^r-\mathrm{id})\mathbb Z^d$，$A^r$ 诱导的变换为恒等，所以这与 $N_rv$ 同类。截面基本圈的全部提升之和恰为覆盖空间截面的基本圈。由线性性得到第二个公式。在原空间的纤维余核上，每个 $A^j$ 都等于恒等，故 $\pi_{r*}\operatorname{tr}_r=r\,\mathrm{id}$，与覆盖次数一致。

**例 40.3（一次覆盖可带来新的挠元）。** 取
$$
A=\begin{pmatrix}2&1\\1&1\end{pmatrix}.
$$
$A-\mathrm{id}$ 的行列式为 $-1$，所以原纤维在 $H_1(M_A)$ 中的像为零。而在二重覆盖中，$A^2-\mathrm{id}=\left(\begin{smallmatrix}4&3\\3&1\end{smallmatrix}\right)$，其矩阵元素的最大公因数为一、行列式为 $-5$，纤维贡献变成循环群 $\mathbb Z/5\mathbb Z$。这些新增挠类在覆盖诱导同态下均为零；覆盖空间的整系数同调不必与原空间同构。

## 习题

<div data-mb-exercise="ch40-ex01">

取 $A=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$。求 $M_A$ 的全部整系数同调，再检验纤维中的两条坐标圈在总空间 $H_1$ 中的关系。

</div>

<div data-mb-exercise="ch40-ex02">

取 $A=\operatorname{diag}(1,-1)$。求 $M_A$ 的全部整系数同调，并说明为什么底圆的二重覆盖恰好是它的定向双覆盖。

</div>

<div data-mb-exercise="ch40-ex03">

取 $A=\left(\begin{smallmatrix}1&3\\0&1\end{smallmatrix}\right)$ 和 $r=2$，用 $e_1,e_2$ 表示纤维的坐标圈。写出覆盖前后的一次群、两条纤维生成元与截面生成元在覆盖诱导同态和传递下的像，再求 $\ker\pi_{2*}$。

</div>

<div data-mb-exercise="ch40-ex04">

对例 40.3 的矩阵，求三重覆盖上的 $H_1$ 和 $H_2$。说明纤维挠子群的阶，并判断它是否为循环群。

</div>

<div data-mb-exercise="ch40-ex05">

比较矩阵 $A=\left(\begin{smallmatrix}5&2\\2&1\end{smallmatrix}\right)$ 与 $B=\left(\begin{smallmatrix}6&-1\\1&0\end{smallmatrix}\right)$ 得到的两个三维环面束。验证它们有相同的迹、行列式和有理 Betti 数，却有不同的整系数一次挠子群。

</div>
