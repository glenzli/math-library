# 第四十章　环面束的整同调与底圆循环覆盖

两个三维空间绕一圈后都把环面拼回去，实系数同调甚至可以完全相同，但整系数下一个可能出现四阶循环，另一个只有二阶循环。这个差别留在环面两条基本方向的整数格子中。把底圆改为多绕几圈后，拼接矩阵变成它的幂；旧循环怎样提升、怎样压回去，则由矩阵幂的和来记录。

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

**证明。** 圆的积给环面的同调基：选择 $k$ 条坐标轴、沿它们取基本类并作外积。这个基可写成 $\bigwedge^k\mathbb Z^d$。对偶的上同调基是 $k$ 个坐标一次类的有序杯积。一次链在 $f_A$ 下按 $A$ 变换，因此一次上同调按其对偶变换；由拉回保持杯积，和各基元素配对后，$k$ 次同调变换的矩阵条目正是 $A$ 的相应 $k$ 阶子式，即 $\bigwedge^k A$。于是[第三十九章的短正合列](39_mapping_torus_relative_homology_and_wang_sequence.md)两端就是（40.1）右边的两群。整数自由群的子群自由，故右端是自由群，短列可分裂。

对 $k=1$，用投影将 $(M_A,T^d)$ 与 $(S^1,*)$ 的长列比较，得到（39.1）右端连接恰对应 $p_{A*}:H_1(M_A)\to H_1(S^1)$，因为连通环面上一点给 $H_0$ 的正生成元。截面 $[0,s]$ 的投影度数为一，因而其 $t_A$ 给出这次分裂。这并未给其他次数指定分裂。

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
这里除以零理想给 $\mathbb Z$，更高次皆零。相应三维流形可定向恰当且仅当 $\det A=1$：局部由环面和参数的积定向，贴合只有环面方向可能翻转；绕固定点截面一周正好检测这个翻转。

满秩的二阶整数矩阵 $B$ 的余核可直接用不变因子读出：令 $g$ 为全部条目的正最大公因数，则
$$
\operatorname{coker}B\cong
\mathbb Z/g\mathbb Z\oplus\mathbb Z/(|\det B|/g)\mathbb Z .
$$
这就是 Smith 标准形：整可逆行列变换保留条目生成的理想及行列式的绝对值，化成整除有序的对角后，第一个不变因子就是该理想的正生成元。只看 $|\det B|$ 会漏掉群是否循环。

## 40.2　底圆多绕以后，一次循环的压回与搬运

对正整数 $r$，将 $M_{A^r}$ 的参数拉长为 $[0,r]$，仍以 $(x,r)\sim(A^r x,0)$ 贴合。取 $s\in[0,r]$ 并写 $s=j+u$，其中 $j$ 是整数、$0\le u\le1$。在第 $j$ 段定义
$$
\pi_r([x,s])=[f_A^j(x),u]\in M_A .
$$
段端处两种写法相差一次原粘合，故相同。沿底圆的每段小弧作局部乘积坐标，这就是底圆 $r$ 重覆盖的拉回，因而是 $r$ 重覆盖。它对两条固定点截面也给 $r$ 重圆覆盖。设
$$
N_r=\mathrm{id}+A+\cdots+A^{r-1}.
$$

**定理 40.2（一次同调上的覆盖映射与传递）。** 在（40.2）的两份分裂下，覆盖所诱导的同调映射和向上的传递分别为
$$
\begin{aligned}
\pi_{r*}:&\quad ([v],m t_{A^r})\longmapsto([v],rm t_A),\\
\operatorname{tr}_r:&\quad ([v],m t_A)\longmapsto([N_r v],m t_{A^r}).
\end{aligned}
\tag{40.4}
$$
第一行的 $[v]$ 由模 $(A^r-\mathrm{id})\mathbb Z^d$ 改为模 $(A-\mathrm{id})\mathbb Z^d$；第二行相反。

**证明。** 在最初的纤维 $s=0$ 上，覆盖映射是恒等，而在截面上度数是 $r$。再由
$$
(A-\mathrm{id})N_r=N_r(A-\mathrm{id})=A^r-\mathrm{id},
$$
可见压回和传递的纤维公式均不依赖代表元。

具体看[第十九章](19_finite_covering_transfer_and_homology.md)定义的传递：它将每条链的全部提升相加。位于原纤维 $u=0$ 的一个闭环提到第 $j$ 个纤维 $s=j$ 时，在长柱自己的空间坐标中类为 $A^{-j}v$，因为该段压回时用 $A^j$。每个提升可在未粘合的长柱内部沿参数移动回 $s=0$，得到同一个类。求和为 $\sum_{j=0}^{r-1}A^{-j}v$。模 $(A^r-\mathrm{id})\mathbb Z^d$，$A^r$ 作用是恒等，所以这与 $N_rv$ 同类。截面基圈的全部提升恰拼成长截面的一圈。两部分相加就是第二行。在纤维的原余核上，每个 $A^j$ 都等于恒等，故 $\pi_{r*}\operatorname{tr}_r=r\,\mathrm{id}$，与覆盖次数一致。

**例 40.3（一次覆盖可带来新的挠元）。** 取
$$
A=\begin{pmatrix}2&1\\1&1\end{pmatrix}.
$$
$A-\mathrm{id}$ 的行列式为 $-1$，所以原纤维在 $H_1(M_A)$ 中不给任何类。可是在二重覆盖中，$A^2-\mathrm{id}=\left(\begin{smallmatrix}4&3\\3&1\end{smallmatrix}\right)$，其条目最大公因数为一、行列式为 $-5$，纤维贡献变成循环群 $\mathbb Z/5\mathbb Z$。这些新挠类全部被压为零；覆盖上和覆盖下的整同调不必只是复制。

## 习题

<div data-mb-exercise="ch40-ex01">

取 $A=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$。求 $M_A$ 的全部整系数同调，再检验纤维中的两条坐标圈在总空间 $H_1$ 中的关系。

</div>

<div data-mb-exercise="ch40-ex02">

取 $A=\operatorname{diag}(1,-1)$。求 $M_A$ 的全部整系数同调，并说明为什么底圆的二重覆盖恰好是它的定向双覆盖。

</div>

<div data-mb-exercise="ch40-ex03">

取 $A=\left(\begin{smallmatrix}1&3\\0&1\end{smallmatrix}\right)$ 和 $r=2$，用 $e_1,e_2$ 表示纤维的坐标圈。写出覆盖前后的一次群、两条纤维生成元与截面生成元在压回和传递下的像，再求 $\ker\pi_{2*}$。

</div>

<div data-mb-exercise="ch40-ex04">

对例 40.3 的矩阵，求三重覆盖上的 $H_1$ 和 $H_2$。说明纤维挠子群的阶，并判断它是否为循环群。

</div>

<div data-mb-exercise="ch40-ex05">

比较矩阵 $A=\left(\begin{smallmatrix}5&2\\2&1\end{smallmatrix}\right)$ 与 $B=\left(\begin{smallmatrix}6&-1\\1&0\end{smallmatrix}\right)$ 得到的两个三维环面束。验证它们有相同的迹、行列式和有理 Betti 数，却有不同的整系数一次挠子群。

</div>
