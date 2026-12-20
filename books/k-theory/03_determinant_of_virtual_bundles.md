# 第三章　虚向量丛的秩与行列式

在圆周上，平凡实线丛和 Möbius 线丛的纤维都是一维实向量空间。逐点比较，任何一对纤维都同构；把纤维连同它们随底点变化的方式一起比较，两条线丛却不同构。到了 Grothendieck 群里，这个区别还在吗？单凭不同构不能作答，因为群完成允许在两边直和同一个辅助丛，再比较所得的丛。添上辅助丛之后，两边的秩依旧相等。我们需要另一个量：它既要看得见两条线丛的差别，又要允许消去共同添上的那一项。最高外幂提供了这样的量。它从每个纤维抽出一条线，同时保留这些线在局部换标架时的变换信息。

## 3.1 从实际的秩到虚秩

固定一个非空连通紧 Hausdorff 空间 $X$。所用的向量丛都是有限秩实向量丛，丛同构覆盖底空间的恒等映射。记平凡线丛为 $\mathbf 1_X=X\times\mathbb R$，零丛为 $0_X=X\times\{0\}$。 它们分别是第二章的 $\varepsilon_X^1$ 和 $\varepsilon_X^0$。

**定义 3.1（虚向量丛）。** 按第二章命题 2.5 与定义 2.8，同一底空间上的有限秩实向量丛的同构类在直和下构成交换幺半群 $V(X)=V_{\mathbb R}(X)$，单位元是零丛的同构类。它的 Grothendieck 群记为 $KO^0(X)$。群中的元素称为**虚向量丛**。记 $E$ 的同构类在群中的像为 $[E]$，则每个虚向量丛都可以写成 $[E]-[F]$。

第一章定义 1.4、定义 1.6 和命题 1.8 所用的二元组判据适用于任意交换幺半群，不要求消去律：$(a,b)$ 与 $(a',b')$ 表示同一群元素，当且仅当存在幺半群元素 $c$，使 $a+b'+c=a'+b+c$。用在 $V(X)$ 上，就是
$$
[E]-[F]=[E']-[F']
\quad\Longleftrightarrow\quad
E\oplus F'\oplus H\cong E'\oplus F\oplus H
\quad\text{对某个 }X\text{ 上的有限秩实向量丛 }H.
\tag{3.1}
$$

**命题 3.2（虚秩）。** 设 $X$ 为非空连通紧 Hausdorff 空间。$X$ 上任一有限秩实向量丛 $E$ 的纤维维数为常数，记为 $\operatorname{rk}E$。公式
$$
\operatorname{rk}([E]-[F])=\operatorname{rk}E-\operatorname{rk}F
$$
与虚差的表示无关，并定义群同态 $\operatorname{rk}:KO^0(X)\to\mathbb Z$。

**证明。** 局部平凡化使纤维维数在每个平凡邻域上恒定。任选一点 $x_0\in X$，纤维维数等于 $\dim E_{x_0}$ 的点构成非空开集，其补集也开。由连通性，这个开集就是 $X$。

丛同构保持纤维维数，直和使纤维维数相加。若两组虚差相等，式 (3.1) 给出的同构便推出
$$
\operatorname{rk}E+\operatorname{rk}F'+\operatorname{rk}H
=\operatorname{rk}E'+\operatorname{rk}F+\operatorname{rk}H.
$$
在整数中消去 $\operatorname{rk}H$，再移项，便得到两组虚差的秩相等。两个虚差相加，是分别对正项和负项取直和；直和的秩可加，因此虚秩是群同态。

**例 3.3（连通性用在哪里）。** 第二章例题 2.6 已给出离散两点上秩可不相同的情形。局部平凡性只给出局部常值的秩；连通性才让它成为一个对所有纤维通用的整数。

## 3.2 从标架到行列式线

一套局部标架给每个纤维选了一组有序基。秩只数这组基有几个向量。最高外幂则把整组基变成一个生成元；换标架时，这个生成元只乘上一个非零实数。

**定义 3.4（行列式线）。** 设 $E$ 是 $X$ 上秩为 $r$ 的实向量丛。若 $r=0$，规定 $\det E=\mathbf 1_X$，并把空外积记为 $1$。若 $r>0$，先取各纤维最高外幂 $\bigwedge^r E_x$ 的集合不交并，投影到 $X$。在线性代数中，若 $e_1,\ldots,e_r$ 是 $E_x$ 的一组基，则 $e_1\wedge\cdots\wedge e_r$ 是 $\bigwedge^r E_x$ 的一组基。

对 $E$ 在开集 $U_\alpha$ 上的局部标架 $(e_{\alpha,1},\ldots,e_{\alpha,r})$，记
$$
\omega_\alpha(x)=e_{\alpha,1}(x)\wedge\cdots\wedge e_{\alpha,r}(x).
$$
用 $(x,t)\mapsto t\omega_\alpha(x)$ 将 $U_\alpha\times\mathbb R$ 映到这部分纤维上。规定一个集合为开集，当且仅当它在每张这样的图中的原像都是开集。这给出的线丛称为 $E$ 的**行列式线**，记为 $\det E$。

**命题 3.5（换标架与同构）。** 设 $X$ 为非空连通紧 Hausdorff 空间，$E,E'$ 为 $X$ 上的有限秩实向量丛。定义 3.4 的局部图给出与标架选择无关的实线丛结构。若 $T:E\to E'$ 是丛同构，则逐纤维取最高外幂给出同构 $\det T:\det E\to\det E'$。特别地，若 $L$ 是实线丛，则 $\det L\cong L$。

**证明。** 先设 $r>0$。在两个标架的重叠开集上，令 $G_{\alpha\beta}(x)$ 的第 $j$ 列是 $e_{\beta,j}(x)$ 在 $\alpha$ 标架下的坐标。局部平凡化保证矩阵元连续，而两套向量都是基，所以矩阵可逆。将
$$
e_{\beta,j}=\sum_{i=1}^r e_{\alpha,i}(G_{\alpha\beta})_{ij}
$$
代入 $\omega_\beta$。由外积的多重线性和交替性，指标重复的项为零；其余项按排列的符号合并，系数就是行列式。因此
$$
\omega_\beta=(\det G_{\alpha\beta})\,\omega_\alpha.
\tag{3.2}
$$
也就是说，同一个向量若在 $\beta$ 图中坐标为 $t_\beta$，在 $\alpha$ 图中坐标就是 $t_\alpha=(\det G_{\alpha\beta})t_\beta$。

这个换图映射连续，逆映射用非零函数 $\det G_{\alpha\beta}$ 的倒数，也连续。因此一张图中的开集在重叠部分换到另一张图中仍是开集。按定义 3.4 的开集判定，每张图都是到其开像的同胚；投影在图中是第一坐标，且每张图逐纤维线性。这就给出了局部平凡的线丛。不同纤维中的点可用底空间的分离邻域分开，同一纤维中的点可在一张开图中分开。对于另外选取的标架，式 (3.2) 仍适用，故加入它们的图不会改变开集判定。

若 $T:E\to E'$ 是同构，$Te_{\alpha,1},\ldots,Te_{\alpha,r}$ 是 $E'$ 的局部标架。逐纤维取 $\bigwedge^r T_x$ 把 $\omega_\alpha$ 送到这组标架的最高外积，在相应的两张图中保持坐标不变，因而连续且有连续逆。秩为零时，行列式线都是平凡线，零次外幂上的映射是恒等映射。秩为一时，$\bigwedge^1 L_x=L_x$，行列式线的图就是原来线丛的图。

## 3.3 直和对应张量积

两条实线丛的张量积逐纤维取实张量积。在共同的平凡邻域上，若各自的标架为 $u,v$，张量积就以 $u\otimes v$ 作标架。把 $u,v$ 分别换成 $au,bv$，张量标架就乘上 $ab$。这正好对应直和标架的分块对角转换矩阵。

**命题 3.6（直和的行列式）。** 设 $X$ 为非空连通紧 Hausdorff 空间，$E,F$ 是 $X$ 上的有限秩实向量丛，允许秩为零。按先 $E$ 后 $F$ 的顺序拼接标架，可构造线丛同构
$$
D_{E,F}:\det E\otimes\det F\xrightarrow{\ \cong\ }\det(E\oplus F).
$$

**证明。** 先设两丛的秩均为正。在各自平凡邻域的交上同时取标架。将 $E$ 的标架放在直和的第一项，$F$ 的放在第二项，依次拼成 $E\oplus F$ 的标架。记三组标架的最高外积为 $\omega_E,\omega_F,\omega_{E\oplus F}$。在这个开集上，把 $\omega_E\otimes\omega_F$ 送到 $\omega_{E\oplus F}$，再逐纤维线性延拓。这在两边的局部图中保持坐标不变，因而是局部线丛同构。

在重叠开集上，若两丛的转换矩阵分别是 $G,B$，拼接标架的转换矩阵就是以 $G,B$ 为对角块的分块对角矩阵。由命题 3.5 的换基公式，右边的生成元乘上 $\det G\,\det B$；左边的张量生成元也乘上这个因子。所以两套局部映射在重叠处一致，给出整个 $X$ 上的同构。

若一方秩为零，按定义 3.4 用 $1$ 作空外积，拼接时只留下另一方的标架。同构就是平凡线因子上的标量乘法。若双方都为零，逐纤维就是 $\mathbb R\otimes_{\mathbb R}\mathbb R\to\mathbb R$ 的乘法同构。

## 3.4 给虚差取行列式

秩的公式用的是整数减法。若把行列式也写成 $\det E-\det F$，就遇到了一个问题：两条线丛的直和已经不是线丛。命题 3.6 指出了合适的运算是张量积。在这个运算下，对偶线丛扮演逆元的角色。

**命题 3.7（实线丛的张量积群）。** 设 $X$ 为非空连通紧 Hausdorff 空间，以 $\langle L\rangle$ 记 $X$ 上实线丛 $L$ 的同构类。这些同构类以张量积为乘法，构成交换群 $\operatorname{Pic}_{\mathbb R}(X)$。单位元是 $\langle\mathbf 1_X\rangle$，$\langle L\rangle$ 的逆元是对偶线丛的类 $\langle L^\vee\rangle$。

**证明。** 张量积尊重线丛同构：对两个同构逐纤维取张量积，在局部标架中的乘数就是两个同构各自乘数的积，连续且非零。结合、交换和单位同构分别由张量的重新加括号、交换因子和标量乘法给出。这些逐纤维映射把一侧的局部张量标架送到另一侧的对应标架，故都是丛同构。

对偶线丛的纤维是 $L_x$ 的实线性对偶。若 $u$ 是 $L$ 的局部标架，它的对偶标架 $u^\vee$ 由 $u^\vee(u)=1$ 确定；$u$ 乘上非零函数 $a$ 时，$u^\vee$ 就乘上 $a^{-1}$。逐纤维求值给出
$$
L\otimes L^\vee\longrightarrow \mathbf 1_X,\qquad
v\otimes\lambda\longmapsto (x,\lambda(v)),
\quad v\in L_x,\ \lambda\in L_x^\vee.
$$
它把 $u\otimes u^\vee$ 送到平凡线的标架 $1$，因此是线丛同构。这就给出了逆元。

**命题 3.8（虚行列式）。** 设 $X$ 为非空连通紧 Hausdorff 空间。对 $X$ 上任意有限秩实向量丛 $E,F$，公式
$$
\det([E]-[F])=\big\langle\det E\otimes(\det F)^\vee\big\rangle
$$
与虚差的表示无关，并定义群同态 $\det:KO^0(X)\to\operatorname{Pic}_{\mathbb R}(X)$。它是唯一满足 $\det([E])=\langle\det E\rangle$ 的群同态。

**证明。** 对任一实际向量丛 $A$，记 $d_A=\langle\det A\rangle$。若 $[E]-[F]=[E']-[F']$，式 (3.1) 给出辅助丛 $H$。由命题 3.5 的同构不变性和命题 3.6 的直和公式，得到
$$
d_Ed_{F'}d_H=d_{E'}d_Fd_H.
$$
在命题 3.7 的张量积群中，可以消去 $d_H$，再乘上 $d_F^{-1}d_{F'}^{-1}$，得到 $d_Ed_F^{-1}=d_{E'}d_{F'}^{-1}$。消去发生在线丛的张量积群里，并没有假定向量丛能在直和中消去。

两个虚差 $[E]-[F]$ 与 $[A]-[B]$ 的和是 $[E\oplus A]-[F\oplus B]$。再由命题 3.6，
$$
d_{E\oplus A}d_{F\oplus B}^{-1}
=(d_Ed_F^{-1})(d_Ad_B^{-1}),
$$
所以该映射是群同态。定义 3.4 给出 $\det 0_X=\mathbf 1_X$，于是取 $F=0_X$ 就得到 $\det([E])=d_E$。每个虚类都是两个实际丛的类之差，故这个同态是唯一的。

## 3.5 圆周上的两条线丛

把底空间取为 $S^1$。按第二章例题 2.7：Möbius 实线丛 $M\to S^1$ 不同构于平凡线丛 $\mathbf 1_{S^1}$。

**例题 3.9（秩为零的非零虚类）。** 设 $M\to S^1$ 是 Möbius 实线丛。比较 $[M]$ 与 $[\mathbf 1_{S^1}]$ 的秩和行列式，并判断虚差 $\mu=[M]-[\mathbf 1_{S^1}]$ 是否为零。

**解。** 两条线丛的秩都是 $1$，所以由命题 3.2，$\operatorname{rk}\mu=0$。由命题 3.5，线丛的行列式线就是它自身的同构类所代表的线丛。因此 $[M]$ 的行列式是 $\langle M\rangle$，而 $[\mathbf 1_{S^1}]$ 的行列式是 $\langle\mathbf 1_{S^1}\rangle$。由命题 3.8，
$$
\det(\mu)=\langle M\rangle\ne\langle\mathbf 1_{S^1}\rangle=\det(0).
$$
故 $\mu\ne 0$。按式 (3.1)，这还说明：不论选取哪个 $S^1$ 上的有限秩实向量丛 $H$，$M\oplus H$ 都不同构于 $\mathbf 1_{S^1}\oplus H$。 第二章已有稳定同构的判别；这里给出了用行列式线直接排除同构的办法。

**例 3.10（行列式相同，秩却不同）。** 在任意非空连通紧 Hausdorff 空间 $X$ 上，$[\mathbf 1_X]$ 和零类的行列式都是 $\langle\mathbf 1_X\rangle$，这是命题 3.5 和 3.8 的直接应用。但由命题 3.2，它们的秩分别是 $1$ 和 $0$，所以两个类不相等。行列式能看见秩漏掉的区别，却不能替代秩。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 设 $(e_1,e_2)$ 是秩二实向量丛 $E$ 在开集 $U\subseteq X$ 上的标架，$a,b:U\to\mathbb R$ 连续。令 $f_1=e_1+ae_2$、$f_2=be_1+e_2$。求 $(f_1,f_2)$ 成为 $U$ 上标架的充要条件。条件满足时，若 $\det E$ 的一个纤维向量在 $f_1\wedge f_2$ 下的坐标为 $t$，求它在 $e_1\wedge e_2$ 下的坐标。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 设 $E,F$ 是 $X$ 上秩分别为 $r,s$ 的实向量丛，$\sigma:E\oplus F\to F\oplus E$ 交换直和因子，$\tau:\det E\otimes\det F\to\det F\otimes\det E$ 交换张量因子。用命题 3.6 的同构 $D_{E,F}$，求 $c\in\{1,-1\}$ 使
$$
\det(\sigma)\circ D_{E,F}=c\,D_{F,E}\circ\tau.
$$
说明一方秩为零时的结果。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 设 $E,F$ 是 $X$ 上的有限秩实向量丛，$L,N$ 是 $X$ 上的实线丛。已知 $[E\oplus L]=[F\oplus N]$。证明 $\operatorname{rk}E=\operatorname{rk}F$，并用 $\det E,\det F,L$ 写出一条与 $N$ 同构的线丛。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 给定 $X$ 上一条实线丛 $L$，对每个整数 $n$ 令 $\xi_n=[L]+(n-1)[\mathbf 1_X]$。求 $\xi_n$ 的秩和行列式。对给定的 $L$，确定哪些 $n$ 使 $\xi_n$ 可以写成某个实际向量丛的类 $[E]$。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 证明任意实线丛 $L\to X$ 都满足 $L\otimes L\cong\mathbf 1_X$，并推出对每个 $\xi\in KO^0(X)$，都有 $\det(2\xi)=\langle\mathbf 1_X\rangle$。

可用以下已知事实：紧 Hausdorff 空间的任意有限开覆盖 $U_1,\ldots,U_m$ 都有从属于它的连续单位分解。也就是说，存在连续函数 $\rho_i:X\to[0,1]$，满足 $\sum_i\rho_i=1$，且每个 $\rho_i$ 的支集 $\overline{\{x:\rho_i(x)\ne 0\}}$ 包含在 $U_i$ 中。

</div>
