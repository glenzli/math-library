# 第二十二章　Orlik–Solomon 代数：断圈怎样从计数变成一组基

从一个回路里删去最小元素，能用断圈相消读出拟阵特征多项式。但同样的顺序还可以做一件更具体的事：给每个元素一个外代数生成元，将整个回路的边界写成一条关系。这样，含断圈的乘积可以改写为别的乘积，不过「能改写」还不足以说明留下的各项没有关系。我们用一条闭集旗标逐层读取外代数乘积：对于每个无断圈集，它最后得到一个只在合适位置出现的单位系数，从而证明这些乘积确是一组自然的基。

## 22.1　把回路的边界设为零

令 $M$ 为有限拟阵，底集 $E$ 带一个全序，$k$ 为域。令 $\Lambda_M$ 为一次元 $e_a$（$a\in E$）生成的外代数。若 $S=\{a_1<\cdots<a_p\}$，写 $e_S=e_{a_1}\wedge\cdots\wedge e_{a_p}$。空乘积为 $1$。次数减一的算子 $\partial$ 定义为 $\partial e_a=1$ 并满足带符号的 Leibniz 公式：

$$
\partial(e_{a_1}\wedge\cdots\wedge e_{a_p})
=\sum_{j=1}^p(-1)^{j-1}
 e_{a_1}\wedge\cdots\wedge\widehat e_{a_j}\wedge\cdots\wedge e_{a_p}.
$$

因为删两处的两个顺序有相反符号，$\partial^2=0$。外代数里始终要求 $e_a^2=0$，即使 $k$ 的特征为二也如此。**Orlik–Solomon 代数**定义为

$$
A(M)=\Lambda_M/J_M,\qquad J_M=(\partial e_C\mid C\text{ 是 }M\text{ 的回路}).
\tag{22.1}
$$

这份理想与选择的底集全序无关：换回路的书写次序只是将对应生成元乘以一个单位符号。由 $\partial^2=0$ 与 Leibniz 公式，$J_M$ 在 $\partial$ 作用下稳定，所以 $\partial$ 也下降到商中。

**引理 22.1（相依集合与它的边界同时消失）。** 若 $S$ 相依，则 $e_S,\partial e_S$ 均属于 $J_M$。若有环元，$A(M)$ 为零代数。

**证明。** 取包含在 $S$ 中的回路 $C$ 与 $a\in C$。将 $\partial e_C$ 乘以 $e_a$，除删除 $a$ 的那项外，其余项因重复含 $e_a$ 而为零；留下 $\pm e_C$，故 $e_C\in J_M$，再楔上余下的元素得 $e_S\in J_M$。由理想在 $\partial$ 下稳定，$\partial e_S$ 也属于理想。若 $a$ 是环元，它自身是单元素回路，边界是 $1$，故整个商为零。

## 22.2　无断圈集怎样张成商

沿用[第七章的断圈约定](07_characteristic_polynomial_and_broken_circuits.md)，从每个回路 $C$ 删除最小元素 $a$，所得 $C\setminus\{a\}$ 是一份断圈。无断圈集简称 NBC 集。

**命题 22.2（改写会变得字典序更小）。** 任一次数的 $A(M)$ 都由同次数的 NBC 单项式张成。

**证明。** 相依乘积已由引理 22.1 杀掉。若独立集合 $S$ 仍含断圈 $C\setminus\{a\}$，则 $a\notin S$，否则 $S$ 会含完整回路。关系 $\partial e_C=0$ 将去掉 $a$ 的一项改写成去掉其他 $c\in C$ 的项之和（各带符号）。楔乘 $S$ 中不在断圈里的元素后，得到把原集合中某个 $c>a$ 换成 $a$ 的各项。重排若有重复项则为零，否则递增元素列在字典序上严格变小；次序有限，故重复改写必停在零或 NBC 单项式的线性组合。当有环元时商为零，断圈含空集，也没有任何 NBC 集，结论仍成立。

## 22.3　闭集旗标分辨留下的各个乘积

下面设 $M$ 无环元，所以 $\operatorname{cl}(\varnothing)=\varnothing$。取一条闭集旗标 $\mathcal F\colon\varnothing=F_0\subsetneq F_1\subsetneq\cdots\subsetneq F_p$，其中 $r(F_j)=j$。另取 $p$ 个新的外代数一次元 $x_1,\ldots,x_p$。将 $e_a$ 送到 $x_j$（若 $a\in F_j\setminus F_{j-1}$），在 $F_p$ 之外的送到零，得到外代数同态 $\phi_{\mathcal F}$。把 $\phi_{\mathcal F}$ 的 $x_1\wedge\cdots\wedge x_p$ 系数记为配对值。

**引理 22.3（旗标配对在商里仍定义良好）。** 对任何旗标 $\mathcal F$，$\phi_{\mathcal F}$ 杀掉 $J_M$。

**证明。** 若一个回路 $C$ 不全在 $F_p$，则必有至少两个元素在外；若只有一个，其他元素均在闭集 $F_p$，该回路的最后一项属其余元素的闭包，也该在 $F_p$，矛盾。因此删去任意一个元素仍有元素映为零，$\phi_{\mathcal F}(\partial e_C)=0$。若 $C$ 全在 $F_p$，取它所用到的最高一层 $F_j\setminus F_{j-1}$。若这一层只有一个元素，那个元素同样会因回路其余部分而被迫进入闭集 $F_{j-1}$，所以最高层至少有两个。这两个生成元映为同一个 $x_j$，故 $\phi_{\mathcal F}(e_C)=0$。在由 $F_p$ 内元素生成的外代数上，$\phi_{\mathcal F}$ 与两边的 $\partial$ 交换，因为二者都在每个被保留的生成元上给 $\partial e_a=\partial x_j=1$，并满足同一个 Leibniz 公式。故 $\phi_{\mathcal F}(\partial e_C)=\partial\phi_{\mathcal F}(e_C)=0$。

**定理 22.4（NBC 基）。** 对每个 $p$，$A^p(M)$ 中的 NBC 单项式构成一组基。若 $r=r(M)$，在形式变量 $t$ 下的分次维数多项式满足

$$
\sum_{p\ge0}\dim_k A^p(M)t^p=(-t)^r\,\chi_M(-t^{-1}).
\tag{22.2}
$$

**证明。** 下面验证线性无关。对 NBC 集 $I=\{i_1<\cdots<i_p\}$，令 $F_j=\operatorname{cl}\{i_{p-j+1},\ldots,i_p\}$；由于 $I$ 独立，这是一条所需的旗标。每个后缀的第一个元素 $i_{p-j+1}$ 恰是 $F_j$ 的最小元素。否则存在 $a<i_{p-j+1}$ 属于该后缀的闭包；因为后缀独立，向它加上 $a$ 会产生一个含 $a$ 的回路，其余元素都在后缀内。这个回路的最小元素正是 $a$，故后缀含有断圈，矛盾。因而 $i_{p-j+1}$ 也就是第 $j$ 层的最小元素（它不可被严格更短的后缀张成）。

用这条旗标读取另一个 NBC 集 $B$ 的乘积。配对非零要求 $B$ 恰每层取一个元素，这个元素至少等于本层的 $i_{p-j+1}$。把两边重新按增序排好，$B$ 的第 $\ell$ 个元素仍至少是 $i_\ell$：否则 $B$ 有至少 $\ell$ 个元素小于 $i_\ell$，它们却必须来自最小元素小于 $i_\ell$ 的层，而那样的层只有 $\ell-1$ 个。因此若 $B$ 字典序早于 $I$，这项配对为零；若 $B=I$，配对为 $\pm1$，因为逆序出现了恰一份每层的生成元。用字典序排列 NBC 集和相应的旗标，就得到对角为单位的三角矩阵，所以这些单项式在商中线性无关。次数零时基元素 $1$ 单独处理；有环元则沿命题 22.2 的零代数情况。

最后用[Whitney 的断圈公式](07_characteristic_polynomial_and_broken_circuits.md)，设 $b_p$ 为大小 $p$ 的 NBC 集数，它是 $\chi_M(q)=\sum_p(-1)^p b_p q^{r-p}$ 的交错系数。用 $-t^{-1}$ 代入并乘 $(-t)^r$，即给 (22.2)。基取决于顺序，但分次维数和代数本身不取决于顺序。

## 习题

<div data-mb-exercise="ch22-ex01">

对 $U_{2,4}$ 与顺序 $1<2<3<4$，列出 NBC 基在各次数的数量，并将 $e_2\wedge e_3$ 写为基向量的组合。

</div>

<div data-mb-exercise="ch22-ex02">

将三角形的图拟阵与一个余环元 $4$ 直和，按 $1<2<3<4$ 排序。列出二次、三次 NBC 基，并用它们求分次维数多项式。

</div>

<div data-mb-exercise="ch22-ex03">

在 $U_{1,3}$ 中用二元素回路关系求一次部分的维数，并解释为什么所有二次项都是零。若另加一个环元，会发生什么？

</div>

<div data-mb-exercise="ch22-ex04">

在三角形拟阵中，取两个 NBC 基 $I=\{1,2\}$、$J=\{1,3\}$。分别写出它们的闭集旗标与对这两个单项式的 $2\times2$ 配对矩阵。

</div>

<div data-mb-exercise="ch22-ex05">

设 $M$ 无环元且 $E$ 非空。固定 $a\in E$，用左楔 $h(\eta)=e_a\wedge\eta$ 证明在 $(A(M),\partial)$ 中 $\partial h+h\partial=\mathrm{id}$。这是否与 $A^p(M)$ 往往非零矛盾？

</div>

[查看本章题解](SOLUTIONS.md#第二十二章)

## 延伸阅读

[Peter Orlik 与 Louis Solomon, *Combinatorics and topology of complements of hyperplanes*](https://doi.org/10.1007/BF01392549) 将回路关系用于超平面补空间。这里先在任意拟阵上证明分次基；下一章才引入实际的对数微分式。
