# 习题解答

## 第一章

[返回本章习题](01_essential_right_ideals_and_regular_elements.md#习题)

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 任一非零子模 $N\subseteq\mathbb Z^2$ 含某个非零向量 $(m,n)$。其六倍 $(6m,6n)$ 仍非零，属于 $N$ 且在 $E$ 中，所以 $E$ 本质。条件 $f(z)\in E$ 等价于 $2$ 整除 $3z$ 且 $3$ 整除 $2z$，即 $6$ 整除 $z$。所以 $f^{-1}(E)=6\mathbb Z$。对任一非零子群 $H\subseteq\mathbb Z$，取 $h\in H\setminus\{0\}$，则 $6h$ 是 $H$ 与 $6\mathbb Z$ 的共同非零元素，直接验证了本质性。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 若交换整环 $A$ 的两个理想 $I,J$ 非零，取非零 $a\in I,b\in J$，则 $ab=ba$ 非零且同时属于 $I,J$。因此 $A_A$ 均匀。$\mathbb Z^2$ 的两条坐标轴都是非零子模且相交为零，故 $\mathbb Z^2$ 非均匀。练习 1.1 中的 $2\mathbb Z\oplus 3\mathbb Z$ 是它的本质子模。两项分别同构于 $\mathbb Z_{\mathbb Z}$，故都是均匀模。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 若 $aRa=0$，双边理想 $RaR$ 的任意两个单项式之积形如 $r a(s t)a u$，所以都为零。由双线性得 $(RaR)^2=0$。若 $R$ 半素，则 $RaR=0$，而 $a\in RaR$，故 $a=0$。反过来，若条件对每个 $a$ 都成立，取任意平方为零的双边理想 $I$。每个 $a\in I$ 都有 $(aR)a\subseteq I^2=0$，所以 $a=0$，得到 $I=0$。在双数环中，$\epsilon\ne0$，且 $\epsilon(c+d\epsilon)\epsilon=0$ 对任意 $c,d\in k$ 成立，给出违例。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 记
$$
s^\#=\begin{pmatrix}3&-1\\0&2\end{pmatrix}.
$$
有 $ss^\#=s^\#s=6I_2$。若 $sx=0$，左乘 $s^\#$ 得 $6x=0$，所以 $x=0$。若 $xs=0$，右乘 $s^\#$ 也得 $x=0$。故 $s$ 正则。可取 $t=6I_2$，它从两侧左、右乘都只把全部整数条目乘六，因此也正则。再取
$$
b=s^\#a=\begin{pmatrix}1&-1\\4&2\end{pmatrix}.
$$
则 $sb=ss^\#a=6a=at$，满足所需的右 Ore 等式。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 右 Noether 条件对所有右理想给升链条件，当然覆盖右湮灭子。若有无穷个非零右理想构成内部直和，从中取出一个可数列，有限部分和形成严格升链，与右 Noether 性矛盾。故右 Noether 环右 Goldie。含幺 $k$-代数的右理想都对乘以 $k$ 中的标量封闭，因此是 $k$-子空间。有限维时子空间升链必稳定，所以环右 Noether，也右 Goldie。$k[\epsilon]/(\epsilon^2)$ 是二维含幺代数，其中 $(\epsilon)\ne0$ 且 $(\epsilon)^2=0$，故它是右 Goldie 但非半素的例子。

</div>

## 第二章

[返回本章习题](02_regular_denominators_and_classical_right_quotients.md#习题)

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 对一项取 $w=s_1,u_1=1$。若头 $j$ 项已共用 $w$，用引理 2.1 取 $p,q\in S$ 使 $wp=s_{j+1}q$，将此前的每个 $u_i$ 换成 $u_i p$，并为新项取 $u_{j+1}=q$。新的共同分母为 $wp$。归纳结束后有
$$
q_i w=a_i s_i^{-1}s_i u_i=a_i u_i\in R.
$$
所以 $(q_1+\cdots+q_m)w=\sum_i a_i u_i$。$w$ 在商环中可逆，且 $R$ 嵌入商环，故分式和为零当且仅当这个原环中的分子和为零。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** $b v=2E_{12}$，且 $sE_{12}=2E_{12}$，所以可取 $u=E_{12}$。将 $s^{-1}=1s^{-1}$ 和 $b=b1^{-1}$ 代入 (2.3)，得到
$$
s^{-1}b=E_{12}(2I_2)^{-1}=\tfrac12 E_{12}.
$$
而 $s^{-1}=\operatorname{diag}(1/2,1)$，在 $E_{12}$ 的右侧乘它只留下第 $2$ 列的系数 $1$，所以 $bs^{-1}=E_{12}$。两种乘法次序给出不同的矩阵。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** $s,t$ 交换，所以可取共同分母 $st=\operatorname{diag}(2,3)$。从右侧细化两个分子，得到 $E_{21}t=E_{21}$、$E_{12}s=E_{12}$。因此
$$
E_{21}s^{-1}+E_{12}t^{-1}
 =(E_{21}+E_{12})(st)^{-1}
 =\begin{pmatrix}0&1/3\\1/2&0\end{pmatrix}.
$$
直接计算时，$E_{21}s^{-1}$ 只在 $(2,1)$ 位置得到 $1/2$，$E_{12}t^{-1}$ 只在 $(1,2)$ 位置得到 $1/3$，故与共同分母的计算一致。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 若 (2.1) 成立，则 $su=tv$ 与 $au=bv$ 给
$$
at u=t(au)=b t v=b s u .
$$
因为 $u$ 是正则分母，可以从右消去得 $at=bs$。反过来取 $u=t,v=s$，交换性给 $su=tv$，而 $au=bv$ 正是 $at=bs$。例如在 $R=\mathbb Z\times\mathbb Z$ 中，$(1,0)$ 与 $(0,1)$ 相乘为零，但可以从等式两侧消去分母 $u=(2,3)$，因为它乘在每个坐标上都给单射。取 $a=(1,0)$、$s=(1,2)$、$b=(2,0)$、$t=(2,3)$，交叉相乘都给 $(2,0)$，两份分式相等。这个检验并未消去零因子分子。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** $R$ 的正则元 $s=(s_1,s_2)$ 两个坐标都非零。故其第一坐标 $s_1$ 在 $\mathbb Q$ 中可逆。唯一的延拓取
$$
(a_1,a_2)(s_1,s_2)^{-1}\longmapsto a_1/s_1 .
$$
嵌入商环的 $(0,1)$ 非零，其像为零，所以此延拓有非平凡核。

</div>

## 第三章

[返回本章习题](03_goldie_theorem_and_matrix_quotients.md#习题)

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 向量 $(-t,1)^{\mathsf T}$ 被 $s$ 杀掉，所以以它为第一列、第二列为零的矩阵
$$
v=\begin{pmatrix}-t&0\\1&0\end{pmatrix}
$$
非零且满足 $sv=0$。对给定有理矩阵，取 $d=t(t+1)$，该多项式非零。清分母得到
$$
\begin{pmatrix}1/t&0\\1/(t+1)&1\end{pmatrix}
 =
\begin{pmatrix}t+1&0\\t&t(t+1)\end{pmatrix}
\bigl(t(t+1)I_2\bigr)^{-1}.
$$
标量矩阵 $d I_2$ 可在 $M_2(k(t))$ 中求逆，故在原环中正则，确为经典右分式的一个分母。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 该环作为 $k$-向量空间为二维，因而右 Noether 且右 Goldie。对 $x=a+b\epsilon$，若 $a\ne0$，就有逆元 $a^{-1}-a^{-2}b\epsilon$。若 $a=0$，则 $x\epsilon=0$ 且 $\epsilon\ne0$，所以 $x$ 不正则。于是 $S=R^\times$，而 $(\epsilon)$ 中没有正则元。

若一个非零理想含有 $a\ne0$ 的元素，就含有单位，因而与 $(\epsilon)$ 的交非零。若它所有元素的常数项都为零，它就是 $(\epsilon)$ 的非零子理想。因此 $(\epsilon)$ 本质。它又是一个非零平方零双边理想，所以 $R$ 缺少定理 3.1 的半素条件。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 对 $w\in J$ 写 $w=a s^{-1}$。因为 $J$ 是 $Q$ 的右理想，$a=ws\in J\cap R$，所以 $w\in(J\cap R)Q$。反向包含也由右理想性质给出。对反过来的收缩，取 $R=\mathbb Z$、$Q=\mathbb Q$、$I=2\mathbb Z$。在 $IQ$ 中可以把 $2\in I$ 右乘 $2^{-1}$ 得 $1$，所以 $IQ=\mathbb Q$，而 $(IQ)\cap R=\mathbb Z$ 严格大于 $I$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 左乘 $E_{11}$ 保留被乘矩阵的第一行并把第二行置零。于是 $r_R(\{E_{11}\})$ 是第一行全零的整数矩阵，$r_Q(\{E_{11}\})$ 是第一行全零的有理矩阵。对任一后一种矩阵，可用整数标量矩阵作右分母，把它写成分子第一行仍为零的整数分式。所以后一湮灭子恰为前一湮灭子的延拓。和整数矩阵环取交则还原前者。

同时要求被 $E_{22}$ 左乘为零会迫使第二行也全零，因此两个环中的 $r(\{E_{11},E_{22}\})$ 均为零。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** $R$ 的正则元是两个坐标都非零的整数对。它们在 $\mathbb Q\times\mathbb Q$ 中是单位。任意有理数对 $(p/q,r/s)$ 都可写成 $(p,r)(q,s)^{-1}$，所以这是经典商环。

$\mathbb Q\times\mathbb Q$ 的右理想沿两个坐标分解，每个坐标的右理想只有零与全体。任意内部直和中的非零项都必须占用某个非零坐标，两项不能共用同一个非零坐标。故最多有两个非零项。把 $R$ 的非零右理想的内部直和延拓到商环仍是内部直和，由此在 $R_R$ 中也至多两个。$2\mathbb Z\times0$ 与 $0\times3\mathbb Z$ 都非零且相交为零，给出达到上界的例子。

</div>
