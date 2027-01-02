# 第三十章　怎样把子群上的表示延伸到整个群

诱导表示是从子群表示构造全群表示的基本方法。群代数上的张量积给出诱导表示的内在定义，而陪集代表元给出具体坐标与作用公式。本章证明 Frobenius 互反定理，建立诱导与限制的 Hom 空间对应，并推导诱导特征标的计算公式。

## 30.1　张量积里的陪集坐标

设 $G$ 是有限群，$H\le G$ 是子群；除最后讨论复特征标时另有规定外，标量域 $k$ 任意。$H$ 的有限维左表示 $U$ 可视为左 $k[H]$-模。诱导至 $G$，定义
$$
\operatorname{Ind}_H^G U=k[G]\otimes_{k[H]}U.
$$
其中 $k[G]$ 通过右乘成为 $k[H]$ 上的右模，通过左乘成为 $k[G]$ 上的左模；由乘法结合律知两种作用相容。群的左作用定义为
$$
g(a\otimes u)=ga\otimes u.
$$
张量积的平衡关系 $ah\otimes u=a\otimes hu$（$h\in H$）在这个左作用下保持成立。另一方面，将 $G$ 的表示 $V$ 的作用限制至 $H$，就记为 $\operatorname{Res}_H^G V$。

选取左陪集 $G/H$ 的一组代表元 $T$，于是每个 $g\in G$ 都唯一写成 $th$，其中 $t\in T,h\in H$。将此唯一分解线性延拓到群代数，得到右模直和
$$
k[G]=\bigoplus_{t\in T} t\,k[H].
$$
作张量积得向量空间分解
$$
\operatorname{Ind}_H^G U=\bigoplus_{t\in T}t\otimes U,\qquad
\dim_k\operatorname{Ind}_H^G U=[G:H]\dim_k U.
\tag{30.1}
$$
每个直和分量均与 $U$ 同构，因为每个右模 $t\,k[H]$ 都是自由秩一的，且张量积保持有限直和。若 $gt=t'h$，则
$$
g(t\otimes u)=t'\otimes hu.
\tag{30.2}
$$
因而整个作用由两类数据确定：陪集上的置换与变换陪集代表元时的 $H$ 元素。这里不要求 $H$ 正规，也不要求各直和分量为 $G$ 的子模。

**例 30.1（三角形的旋转和反射）。** 取 $G=S_3$，$c=(123)$，$s=(12)$，$H=\langle c\rangle$。令 $U=\mathbb C u$，使 $cu=\omega u$，其中 $\omega$ 是原始三次单位根。以 $1,s$ 为左陪集代表元，在诱导空间中以 $1\otimes u,s\otimes u$ 为基。因为 $cs=sc^{-1}$，
$$
\rho(c)=\begin{pmatrix}\omega&0\\0&\omega^{-1}\end{pmatrix},
\qquad
\rho(s)=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
这两个矩阵满足 $c^3=s^2=1$、$scs=c^{-1}$。由于 $c$ 有两条不同的特征子空间，若有非零真不变子空间，则必为其中之一；但 $s$ 交换这两条线。故诱导表示为二维不可约表示。这给出了第十五章标准平面表示的一种等价实现。

## 30.2　Frobenius 互反：延伸同态不需要猜

**定理 30.2。** 对任意上述 $H$-表示 $U$ 与 $G$-表示 $V$，存在自然线性同构
$$
\operatorname{Hom}_G(\operatorname{Ind}_H^G U,V)
\ \cong\
\operatorname{Hom}_H(U,\operatorname{Res}_H^G V).
\tag{30.3}
$$

**证明。** 给定左端 Hom 空间中的同态 $F$，令 $\varphi(u)=F(1\otimes u)$。因为
$$
\varphi(hu)=F(1\otimes hu)=F(h\otimes u)
=hF(1\otimes u)=h\varphi(u),
$$
所以 $\varphi$ 属于右端 Hom 空间。反之，给定 $H$-同态 $\varphi$，先定义
$$
F(g\otimes u)=g\varphi(u).
$$
在群代数第一变量中线性延拓。这一双线性映射满足平衡关系，因为 $(gh)\varphi(u)=g\varphi(hu)$，故诱导出张量积上的线性映射。直接验证该映射为 $G$-等变映射。两种构造互逆：在 $1\otimes U$ 上得到 $\varphi$，而 $G$-同态在所有 $g\otimes U$ 上均由该限制确定。与两边任一表示同态作复合，构造的公式与复合相容，因此同构是自然的。$\square$

定理 30.2 不要求 Maschke 定理的域特征条件。不过，为利用 Hom 空间的维数计算不可约重数，现特别取 $k=\mathbb C$。由第十五章的完全可约性与 Schur 引理，若 $V$ 不可约，则 $\operatorname{Hom}_G(\operatorname{Ind}_H^G U,V)$ 的维数正是 $V$ 在诱导表示中的重数；若 $U$ 也不可约，右端的维数正是 $U$ 在限制表示中的重数。因而可通过已知全群不可约表示的限制分解，确定诱导表示的分解。注意限制可能仍然可约；互反定理在此给出重数相等，而非两个表示的同构。

## 30.3　诱导特征标与固定陪集

设 $k=\mathbb C$，$H$-表示 $U$ 的特征标为 $\chi_U$。由式 (30.2)，若某个陪集 $tH$ 未被左乘 $g$ 固定，则对应直和分量映至另一分量，其对角块为零，故不贡献迹；若它被固定，则对应分量中的作用为 $t^{-1}gt$。因此
$$
\chi_{\operatorname{Ind}_H^G U}(g)
=\sum_{\substack{t\in T\\t^{-1}gt\in H}}
\chi_U(t^{-1}gt)
=\frac1{|H|}\sum_{\substack{x\in G\\x^{-1}gx\in H}}
\chi_U(x^{-1}gx).
\tag{30.4}
$$
第二个等号成立，因为将 $t$ 替换为同一陪集中的 $th$，条件不变，且 $h^{-1}t^{-1}gth$ 与原元素在 $H$ 内共轭，迹相同。特别地，$U$ 是平凡表示时，诱导可识别为以陪集为基的置换模 $\mathbb C[G/H]$，其特征标等于 $g$ 所固定的陪集数。

将第二个和式代入第二十六章的特征标内积，使用内积关于第一变量线性的约定，
$$
\begin{aligned}
\langle\chi_{\operatorname{Ind}_H^G U},\chi_V\rangle_G
&=\frac1{|G||H|}\sum_{x\in G}\sum_{h\in H}
\chi_U(h)\overline{\chi_V(xhx^{-1})}\\
&=\frac1{|H|}\sum_{h\in H}\chi_U(h)\overline{\chi_V(h)}\\
&=\langle\chi_U,\chi_{\operatorname{Res}_H^G V}\rangle_H .
\end{aligned}
\tag{30.5}
$$
换元 $g=xhx^{-1}$ 是每个固定 $x$ 上的双射，因而求和项一一对应。这是 Frobenius 互反的特征标形式，对任意两个复表示成立。它也可以直接从式 (30.3) 与特征标正交性得到。

在例 30.1 中，按 $S_3$ 的单位元、对换、三循环三个共轭类取值，特征标为 $(2,0,-1)$。对换与 $H$ 内没有任何共轭的元素，故特征标为零；$c$ 对两个直和分量的迹之和为 $\omega+\omega^{-1}=-1$。按类大小 $1,3,2$ 计算平方范数，得到 $(4+0+2)/6=1$，这再次证明不可约性。关于诱导矩阵和特征标互反，还可对照 [Sharifi 的抽象代数表示论讲义](https://math.ucla.edu/~sharifi/notes/algebra-ch13.html)。下一章继续计算诱导后再限制到另一个子群的结果。

## 习题

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 将单位子群的一维平凡表示诱导到任意有限群 $G$，用张量积识别所得表示，求它在每一个元素上的特征标。当 $V$ 是复不可约表示时，求其在所得表示中的重数。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 取 $G=S_3$，$H=\langle(12)\rangle$。分别诱导 $H$ 上的平凡特征标与非平凡符号特征标，利用全群的三个不可约表示及互反求分解，并核对维数。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 令 $H=A_3$。诱导它的平凡表示以及两种非平凡一维表示，求每种诱导在 $S_3$ 上的不可约分解。说明两个不同非平凡表示的诱导为何给出同构的诱导表示。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 在 $S_4$ 中取固定第四个字母的子群 $H=S_3$，令 $U$ 是其二维标准表示。用陪集的固定点公式计算诱导特征标在五种循环类型上的取值，随后用平方范数确定不可约分量数及其重数。无需先列出 $S_4$ 的特征标表。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 若 $K\le H\le G$，对 $K$-表示 $W$ 证明逐次诱导与直接诱导同构，写出显式互逆映射。用 $K=\{1\}$、$H=C_2\le S_3$ 检查所得表示的维数和迹在两条路径下的结果。

</div>

[本章习题解答](SOLUTIONS.md#第三十章)
