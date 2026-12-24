# 第三十章　怎样把子群上的表示延伸到整个群

在一个三角形上只观察绕中心的旋转，一个复向量可以沿旋转获得固定的相位；可是如果允许反射，相位方向可能反过来，原来的一维空间便不够容纳所有变化。与其猜一个更大的矩阵表示，不如先为每个子群陪集准备一份原空间，再规定整个群怎样交换这些空间。本章将这项构造写成群代数上的张量积，证明它满足准确的 Hom 对应，并从每个陪集是否被固定计算迹。这也让第二十六章的特征标内积不必只用于已知的整群表示。

## 30.1　张量积里的陪集坐标

设 $G$ 是有限群，$H\le G$ 是子群；除最后使用复特征标的部分外，标量域 $k$ 任意。$H$ 的有限维左表示 $U$ 可以当作左 $k[H]$-模。把它诱导到 $G$，定义
$$
\operatorname{Ind}_H^G U=k[G]\otimes_{k[H]}U.
$$
这里 $k[G]$ 右乘 $k[H]$，左乘 $k[G]$；两个方向靠乘法结合律相容。整群的作用定义为
$$
g(a\otimes u)=ga\otimes u.
$$
张量积的平衡关系 $ah\otimes u=a\otimes hu$（$h\in H$）在这个左作用下仍成立。反方向，把 $G$ 的表示 $V$ 仅仅限制到 $H$ 的作用，就记为 $\operatorname{Res}_H^G V$。

选出左陪集 $G/H$ 的一组代表元 $T$，于是每个 $g\in G$ 都唯一写成 $th$，其中 $t\in T,h\in H$。将这些拆分按群代数的基延拓，得到右模直和
$$
k[G]=\bigoplus_{t\in T} t\,k[H].
$$
取张量后便得到向量空间分解
$$
\operatorname{Ind}_H^G U=\bigoplus_{t\in T}t\otimes U,\qquad
\dim_k\operatorname{Ind}_H^G U=[G:H]\dim_k U.
\tag{30.1}
$$
每一块都与 $U$ 同构，理由是每个右模 $t\,k[H]$ 都是自由秩一的，且张量积保持有限直和。若 $gt=t'h$，则
$$
g(t\otimes u)=t'\otimes hu.
\tag{30.2}
$$
因而整个作用由两个数据确定：陪集代表怎样被置换，进入新的代表坐标时遇到了哪个 $H$ 元素。不需要 $H$ 正规，也不要求这个直和的各块分别是 $G$ 的子模。

**例 30.1（三角形的旋转和反射）。** 取 $G=S_3$，$c=(123)$，$s=(12)$，$H=\langle c\rangle$。令 $U=\mathbb C u$，使 $cu=\omega u$，其中 $\omega$ 是原始三次单位根。以 $1,s$ 为陪集代表，在诱导空间中以 $1\otimes u,s\otimes u$ 作基。因为 $cs=sc^{-1}$，
$$
\rho(c)=\begin{pmatrix}\omega&0\\0&\omega^{-1}\end{pmatrix},
\qquad
\rho(s)=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
这两个矩阵确实满足 $c^3=s^2=1$、$scs=c^{-1}$。由于 $c$ 有两条不同的特征线，若有真非零不变子空间，它只能为其中一条；但 $s$ 交换这两条线。于是诱导空间是二维不可约表示。这正是第十五章中坐标和为零的标准平面的一种新坐标。

## 30.2　Frobenius 互反：延伸同态不需要猜

**定理 30.2。** 对任意上述 $H$-表示 $U$ 与 $G$-表示 $V$，存在自然线性同构
$$
\operatorname{Hom}_G(\operatorname{Ind}_H^G U,V)
\ \cong\
\operatorname{Hom}_H(U,\operatorname{Res}_H^G V).
\tag{30.3}
$$

**证明。** 给定左边的同态 $F$，令 $\varphi(u)=F(1\otimes u)$。因为
$$
\varphi(hu)=F(1\otimes hu)=F(h\otimes u)
=hF(1\otimes u)=h\varphi(u),
$$
所以 $\varphi$ 属于右边。反之，给定 $H$-同态 $\varphi$，先定义
$$
F(g\otimes u)=g\varphi(u).
$$
在群代数第一变量上线性延拓。这一双线性映射满足平衡关系，因为 $(gh)\varphi(u)=g\varphi(hu)$，故诱导出张量积上的线性映射。直接验证它与每个 $G$ 元交换。两种构造互逆：在 $1\otimes U$ 上恢复 $\varphi$，而 $G$-同态在全部 $g\otimes U$ 上又由该限制决定。与两边任一表示同态作复合，公式不变；这就是这里所谓自然。$\square$

定理 30.2 不需要 Maschke 的域特征假设。不过，若想把 Hom 的维数读成不可约重数，则现在特别取 $k=\mathbb C$。由第十五章的完全可约性与 Schur 引理，若 $V$ 不可约，则 $\operatorname{Hom}_G(\operatorname{Ind}_H^G U,V)$ 的维数正是 $V$ 在诱导表示中的重数；若 $U$ 也不可约，右边维数正是 $U$ 在限制表示中的重数。因而只须限制已知的整群不可约表示，就能反向算出诱导的分解。注意限制可能仍然可约；互反比较的是重数，不是断言两个表示彼此相同。

## 30.3　诱导特征标与固定陪集

设 $k=\mathbb C$，$H$-表示 $U$ 的特征标为 $\chi_U$。由式 (30.2)，若某个陪集 $tH$ 未被左乘 $g$ 固定，则对应块的所有像都进入另一个块，不给矩阵的迹作贡献；若它被固定，则块内作用为 $t^{-1}gt$。因此
$$
\chi_{\operatorname{Ind}_H^G U}(g)
=\sum_{\substack{t\in T\\t^{-1}gt\in H}}
\chi_U(t^{-1}gt)
=\frac1{|H|}\sum_{\substack{x\in G\\x^{-1}gx\in H}}
\chi_U(x^{-1}gx).
\tag{30.4}
$$
第二个等号成立，因为把 $t$ 换成同一陪集里的 $th$，条件不变，且 $h^{-1}t^{-1}gth$ 与原元素在 $H$ 内共轭，迹相同。特别地，$U$ 是平凡表示时，诱导可识别为拥有陪集基向量的置换模 $\mathbb C[G/H]$，其特征标就是 $g$ 所固定的陪集数。

把第二个和式代进第二十六章的特征标内积，使用内积关于第一变量线性的约定，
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
换元 $g=xhx^{-1}$ 是每个固定 $x$ 上的双射，因而这里的和式不漏项也不重计。这是互反的特征标形式，对任意两个复表示成立。它也可以直接从式 (30.3) 与特征标正交性得到。

在例 30.1 中，按 $S_3$ 的单位元、对换、三循环这三个共轭类依次记录值，特征标为 $(2,0,-1)$。对换与 $H$ 内没有任何共轭的元素，故零；$c$ 对两块的迹和为 $\omega+\omega^{-1}=-1$。按类大小 $1,3,2$ 计算平方范数，得到 $(4+0+2)/6=1$，这独立确认不可约性。关于诱导矩阵和特征标互反，还可对照 [Sharifi 的抽象代数表示论讲义](https://math.ucla.edu/~sharifi/notes/algebra-ch13.html)。下一章继续计算诱导后再限制到另一个子群的结果。

## 习题

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 将单位子群的一维平凡表示诱导到任意有限群 $G$，用张量积识别所得表示，求它在每一个元素上的特征标。当 $V$ 是复不可约表示时，求其在所得表示中的重数。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 取 $G=S_3$，$H=\langle(12)\rangle$。分别诱导 $H$ 上的平凡字符与非平凡符号字符，利用整群的三个不可约表示及互反求分解。用维数检查结果。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 令 $H=A_3$。诱导它的平凡表示以及两种非平凡一维表示，求每种诱导在 $S_3$ 上的不可约分解。解释两种不同的非平凡表示为什么可以得到同构的诱导。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 在 $S_4$ 中取固定第四个字母的子群 $H=S_3$，令 $U$ 是其二维标准表示。用陪集的固定点计算诱导特征标在五种循环类型上的取值，随后用平方范数确定其不可约成分数和重数。无需先列出 $S_4$ 的特征标表。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 若 $K\le H\le G$，对 $K$-表示 $W$ 证明逐次诱导与直接诱导同构，写出显式互逆映射。用 $K=\{1\}$、$H=C_2\le S_3$ 检查所得表示的维数和迹在两条路径下的结果。

</div>

[本章习题解答](SOLUTIONS.md#第三十章)
