# 第三十章　诱导表示与 Frobenius 互反定理

诱导表示是从子群表示构造全群表示的基本方法。群代数上的张量积给出诱导表示的内在定义，而陪集代表元给出具体坐标与作用公式。本章证明 Frobenius 互反定理，建立诱导与限制的 Hom 空间对应，并推导诱导特征标的计算公式。

## 30.1　诱导表示的张量积构造与陪集分解

设 $G$ 是有限群，$H\le G$ 是子群；除最后讨论复特征标时另有规定外，标量域 $k$ 任意。$H$ 的有限维左表示 $U$ 可视为左 $k[H]$-模。诱导至 $G$，定义
$$
\operatorname{Ind}_H^G U=k[G]\otimes_{k[H]}U.
$$
其中 $k[G]$ 通过右乘成为右 $k[H]$-模，同时通过左乘成为左 $k[G]$-模，且 $(ba)h=b(ah)$ 对任意 $b,a\in k[G]$、$h\in k[H]$ 成立，故两种作用相容，它是 $(k[G],k[H])$-双模。由张量积的泛性质，$G$ 的左作用定义为
$$
g(a\otimes u)=ga\otimes u.
$$
对任意 $b\in k[H]$，平衡关系 $ab\otimes u=a\otimes bu$ 在左乘 $g$ 下仍成立，因为 $g(ab)=(ga)b$。因此式中定义的作用良定义；由群代数乘法可知 $g_1(g_2(a\otimes u))=(g_1g_2)(a\otimes u)$，单位元作用恒等，且 $g^{-1}$ 给出逆，故确为 $G$ 的表示。反之，对 $G$-表示 $V$ 将原作用限制到子群 $H$，记所得 $H$-表示为 $\operatorname{Res}_H^G V$。这一限制不改变 底层向量空间及维数。

设 $T$ 是左陪集集合 $G/H$（即形如 $tH$ 的陪集集合，不要求它为群）的一组代表元。每个 $g\in G$ 唯一表示为 $th$，其中 $t\in T$、$h\in H$。对于固定 $t$，映射 $k[H]\to t\,k[H]$，$b\mapsto tb$，是右 $k[H]$-模同构（左乘 $t^{-1}$ 给出逆）。由于不同的左陪集在 $k[G]$ 基中互不相交，且覆盖全部基，线性延拓给出右 $k[H]$-模直和
$$
k[G]=\bigoplus_{t\in T} t\,k[H].
$$
作张量积得向量空间分解
$$
\operatorname{Ind}_H^G U=\bigoplus_{t\in T}t\otimes U,\qquad
\dim_k\operatorname{Ind}_H^G U=[G:H]\dim_k U.
\tag{30.1}
$$
上述分解中每个直和分量均与 $U$ 作为 $k$-向量空间同构：张量积保持有限直和，且 $t\,k[H]\otimes_{k[H]}U\to U$ 由 $tb\otimes u\mapsto bu$ 给出同构，逆为 $u\mapsto t\otimes u$。于是直和分量数为 $|T|=[G:H]$，得到维数式。对于 $g\in G$ 与代表元 $t\in T$，唯一写出 $gt=t'h$（$t'\in T,h\in H$），由左作用及平衡关系可得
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
这两个矩阵满足 $c^3=s^2=1$、$scs=c^{-1}$，与 $S_3$ 的生成关系相符。因 $\omega\ne\omega^{-1}$，$c$ 有两个不同特征值及对应的一维特征子空间。任一二维表示空间中的非零真不变子空间须为一条 $c$-不变直线，即其中一条特征线；但 $s$ 交换两条线，所以诱导表示不可约。还可直接构造与第15章标准平面表示的等价：在三维置换表示（$g e_i=e_{g(i)}$）的平面 $x_1+x_2+x_3=0$ 中，取 $v=(1,\omega^{-1},\omega)$，有 $cv=\omega v$。由 $cs=sc^{-1}$ 得 $c(sv)=\omega^{-1}sv$，两个非零向量 $v,sv$ 线性无关且均位于平面中，构成其基。$s$ 在这组基上交换两向量，故两个作用矩阵正为上式。

![S3 诱导表示的两个陪集分量](assets/ch30-induced-coset-blocks.svg)

图30.1　例30.1中的两个陪集坐标。旋转 $c$ 分别以 $\omega$、$\omega^{-1}$ 作用于各分量，反射 $s$ 交换两分量，因此任一单独的分量都不是全群的不变子空间。

## 30.2　Frobenius 互反定理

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
在群代数第一变量上线性延拓 $F(a,u)=\sum_g a_g g\varphi(u)$（$a=\sum_g a_g g$），得双线性映射。对任意 $h\in H$，因 $\varphi$ 是 $H$-同态，有 $F(gh,u)=gh\varphi(u)=g\varphi(hu)=F(g,hu)$；按线性性即得对所有 $b\in k[H]$ 的平衡关系，所以 $F$ 唯一诱导为张量积上的线性映射。由定义在纯张量上有 $F(g_0(g\otimes u))=g_0g\varphi(u)=g_0F(g\otimes u)$，故为 $G$-同态。对于任意给定 $\varphi$，如此构造的 $F$ 在 $1\otimes u$ 上的值为 $\varphi(u)$；反之，如果起始于一个 $G$-同态 $F$，则 $F(g\otimes u)=gF(1\otimes u)$，故两种构造在张量积的生成元素上互逆。两映射关于同态本身均为线性的。若 $\alpha:U'\to U$ 是 $H$-同态、$\beta:V\to V'$ 是 $G$-同态，则 $\operatorname{Ind}\alpha$ 在纯张量上为 $g\otimes u'\mapsto g\otimes\alpha(u')$；而 $\beta\circ F\circ\operatorname{Ind}\alpha$ 限制到 $1\otimes U'$ 的对应恰为 $(\operatorname{Res}\beta)\circ\varphi\circ\alpha$。这说明同构关于两个变量自然。$\square$

定理30.2仅使用张量积的泛性质，标量域 $k$ 任意。为将 Hom 空间维数解释为不可约重数，现取 $k=\mathbb C$。由 Maschke 定理，有限群表示完全可约。对不可约 $G$-表示 $V$，若将 $\operatorname{Ind}_H^G U$ 分解为不可约直和，则由 Schur 引理，从不同构不可约分量到 $V$ 的 Hom 空间为零，而每份同构于 $V$ 的分量给一维 Hom 空间。因此式（30.3）左端维数恰为 $V$ 在诱导表示中的重数。同理，若 $U$ 也是不可约表示，右端维数恰为 $U$ 在 $\operatorname{Res}_H^G V$ 中的重数。这些重数相等，故可由已知全群不可约表示的限制分解确定给定不可约 $H$-表示的诱导分解。当 $U$ 可约时，可逐不可约分量应用该结论，再用张量积保持直和得到对应结果。

## 30.3　诱导特征标与固定陪集

现在取 $k=\mathbb C$，记 $\chi_U$ 为 $H$-表示 $U$ 的特征标。由式（30.2），左乘 $g$ 将与 $tH$ 对应的直和分量映至与 $gtH$ 对应的直和分量。若 $gtH\ne tH$，相应对角块为零，故该分量不贡献迹；若 $gtH=tH$，则 $t^{-1}gt\in H$，式（30.2）表明其在该分量中的作用对应于 $\rho_U(t^{-1}gt)$。矩阵迹为所有对角块的迹之和，所以
$$
\chi_{\operatorname{Ind}_H^G U}(g)
=\sum_{\substack{t\in T\\t^{-1}gt\in H}}
\chi_U(t^{-1}gt)
=\frac1{|H|}\sum_{\substack{x\in G\\x^{-1}gx\in H}}
\chi_U(x^{-1}gx).
\tag{30.4}
$$
为证第二个等号，将 $G$ 写成 $x=th$（$t\in T,h\in H$）。有 $x^{-1}gx=h^{-1}(t^{-1}gt)h$，故 $x^{-1}gx\in H$ 当且仅当 $t^{-1}gt\in H$；在该情形二者在 $H$ 中共轭，特征标相同。因此每个满足条件的代表元恰对应 $|H|$ 个相同求和项，除以 $|H|$ 得式（30.4）的第二式，也说明取值与代表元的选择无关。若 $U$ 为一维平凡表示，则在各分量基 $t\otimes1$ 下作用为左陪集置换，因为 $H$ 作用平凡。此表示自然同构于置换表示 $\mathbb C[G/H]$（基向量 $t\otimes1\mapsto tH$），其特征标恰为 $g$ 所固定的左陪集数。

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
对固定 $x\in G$，换元 $h=x^{-1}gx$ 在满足 $x^{-1}gx\in H$ 的全部 $g$ 与 $H$ 的元素之间为双射，逆为 $g=xhx^{-1}$。而 $\chi_V$ 为类函数，故 $\chi_V(xhx^{-1})=\chi_V(h)$，对 $x$ 求和产生 $|G|$ 因子，得到式（30.5）。这证明任意两个有限维复表示的特征标互反。亦可由式（30.3）结合第26章的等变 Hom 维数与特征标内积之等式直接得到。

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
