# 第六十二章　约化范数的乘法像与四元数的范数一交换子

如果用乘法而不是加法考察交换子，约化迹的角色就换成了约化范数：任意可逆元的乘法交换子的约化范数均为一。但是范数一元素是否一定由交换子生成，并非在所有中心单代数中自动成立。本章先证明矩阵放大不会改变约化范数的像，再在特征不为二的次数二中心除代数上，利用二次子域的共轭和乘法 Hilbert 90 的显式形式，证明每个范数一元素事实上就是一个乘法交换子。

## 62.1 约化范数的像和乘法交换子商

设 $F$ 为域，$A$ 为有限维中心单 $F$ 代数，继续采用第五十九章的有限 Galois 分裂域假设。令
$$
 \operatorname{SL}_1(A)=\{a\in A^\times:\operatorname{Nrd}_A(a)=1\}.
$$
由约化范数乘法性，这是群同态 $\operatorname{Nrd}_A:A^\times\to F^\times$ 的核，因此为正规子群。记约化范数像为 $\operatorname{Nrd}_A(A^\times)\subseteq F^\times$。本章的乘法交换子另记作
$$
 [a,b]_{\mathrm{mult}}=aba^{-1}b^{-1}\quad(a,b\in A^\times),
$$
以区别于上一章的加法交换子。由范数乘法性及目标群交换性，有
$$
 \operatorname{Nrd}([a,b]_{\mathrm{mult}})=1.
$$
所以乘法交换子生成的子群 $[A^\times,A^\times]$ 包含于 $\operatorname{SL}_1(A)$。当 $A$ 是中心除代数 $D$ 时，定义
$$
 \operatorname{SK}_1(D)=
 \operatorname{SL}_1(D)/[D^\times,D^\times].
 \tag{62.1}
$$
这个商群良定义，因群的换位子群总正规；它是阿贝尔群，且刻画范数一的元素相对乘法交换子所剩的障碍。本章不声称任意中心除代数的此商群都平凡，之后仅证明次数二且特征不为二这一具体情形。

## 62.2 矩阵放大并不改变范数像

设 $A=M_m(D)$，$D$ 为中心除 $F$ 代数，次数 $d$。先对非零除元 $a\in D^\times$，考察块对角矩阵 $\operatorname{diag}(a,1,\ldots,1)\in A$。在一个分裂 $D$ 的域上，它成为以对应 $d$ 阶块及若干单位矩阵为对角块的矩阵，所以
$$
 \operatorname{Nrd}_{M_m(D)}(\operatorname{diag}(a,1,\ldots,1))
 =\operatorname{Nrd}_D(a).
$$
由此一侧包含关系
$$
 \operatorname{Nrd}_D(D^\times)\subseteq\operatorname{Nrd}_{M_m(D)}(M_m(D)^\times)
$$
成立。反向包含用除环上的 Gauss 消元。

任意可逆矩阵 $T\in M_m(D)^\times$ 都可通过有限次基本行操作化为单位矩阵。具体地，第一列必非零，交换行得到非零主元，再左乘其逆把主元变为一；对其他行通过加上第一行的适当左倍数将该列其余项消为零。所得矩阵的右下 $(m-1)$ 阶块必可逆：若它有非零核向量，则可补齐第一坐标产生整个矩阵的非零核向量，与可逆矛盾。对右下块作同样消元，最后从底部向上消去第一行及其他上部的非对角元。这里仅使用除环元素非零必可逆和右 $D$ 线性空间上的有限维核判据，因此乘法顺序始终是合法的左行操作。

三种基本行操作对应的左乘矩阵的约化范数分别落在 $\operatorname{Nrd}_D(D^\times)$ 中：

1. 将一行加到另一行的左倍数，对应 $I_m+aE_{ij}$（$i\ne j$）。分裂成 $d$ 阶矩阵块后，这是块上三角或块下三角且对角块为单位阵，行列式为一。
2. 交换两行，对应一个块交换置换矩阵，在分裂后的 $md$ 维列空间中正好交换 $d$ 对坐标，因此范数为 $(-1)^d=\operatorname{Nrd}_D(-1)$。
3. 以 $a\in D^\times$ 左乘某一行，对应一个对角矩阵，其只有一个非单位对角块，范数即 $\operatorname{Nrd}_D(a)$。

由于目标像是 $F^\times$ 的子群，乘积与逆仍落在其中，而任意 $T$ 经这些操作化为单位矩阵，所以 $\operatorname{Nrd}_A(T)$ 也属于 $\operatorname{Nrd}_D(D^\times)$。因此得到
$$
 \boxed{\operatorname{Nrd}_{M_m(D)}(M_m(D)^\times)
        =\operatorname{Nrd}_D(D^\times).}
 \tag{62.2}
$$
也就是说，约化范数像是去掉全矩阵外壳之后仍保持的 Brauer 类不变量。它的定义基于约化行列式，不应与任意试图在非交换除环中直接展开行列式而不规定顺序的公式混同。

## 62.3 实数上的约化范数像

对 $F=\mathbb R$，第五十章证明中心除代数只有 $\mathbb R$ 与 $\mathbb H$。$\mathbb R$ 本身次数一，约化范数为恒等，因此矩阵代数 $M_m(\mathbb R)$ 的范数像为 $\mathbb R^\times$。而实四元数的约化范数
$$
 \operatorname{Nrd}_{\mathbb H}(t+xi+yj+zk)=t^2+x^2+y^2+z^2
$$
在非零元素上严格为正。反过来任意 $r>0$ 都可表示为标量四元数 $\sqrt r$ 的范数，所以
$$
 \operatorname{Nrd}_{M_m(\mathbb H)}(M_m(\mathbb H)^\times)
 =\mathbb R_{>0}
$$
由 (62.2) 立即得到。

这给出区分两种实中心单代数的一个群论层面的不变量：尽管在复数扩张后两者都成为全矩阵代数，原底域上的约化范数像仍然不同。尤其四元数矩阵代数中任意可逆矩阵经复分裂表示计算的行列式原本就在实数中，而且一定为正，不只是非零实数。

## 62.4 二次扩张的范数一元素可写成共轭比

设 $E/F$ 为二次分离扩张，特征不为二，非平凡自同构记为 $\sigma$。其域范数为 $N_{E/F}(x)=x\sigma(x)$。若 $x\in E^\times$ 满足 $N_{E/F}(x)=1$，则 $\sigma(x)=x^{-1}$。

**引理。** 对每个这样的 $x$，都存在 $y\in E^\times$ 使
$$
 x=\frac{y}{\sigma(y)}.
 \tag{62.3}
$$

**证明。** 若 $x\ne-1$，取 $y=1+x\ne0$，则 $\sigma(y)=1+x^{-1}=x^{-1}(1+x)$，故 $y/\sigma(y)=x$。若 $x=-1$，选择 $z\in E\setminus F$，有 $\sigma(z)\ne z$，取 $y=z-\sigma(z)\ne0$。由 $\sigma^2=1$ 得 $\sigma(y)=-y$，所以 $y/\sigma(y)=-1=x$。证毕。

反之对任意 $y\in E^\times$，由于 $\sigma^2=1$，$N(y/\sigma(y))=1$。因此二次扩张中的范数一元素恰是共轭比。这个公式是二次情形的乘法 Hilbert 90，并且给出了从元素到见证 $y$ 的显式构造。

如果 $E$ 嵌入中心单代数 $A$，由 Skolem–Noether 定理（第四十八章）可选择 $u\in A^\times$ 使
$$
 uxu^{-1}=\sigma(x)\qquad(x\in E).
$$
确实包含映射 $E\hookrightarrow A$ 与其复合 $\sigma$ 的映射均是 $F$ 代数嵌入，故由共轭连接。对 $y\in E^\times$，于是
$$
 [y,u]_{\mathrm{mult}}=yu y^{-1}u^{-1}
 =y\sigma(y^{-1})=\frac{y}{\sigma(y)}.
 \tag{62.4}
$$
所以二次子域的范数一元素，一旦约化范数与域范数相同，就立即得到乘法交换子表示。

## 62.5 次数二中心除代数的 SK1 平凡性

**定理。** 设 $F$ 的特征不为二，$D$ 为次数二的中心除 $F$ 代数（因而 $\dim_F D=4$），且存在有限 Galois 分裂域。则每个约化范数一元素 $x\in D^\times$ 是一个乘法交换子。特别地
$$
 \boxed{\operatorname{SL}_1(D)=[D^\times,D^\times],
 \qquad\operatorname{SK}_1(D)=1.}
 \tag{62.5}
$$

**证明。** 若 $x\notin F$，由约化 Cayley–Hamilton，$x$ 满足一个首一二次多项式。而 $F[x]$ 是除代数中的有限维交换整域，故是域；由于 $x$ 不在 $F$，其最小多项式不可能一次，因此为二次不可约多项式。特征不为二保证这个二次扩张分离。所以 $E=F[x]$ 是满次数的二次分离子域，约化范数在 $E$ 上等于域范数（60.4）。由 $\operatorname{Nrd}(x)=1$ 与 (62.3)，可取 $y\in E^\times$ 使 $x=y/\sigma(y)$。按 Skolem–Noether 选 $u$ 实现 $\sigma$，则由 (62.4) 得到 $x=[y,u]_{\mathrm{mult}}$。

若 $x\in F^\times$，其约化范数为 $x^2$，所以 $x=1$ 或 $x=-1$。前者为平凡交换子。对于 $-1$，由于 $D$ 的维数为四，选一个不属于 $F$ 的元素 $z\in D$，上段论证说明 $E=F[z]$ 是满次数二次分离子域。其域范数 $N_{E/F}(-1)=1$，因此同样利用 (62.3)、(62.4) 把 $-1$ 写成乘法交换子。综上每个范数一元素均为单个交换子，而任意交换子的范数本来就是一，即得群的等式，进而商群平凡。证毕。

特征不为二在这里提供了非中心元素必然生成分离二次子域的保证，并区分 $1$ 与 $-1$；本章没有以这个证明处理特征二的次数二除代数，也没有推断更高次数除代数中的乘法交换子宽度。

例如在实四元数中，一个范数一元素 $x=a+bi$（$a^2+b^2=1$）位于 $E=\mathbb R[i]$。因为 $jij^{-1}=-i$，所以取 $u=j$。若 $x\ne-1$，取 $y=1+x$，便有
$$
 x=(1+x)j(1+x)^{-1}j^{-1}.
$$
特别地 $i$ 可取 $y=1+i$，得到 $[1+i,j]_{\mathrm{mult}}=i$；而 $-1$ 取 $y=i$ 即得 $[i,j]_{\mathrm{mult}}=-1$。对一般非标量范数一四元数，生成的二次子域可以沿它的纯虚方向选择，定理保证存在相应的共轭实现元。这个表示与上章用两个加法交换子表示纯虚四元数的结论属于完全不同的乘法结构。

## 习题

<div data-mb-exercise="ch62-ex01">

在 $M_2(\mathbb H)$ 中分别计算基本行加法矩阵 $I_2+iE_{12}$、两行交换矩阵和 $\operatorname{diag}(2,j)$ 的约化范数。由此检查这些操作的范数是否均为正。

</div>

<div data-mb-exercise="ch62-ex02">

设 $A=M_m(D)$。证明对任意 $z\in F^\times$，若 $\operatorname{Nrd}_D$ 的像不包含 $z$，则不存在 $T\in A^\times$ 使 $\operatorname{Nrd}_A(T)=z$。给出实四元数矩阵中的具体例子。

</div>

<div data-mb-exercise="ch62-ex03">

设 $E/F$ 为特征不二的二次扩张，$\sigma$ 为非平凡自同构。证明对 $x\in E^\times$ 且域范数为一，若两个非零元素 $y,y'$ 均满足 $y/\sigma(y)=y'/\sigma(y')=x$，则 $y'/y\in F^\times$。

</div>

<div data-mb-exercise="ch62-ex04">

在实四元数中直接计算乘法交换子 $[1+i,j]_{\mathrm{mult}}$ 与 $[i,j]_{\mathrm{mult}}$，并求其范数。

</div>

<div data-mb-exercise="ch62-ex05">

在实四元数中令 $x=\tfrac35+\tfrac45k$。求一个非零 $y$ 及一个可逆四元数 $u$，使 $x=[y,u]_{\mathrm{mult}}$，并直接核对所选 $u$ 的共轭作用。

</div>
