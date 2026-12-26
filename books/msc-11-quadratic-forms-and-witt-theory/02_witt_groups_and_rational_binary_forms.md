# 第二章　签名什么时候决定一个 Witt 类

实二次型 $\langle 1,-2\rangle$ 有正、有负，两项缩放后正好组成一个双曲平面。在有理数上，要完成同样的分裂，需要先解 $x^2=2y^2$，这个方程没有非零有理解。本章把添加双曲平面作为一种等价操作，再用具体的有理二元型检验签名和判别式各能给出什么结论。

## 2.1 双曲平面的增减给出 Witt 群

仍设 $\operatorname{char}F\ne2$。对有限维非退化二次空间 $V,W$，若存在非负整数 $a,b$ 使
$$
V\perp H^a\cong W\perp H^b,
$$
称 $V,W$ **Witt 等价**，记为 $V\sim_W W$。取 $a=b=0$ 得自反性，反转等距得对称性。若还有 $W\perp H^c\cong X\perp H^d$，则在第一个等距两边加 $H^c$，在第二个等距两边加 $H^b$，得到
$$
V\perp H^{a+c}\cong W\perp H^{b+c}\cong X\perp H^{b+d},
$$
所以关系传递。对两组 Witt 等价同时取正交直和，再合并各自的双曲平面，得到直和仍 Witt 等价。

**命题 2.1（Witt 群与代表）。** Witt 等价类以正交直和为加法构成交换群 $W(F)$。每个类恰有一个各向异性等距类作为代表。对任一非退化空间 $V$，$[V]=0$ 当且仅当 $V$ 是双曲空间。

**证明。** 交换律与结合律来自正交直和的重排，零维空间的类是零元。若 $q$ 表示 $V$ 的型，则 $-q$ 表示把值逐一取反所得的型，仍非退化。将 $q$ 对角化为 $\langle a_1,\ldots,a_n\rangle$，则 $q\perp(-q)$ 可重排为各个二元块 $\langle a_i,-a_i\rangle$ 的正交直和。每块中 $(1,1)$ 是迷向向量，命题 1.2 说明该二维块就是双曲平面。这个直和等距于 $H^n$，包括 $n=0$ 的情形。故 $[q]+[-q]=0$。

由定理 1.5，每个空间 $V$ 可写作 $H^r\perp A$，所以 $[V]=[A]$。若 $A,A'$ 都各向异性且 $[A]=[A']$，则某个等距 $A\perp H^a\cong A'\perp H^b$ 由定理 1.5 给出 $a=b$ 及 $A\cong A'$。于是零类对应零维各向异性核，正好是双曲空间的类。

## 2.2 在实数上，签名记录正负对消后的余数

任一非退化实二次型可先按 §1.1 对角化，再用各对角元绝对值的平方根把坐标缩放为系数 $\pm1$。记正的对角元个数为 $p$，负的个数为 $n$。投影到正坐标在任何严格正的子空间上单射，因此 $p$ 是这种子空间的最大维数。同理 $n$ 是严格负的子空间的最大维数，所以 $p,n$ 由等距类决定。这一维数论证也是有理合同证书给出实惯性数的依据。参见[《形式化数学》第四十三章 §43.1](https://github.com/glenzli/math-library/blob/e69a9ade6e2e063fe84e0c6da1f3728bf6aed549/books/formal-mathematics/43_rational_congruence_and_inertia_certificates.md#431-证书检查只需有理矩阵等式)。

**定理 2.2（实 Witt 群）。** 签名 $\sigma(q)=p-n$ 给出同构 $\sigma:W(\mathbb R)\to\mathbb Z$。

**证明。** 每添一个 $H$ 就同时增加一个正项和一个负项，故签名在 Witt 类上有定义。对正交直和拼接对角基，签名相加。将 $p$ 个正项和 $n$ 个负项配成 $\min(p,n)$ 个双曲平面，余下 $|\sigma(q)|$ 个同号项。如果 $\sigma(q)=0$，余空间为零，故 $[q]=0$，映射单射。任意正整数由若干个 $\langle1\rangle$ 的直和实现，任意负整数由若干个 $\langle-1\rangle$ 的直和实现，零维型的签名为 $0$，这给出满射。

例如 $\langle2,-3,5\rangle$ 在实数上可化为 $\langle1,-1,1\rangle$，其 Witt 类由 $\langle1\rangle$ 代表。有理型用同一个 Gram 矩阵在实数上定义后仍非退化，原来的有理等距矩阵仍可逆且保持型，$H$ 也仍是双曲平面。所以扩域给出同态 $W(\mathbb Q)\to W(\mathbb R)$，在实数签名下它将有理型送到该矩阵的实签名。

## 2.3 二元型需要一次非零值的匹配

对任意域 $F$，群 $F^\times/(F^\times)^2$ 的元素称为**平方类**，两个非零标量的商是平方时同属一类。用 $\overline a$ 记非零标量 $a$ 的平方类。设 $q$ 非退化，维数为 $m$，$M$ 是 $B_q$ 的 Gram 矩阵。定义行列式平方类及本册使用的**有符号判别式**为
$$
D(q)=\overline{\det M},
\qquad
\Delta(q)=\overline{(-1)^{m(m-1)/2}}\,D(q).
$$
零维时取空行列式 $1$。换基把 $\det M$ 乘以一个非零平方，所以两者都是等距不变量。添加一个 $H$ 时 $\det M$ 多一个因子 $-1$，而符号指数的差为 $(m+2)(m+1)/2-m(m-1)/2=2m+1$，两个负号相消。因此 $\Delta$ 也是 Witt 等价不变量。若二元型以 $ax^2+bxy+cy^2$ 写出，则 $b^2-4ac=-4\det M$，它的平方类与此处的 $\Delta(q)$ 一致。

**定理 2.3（二元型的等距判据）。** 两个非退化二元型 $q,q'$ 在 $F$ 上等距，当且仅当 $D(q)=D(q')$，且存在一个**非零** $a\in F$，使两者都表示 $a$，即某个向量的取值为 $a$。

**证明。** 等距保持行列式平方类和全部表示值。由 §1.1，非零维非退化型总表示一个非零值，故必要性成立。

反过来，分别取值为 $a$ 的向量。两个向量各自张成非退化直线，由引理 1.1 得到等距 $q\cong\langle a,c\rangle$ 和 $q'\cong\langle a,c'\rangle$，其中 $c,c'\in F^\times$。等式 $\overline{ac}=\overline{ac'}$ 意味着 $c/c'=d^2$ 对某个 $d\in F^\times$ 成立。于是 $\langle a,c\rangle\to\langle a,c'\rangle$ 的坐标映射 $(x,y)\mapsto(x,dy)$ 是等距。条件 $a\ne0$ 保证两条线可以这样拆下。零向量本来就在每个二次型中给出值零。

二元判据的同一表述可见 [J. H. Conway 与 N. J. A. Sloane，《Sphere Packings, Lattices and Groups》第 15 章 §6.1，第 373 页](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/conslo.pdf#page=22)。

**例 2.1。** 比较 $q=\langle1,3\rangle$ 与 $q'=\langle2,6\rangle$。它们的实签名均为 $2$，行列式分别为 $3$ 与 $12$，相差平方因子 $4$，故有相同的有符号判别式 $\overline{-3}$。$q'$ 在 $(1,0)$ 处取值 $2$。若 $q$ 也在有理数上表示 $2$，清去分母并除去公因子可得整数 $x,y,z$，其中 $z\ne0$，$\gcd(x,y,z)=1$，满足
$$
x^2+3y^2=2z^2.
$$
模 $3$ 时，若 $3\nmid z$，则 $x^2\equiv2\pmod3$，不可能。因此 $3\mid z$，继而 $3\mid x$。代回等式可见 $9\mid 3y^2$，于是 $3\mid y$，矛盾。两型在有理数上并不等距。两者均为正定型，因而在 $\mathbb Q$ 上各向异性，由命题 2.1 得两个不同的有理 Witt 类。扩域后，它们在 $W(\mathbb R)$ 中有同一个类。这个例子把有理问题落实到了一个具体非零值能否被表示。

## 习题

[本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**2.1。** 在实数上，求 $q=\langle4,-9,1\rangle$ 和 $r=\langle1,-4\rangle$ 的签名。给出 $q\perp r$ 的双曲平面个数及各向异性核。

</div>

<div data-mb-exercise="ch02-ex02">

**2.2。** 设非退化型 $q,r$ 的维数分别为 $m,n$。证明 $\Delta(q\perp r)=\overline{(-1)^{mn}}\Delta(q)\Delta(r)$。在 $\mathbb R$ 上取 $q=r=\langle1\rangle$，核对符号因子的作用。

</div>

<div data-mb-exercise="ch02-ex03">

**2.3。** 在 $\mathbb Q$ 上，用定理 2.3 证明 $\langle1,1\rangle\cong\langle2,2\rangle$，并给出 $\langle1,1\rangle$ 的一组新基，在该基下两系数皆为 $2$。

</div>

<div data-mb-exercise="ch02-ex04">

**2.4。** 比较有理型 $\langle1,7\rangle$ 与 $\langle3,21\rangle$，计算它们的实签名和有符号判别式，并用模 $7$ 的平方剩余证明它们在 $W(\mathbb Q)$ 中不等价。

</div>

<div data-mb-exercise="ch02-ex05">

**2.5。** 设 $d\in\mathbb Q$ 且 $d>0$。证明 $[\langle1,-d\rangle]$ 在扩域同态 $W(\mathbb Q)\to W(\mathbb R)$ 下的像为零，且它在 $W(\mathbb Q)$ 中为零恰当 $d$ 是有理平方。据此找出扩域同态核中的一个非零元素。

</div>
