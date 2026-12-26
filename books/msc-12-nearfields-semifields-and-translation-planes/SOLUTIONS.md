# 习题解答

## 第一章

[返回本章习题](01_right_nearfields_and_dickson_construction.md#习题)

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 对任意 $x$，结合律给
$$
(R_c\circ R_b)(x)=(x\star b)\star c=x\star(b\star c)=R_{b\star c}(x).
$$
因此对非零 $c,d$，
$$
R_{c^{-1_\star}}\circ R_{d^{-1_\star}}
=R_{d^{-1_\star}\star c^{-1_\star}}
=R_{(c\star d)^{-1_\star}}.
$$
这些映射保持加法且可逆，所以这确实是到加法自同构群的同态。若 $R_{c^{-1_\star}}=R_{d^{-1_\star}}$，在 $1$ 处取值给 $c^{-1_\star}=d^{-1_\star}$，故 $c=d$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 原域中的 $-1$ 是平方，故 $-g$ 与 $g$ 同在非平方陪集。式 (1.1) 给
$$
g\star(-g)=-\sigma(g)g,\qquad
(-g)\star g=\sigma(-g)g=-\sigma(g)g.
$$
由于 $\sigma(g)g=(1-i)(1+i)=-1$，两式都为 $1$，故 $g^{-1_\star}=-g$。另外 $g\star g=-1\ne1$，且 $(-1)\star(-1)=1$。由结合律，$g$ 的四次幂为 $1$，阶恰为 $4$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 每个非零平方 $a^2$ 满足 $(a^2)^{(q^2-1)/2}=1$，由原域 $F^\times$ 的阶得到这一等式。$H$ 恰有 $(q^2-1)/2$ 个元素，所以 $X^{(q^2-1)/2}-1$ 的全部根就是 $H$。若 $\lambda\in k^\times$，则 $\lambda^{q-1}=1$，并且
$$
\lambda^{(q^2-1)/2}=(\lambda^{q-1})^{(q+1)/2}=1 .
$$
故 $\lambda\in H$，所以 $a\star\lambda=a\lambda$。又因为 $\sigma(\lambda)=\lambda$，对 $a\ne0$ 有 $\lambda\star a=\sigma^{\epsilon(a)}(\lambda)a=\lambda a$。零因子情形由吸收律得到。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 若 $\lambda\in k^\times$、$c\in F^\times$，由练习 1.3 有 $\lambda\in H$，从而 $\epsilon(\lambda c)=\epsilon(c)$。所以
$$
u\star(\lambda c)=\sigma^{\epsilon(c)}(u)\lambda c
=\lambda(u\star c).
$$
$\lambda$ 或 $c$ 为零时等式也成立。因为 $\lvert H\rvert=(q^2-1)/2>q-1$，可选 $v\in H\setminus k$。若 $c\mapsto u\star c$ 也保持加法，它就是 $k$-线性的，并与原域的乘法映射 $c\mapsto uc$ 在 $1,v$ 处取值相同。$1,v$ 是二次扩张 $F/k$ 的一组基，故两映射应处处相同。但对任一非平方 $c$，$u\star c=\sigma(u)c\ne uc$，因为 $\sigma$ 的固定域恰为 $k$。矛盾。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 利用 $\star$ 的右分配律，
$$
a\diamond(b+c)=(b+c)\star a=b\star a+c\star a
=a\diamond b+a\diamond c.
$$
在九元例子中，$(1+i)\diamond i=i\star(1+i)=1-i$，但 $1\diamond i+i\diamond i=i\star1+i\star i=i-1$。这两个值不同，所以 $\diamond$ 的右分配律失效。

</div>

## 第二章

[返回本章习题](02_finite_semifields_and_unit_normalization.md#习题)

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 两个映射 $R_e,L_e$ 都把 $z$ 送到 $\alpha e z$，其逆把 $z$ 送到 $z/(\alpha e)$。所以
$$
x\diamond y=\alpha\frac{x}{\alpha e}\frac{y}{\alpha e}
=\frac{xy}{\alpha e^2}.
$$
新单位 $w=e*e=\alpha e^2$ 满足 $x\diamond w=x=w\diamond x$。直接计算 $(\alpha ex)\diamond(\alpha ey)=\alpha xy=x*y$，就是同位 $(R_e,L_e,\mathrm{id})$ 所需的等式。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 若 $w$ 为两侧单位，由 $w*1=1$ 可得 $\sigma(w)=1$，所以 $w=1$。但对 $\sigma(x)\ne x$ 的 $x$，$1*x=\sigma(x)\ne x$，矛盾。任取 $e\ne0$，两侧映射都为 $z\mapsto\sigma(ez)$，逆映射为 $z\mapsto \sigma^{-1}(z)/e$。因此
$$
x\diamond y
=\sigma\left(\frac{\sigma^{-1}(x)\,\sigma^{-1}(y)}{e^2}\right)
=\frac{xy}{\sigma(e^2)}.
$$
新单位是 $\sigma(e^2)=e*e$，可直接代入两侧乘法公式检验。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** $g=1+i$ 在原域中的阶为 $8$，而非零平方群的阶为 $4$，故 $\lambda=g$ 为非平方。记 $u=(0,1)$，由式 (2.3) 有 $u*u=(\lambda,0)$ 与 $u*(i,0)=(0,i)$。所以
$$
(u*u)*(i,0)=(\lambda i,0)=(i-1,0),\qquad
u*(u*(i,0))=(\lambda i^3,0)=(1-i,0).
$$
后两个值在 $K^2$ 中不同。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 取 $(s,1)$ 与 $(-s,1)$。两对均非零。乘积的第一分量是 $-s^2+s^2\cdot 1^{p^j}=0$，第二分量是 $s-s=0$。因此乘积为零，违反无零因子条件。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** $Z^2-\lambda$ 因 $\lambda$ 为非平方而没有 $K$-根，作为二次多项式遂不可约。商 $K[Z]/(Z^2-\lambda)$ 是域，每个元素唯一写为 $a+b\bar Z$。映射 $(a,b)\mapsto a+b\bar Z$ 因此是线性双射，且
$$
(a+b\bar Z)(c+d\bar Z)=ac+\lambda bd+(ad+bc)\bar Z,
$$
正好保持给定乘法。恒等的 $\sigma$ 下不存在 $z$ 使 $\sigma(z)\ne z$，所以定理 2.5 用来区分两种加括号方式的两个计算值在这里相等。域结构直接给出结合律。

</div>

## 第三章

[返回本章习题](03_affine_planes_and_semifield_spreads.md#习题)

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 用式 (3.2)，必须解 $i\star m=1-i$，固定的是左因子 $i$。由例 1.4，$m=g=1+i$ 是解，由 $L_i$ 单射性即是唯一解。在 $x=1$ 处代入 $y=0$ 得 $b=-g$。在 $x=g$ 处得到 $g\star g-g=-1-g=1-i$，确实经过 $Q$。所以所求直线为 $y=x\star g-g$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 斜率分别为 $g=1+i$ 和 $1$。式 (3.3) 为 $(R_g-R_1)(x)=g$。取 $x=i$，则
$$
i\star g-i=(1-i)-i=1-2i=1+i=g
$$
（特征为 $3$）。因此交点为 $(i,1-i)$。$R_g-R_1$ 可加，且若一个非零 $x$ 在其核中，就有 $x\star g=x\star 1$。由 $L_x$ 单射性会推出 $g=1$，矛盾，所以交点唯一。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 仿射平面有 $9^2=81$ 个点，十个方向各有九条线，共 $90$ 条，每条线有九个点。射影补全增加十个方向点和一条线，所以有 $91$ 个点和 $91$ 条线。每条补全的仿射线有九个仿射点和一个方向点，$\ell_\infty$ 有十个方向点。经过仿射点的线在每个方向恰有一条，共十条。经过无穷远点的线是相应平行类的九条补全线，加上 $\ell_\infty$，也是十条。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 参数线性且可在第一列读出，所以 $\mathcal S$ 是二维线性子空间，$\theta$ 是线性同构。矩阵的行列式为 $a^2+b^2$。在 $\mathbb F_3$ 中，非零元素的平方为 $1$，因此当 $(a,b)\ne(0,0)$ 时，该行列式是 $1$ 或 $2$，均非零。取 $x=(a,b)$ 与 $y=(c,d)$，则 $\theta(y)(x)=(ac-bd,ad+bc)$。在 $V$ 与 $\mathbb F_3[i]$ 的加法坐标对应 $(a,b)\mapsto a+bi$ 下，这就是 $i^2=-1$ 的原域乘法，且 $(1,0)$ 已是单位。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 此时 $F=G=\sigma$、$H=\mathrm{id}$，正规化后的 $\diamond$ 是域乘法。式 (3.6) 为 $(x,y)\mapsto(\sigma(x),y)$。若原线为 $y=\sigma(xm)+b$，则新坐标满足 $y'=\sigma(x)\sigma(m)+b=x'\sigma(m)+b$。由于 $\sigma$ 是双射，像是整条新线，斜率为 $\sigma(m)$、截距仍为 $b$。竖线 $x=c$ 映为 $x'=\sigma(c)$。

</div>
