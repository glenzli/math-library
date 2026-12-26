# 习题解答

## 第一章　多项式变换怎样在坐标环上求逆

<div data-mb-solution="apa-composition-order-answer" data-mb-for="apa-composition-order">

**解答 1.1。** 直接代入得

$$
S\circ T=(y,x+y^2),\qquad T\circ S=(y+x^2,x).
$$

$S^{-1}=S$，$T^{-1}=(x-y^2,y)$，因此第一式的逆是 $T^{-1}\circ S=(v-u^2,u)$，第二式的逆是 $S\circ T^{-1}=(v,u-v^2)$，其中输入记为 $(u,v)$。在坐标环上，$\Phi_S$ 交换 $x,y$，再作 $\Phi_T$ 时，$x$ 的像为 $\Phi_T(y)=y$，$y$ 的像为 $\Phi_T(x)=x+y^2$。这正是 $\Phi_{S\circ T}$ 的两个生成元的像。

</div>

<div data-mb-solution="apa-triangular-inverse-answer" data-mb-for="apa-triangular-inverse">

**解答 1.2。** 令 $(u,v)=(2x+y^3,3y-1)$。由第二项得 $y=(v+1)/3$，所以逆式为

$$
G(u,v)=\left(\frac{u-((v+1)/3)^3}{2},\,\frac{v+1}{3}\right).
$$

若记 $s=(v+1)/3$，$F(G(u,v))=(u-s^3+s^3,3s-1)=(u,v)$。反过来，$v=3y-1$ 使 $s=y$，$u=2x+y^3$ 使逆式第一项返回 $x$，故 $G(F(x,y))=(x,y)$。导数矩阵为

$$
\begin{pmatrix}2&3y^2\\0&3\end{pmatrix},
$$

所以 $J_F=6$。

</div>

<div data-mb-solution="apa-finite-field-shear-answer" data-mb-for="apa-finite-field-shear">

**解答 1.3。** $F$ 是三角剪切，其逆为 $(x-y^q+y,y)$，代入任一方向都在第一项消去 $y^q-y$，第二项一直保留 $y$。对每个 $a\in\mathbb F_q$ 都有 $a^q=a$，因为非零元组成阶为 $q-1$ 的乘法群，且 $a=0$ 也满足等式。所以 $F$ 作为点上的函数是恒等的。坐标环上的 $\Phi_F(x)=x+y^q-y$，其中 $y^q-y$ 是非零多项式（$q>1$），故 $\Phi_F$ 不是恒等。$DF$ 上三角且两个对角项都为 $1$，所以 $J_F=1$。

</div>

<div data-mb-solution="apa-jacobian-necessity-answer" data-mb-for="apa-jacobian-necessity">

**解答 1.4。** 导数矩阵为

$$
D F=\begin{pmatrix}2x&1\\0&1\end{pmatrix},\qquad J_F=2x.
$$

若 $k$ 的特征为二，$J_F=0$，它不是单位。若特征不同于二，$2x$ 是非常数多项式，也不是单位。推论 1.3 要求有多项式逆时 $J_F\in k^\times$，所以两种情况都排除多项式逆。

</div>

<div data-mb-solution="apa-separated-polynomials-answer" data-mb-for="apa-separated-polynomials">

**解答 1.5。** 若 $G=(G_1,G_2)$ 为逆，$G\circ F=\mathrm{id}$ 给出

$$
G_1(f(x),g(y))=x,\qquad G_2(f(x),g(y))=y.
$$

在第一式令 $y=0$，令 $h_1(t)=G_1(t,g(0))$，便有 $h_1(f(x))=x$。$h_1$、$f$ 都非常数。非零首项相乘给出 $\deg(h_1\circ f)=\deg h_1\cdot\deg f=1$，故 $\deg f=1$。在第二式令 $x=0$，令 $h_2(t)=G_2(f(0),t)$，同一理由给出 $\deg g=1$。反过来，若 $f(t)=at+b$、$g(t)=ct+d$ 且 $a,c\ne0$，则 $\bigl((u-b)/a,(v-d)/c\bigr)$ 是多项式逆。

</div>

## 第二章　交替剪切怎样改变次数

<div data-mb-solution="apa-two-step-inverse-answer" data-mb-for="apa-two-step-inverse">

**解答 2.1。** 第一、第二步的参数分别为 $a_1=-1,a_2=3$，两个一元多项式的次数为 $3,2$。由定理 2.1，复合的坐标次数为 $3,6$。实际复合为

$$
F=(y^3+x,\,(y^3+x)^2-3y).
$$

若输出为 $(u,v)$，则 $v=u^2-3y$，故 $y=(u^2-v)/3$，而 $x=u-y^3$。逆式即

$$
(u,v)\longmapsto\left(u-\left(\frac{u^2-v}{3}\right)^3,\,
\frac{u^2-v}{3}\right).
$$

两个方程都由这组式子满足，故代入 $F$ 得回原来的 $(u,v)$。若先代入 $F$ 的输出再按式求逆，先还原 $y$，再还原 $x$，所以也是另一方向的逆。由每一步的 Jacobian 等于 $a_i$，形式链式法则给 $J_F=(-1)\cdot3=-3$。

</div>

<div data-mb-solution="apa-top-coefficient-answer" data-mb-for="apa-top-coefficient">

**解答 2.2。** 次数依次为 $d_1=2,d_2=3,d_3=2$，首项系数依次为 $c_1=2,c_2=-3,c_3=5$。因此

$$
D_1=2,\quad D_2=6,\quad D_3=12,\qquad
C_1=2,\quad C_2=-3\cdot 2^3=-24,\quad C_3=5\cdot(-24)^2=2880.
$$

第一项来自第二步的第二项，所以 $X_3^{\rm top}=-24y^6$，而 $Y_3^{\rm top}=2880y^{12}$。低次项在每次代入时的次数都低于这两项的次数，因而无需展开。

</div>

<div data-mb-solution="apa-iterate-degree-answer" data-mb-for="apa-iterate-degree">

**解答 2.3。** 两个步骤的次数因子都为 $2$，所以定理 2.1 给 $\deg F=4$。对 $n>0$，$F^n$ 是由 $2n$ 个二次步进组成的连续序列，同一定理给 $\deg F^n=2^{2n}=4^n$。对 $n<0$，用推论 2.2 的逆公式，每个逆步骤与一个二次步进只差两端的坐标交换。相邻的交换相消，次数仍按 $2$ 乘，所以 $\deg F^n=4^{|n|}$。$n=0$ 则 $F^0=\mathrm{id}$、次数为一。任何正次幂的次数都大于一，故无法等于恒等变换。

</div>

<div data-mb-solution="apa-cancellation-or-swap-answer" data-mb-for="apa-cancellation-or-swap">

**解答 2.4。** 省略交换得到

$$
U\circ T=(x+y^2-y^2+y,y)=(x+y,y),
$$

次数为一。两次变换保留同一个 $y$，所以二次项直接相加并消去。插入交换后令 $z=x-y^2+y$，则

$$
T\circ S\circ U=(y+z^2,z).
$$

$z$ 的最高齐次项为 $-y^2$，$z^2$ 的最高齐次项为 $y^4$，它不会被一次项 $y$ 消去。所以两个坐标的次数为 $4,2$，映射次数为四。特征二时，$-1=1$，第一式中同样有 $y^2-y^2=0$，第二式中 $(-y^2)^2=y^4$ 的系数仍为一，故两个次数都不变。

</div>

<div data-mb-solution="apa-coordinate-degree-pairs-answer" data-mb-for="apa-coordinate-degree-pairs">

**解答 2.5。** 定理 2.1 给次数对 $(D_{r-1},d_r D_{r-1})$。因此可能的对恰有形状 $(a,ab)$，其中 $a,b$ 为整数、$a\geq1$、$b\geq2$。当 $a=1$ 时，取一个步进 $H_{1,t^b}$，其两个坐标次数为 $1,b$。当 $a\geq2$ 时，先取 $H_{1,t^a}$，再取 $H_{1,t^b}$。第一个步骤后次数为 $(1,a)$，第二个步骤后即为 $(a,ab)$。这两个构造都满足定理要求的非线性多项式条件，并在任意域上成立。

</div>
