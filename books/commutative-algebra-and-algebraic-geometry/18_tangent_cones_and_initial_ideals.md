# 第十八章　余切空间相同的两条曲线，为什么切锥不同

在原点看一条平面曲线，线性项如果全没了，余切空间只会说两个坐标方向都还可能存在。它区分不了两条真实的不同切向，也区分不了一个切向被算了两次。把极大理想的每一层幂逐层保留下来，就能继续看最低次非零方程。这个办法包含一个容易漏掉的条件：在取最低次项之前，必须先允许方程的任意组合与消去，不能只对选来书写的几个方程分别取最低次项。

## 18.1 把局部环按消失阶分层

设 $(A,\mathfrak m)$ 为局部环，剩余域为 $k=A/\mathfrak m$。定义
$$
\operatorname{gr}_{\mathfrak m} A
 =\bigoplus_{j\ge0}\mathfrak m^j/\mathfrak m^{j+1}.
$$
两份齐次类相乘时先乘代表元再取同次剩余类；更换一个代表只改变更高次项，所以乘法良定义。零次项是 $k$，一次项正是余切空间 $\mathfrak m/\mathfrak m^2$。仿射概形 $\operatorname{Spec}\operatorname{gr}_{\mathfrak m} A$ 称为对应点处的切锥。它有一个分次结构，而不能仅用最高维部分的点集来代替。

令 $R=k[x_1,\ldots,x_n]_{(x_1,\ldots,x_n)}$，$\mathfrak n=(x_1,\ldots,x_n)R$。分式 $f/g$ 中 $g(0)\ne0$，所以其消失阶与 $f$ 相同。若 $f_d$ 是 $f$ 的最低次非零齐次部分，则消失阶为 $d$，在 $\mathfrak n^d/\mathfrak n^{d+1}$ 中的代表恰为 $f_d/g(0)$：乘回 $g$ 后，两者的差的次数至少 $d+1$。反过来任何非零 $d$ 次齐次多项式都不在 $\mathfrak n^{d+1}$ 中，因为乘以任何原点值非零的分母也不会消掉它的 $d$ 次项。因此 $\operatorname{gr}_{\mathfrak n}R$ 是标准分次多项式环。

## 18.2 商环的初始理想要用全部关系

对 $0\ne f\in R$，用 $\operatorname{in}_{\mathfrak n}(f)$ 表示消失阶处的最低次齐次类。对 $J\subseteq\mathfrak n$，定义 $\operatorname{in}_{\mathfrak n}(J)$ 是由所有 $0\ne f\in J$ 的最低次类生成的齐次理想。

**定理 18.1。** 设 $A=R/J$，$\mathfrak m=\mathfrak n/J$。则
$$
\operatorname{gr}_{\mathfrak m} A
 \cong \operatorname{gr}_{\mathfrak n} R/\operatorname{in}_{\mathfrak n}(J).
\tag{18.1}
$$

**证明。** 每次 $\mathfrak m^d$ 都是 $\mathfrak n^d$ 的像，所以自然的分次映射满射。一个 $d$ 次类由 $f\in\mathfrak n^d$ 代表，其像为零当且仅当 $f\in J+\mathfrak n^{d+1}$。这时写 $f=g+h$，其中 $g\in J$、$h\in\mathfrak n^{d+1}$；因此 $g\in\mathfrak n^d$ 且有与 $f$ 相同的 $d$ 次类。若该类非零，它就是 $g$ 的最低次类。反过来，$J$ 中每个非零元素的初始类的像都为零。因此每个非零齐次核元素都在初始理想里，而初始理想也包含于核。$\square$

**例 18.2（最低次项会相消）。** 在三个变量中取 $J=(x+y^2,x-z^2)$。展示的两个生成元初始类都是 $x$，但它们相减给 $y^2+z^2$，而这一项不被 $x$ 整除。所以光取两条展示关系会漏掉切锥的一条方程。实际上用 $x=-y^2$ 消去 $x$ 后，商环同构于 $k[y,z]_{(y,z)}/(y^2+z^2)$，而极大理想由 $y,z$ 生成。这给出初始理想恰好是 $(x,y^2+z^2)$。

## 18.3 主方程的两种形状

**命题 18.3。** 若 $J=(f)$ 且 $f$ 在原点的最低非零齐次部分为 $f_d$（允许原方程乘以局部单位），则切锥是 $k[x_1,\ldots,x_n]/(f_d)$。

**证明。** 因 $\operatorname{gr}_{\mathfrak n}R$ 是整环，两个非零初始类的乘积非零，因此 $\operatorname{in}_{\mathfrak n}(gf)=\operatorname{in}_{\mathfrak n}(g)\operatorname{in}_{\mathfrak n}(f)$。这一点恰排除了乘积的最低次项再次相消。于是 $\operatorname{in}_{\mathfrak n}((f))=(f_d)$，代入 (18.1) 即得；一个局部单位的初始类是非零标量，不影响理想。$\square$

例如尖点 $y^2-x^3=0$ 的切锥是 $y^2=0$，一条带平方零结构的双线；而 $xy-x^3=0$ 的切锥是 $xy=0$，两条不同直线。两者线性方程都为空，所以余切空间均二维。但关联分次环不相同，区别在二次关系中已经显现。

## 习题

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 求局部曲线 $x^2+xy^2+y^5=0$ 的切锥，算出各层 $\dim_k\mathfrak m^j/\mathfrak m^{j+1}$ 以及 $\dim_k A/\mathfrak m^{N+1}$。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 比较 $xy-x^3$ 与 $x^2-y^3$ 给出的局部曲线的余切空间、切锥的约化点集及其幂零结构。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 为例 18.2 写出消去 $x$ 的两个逆同态，并证明它们给出相应的极大理想过滤的同构。由此写出初始理想，而不止指出某个缺漏的生成元。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 令 $A=k[x,y]_{(x,y)}/(x^2,xy,y^3)$。找出分次环的齐次向量空间基、Hilbert 级数与 $A$ 的长度。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 在尖点 $y^2-x^3=0$ 中，作新坐标 $u=x,\ v=y+x^2$，求新方程的切锥。说明一般的可逆局部坐标变换为什么由一次项决定它在切锥上的作用。

</div>

[查看本章题解](SOLUTIONS.md#第十八章)
