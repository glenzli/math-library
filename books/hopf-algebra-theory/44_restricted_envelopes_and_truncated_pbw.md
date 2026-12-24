# 第四十四章　受限包络的截断 PBW 基：把特征次幂压回 Lie 代数

在特征 $p$ 里，矩阵的 $p$ 次幂并不总能当作独立的新方向。例如对角投影的任意正整数次幂仍是自身。若 Lie 代数已经知道每个元素的 $p$ 次幂应当等于哪个 Lie 元素，那么普通泛包络把这些关系忘了，受限泛包络则把它们加回来。本章先从结合代数看明白 $p$ 次幂的交叉项，再用 PBW 基证明截断只删除高幂，不会偷偷压掉原来的一次 Lie 元素。最后把这个结果用回上一章，验证张量 Hopf 代数的原始空间究竟自由在哪个范畴。

## 44.1 受限 Lie 代数的三个恒等式

始终设 $k$ 为特征 $p>0$ 的域，$\operatorname{ad}x(y)=[x,y]$。**定义。** 受限 Lie 代数是带有函数 $x\mapsto x^{[p]}$ 的 Lie 代数，满足

$$
\begin{aligned}
(\lambda x)^{[p]}&=\lambda^p x^{[p]},\\
[x^{[p]},y]&=(\operatorname{ad}x)^p(y),\\
(x+y)^{[p]}&=x^{[p]}+y^{[p]}+\sum_{i=1}^{p-1}s_i(x,y).
\end{aligned}
$$

这里 $i\,s_i(x,y)$ 定义为 $(\operatorname{ad}(t x+y))^{p-1}(x)$ 的 $t^{i-1}$ 系数。受限 Lie 同态必须保括号、线性结构和此幂运算。上式中的 $i$ 在域里可逆；第三式不是一般的可加性。

**命题。** 任意结合代数 $A$ 的交换子 Lie 代数取 $x^{[p]}=x^p$ 即为受限 Lie 代数。

**证明。** 齐次式显然。左乘 $L_x$ 和右乘 $R_x$ 交换，因此
$(\operatorname{ad}x)^p=(L_x-R_x)^p=L_{x^p}-R_{x^p}$。写 $Z=t x+y$。由于 $(-1)^j\binom{p-1}{j}=1$ 在 $k$ 中成立，

$$
(\operatorname{ad}Z)^{p-1}(x)=
\sum_{j=0}^{p-1}Z^{p-1-j}xZ^j=\frac{d}{dt}Z^p.
$$

第一等式来自展开 $L_Z-R_Z$，第二等式来自逐因子求导。若 $c_i$ 是 $Z^p$ 的 $t^i$ 系数，对 $1\le i<p$，比较导数的对应系数得 $c_i=s_i(x,y)$。两个端点系数分别是 $y^p,x^p$；令 $t=1$ 即得第三式。

比如 $p=2$ 时，$s_1(x,y)=[y,x]=[x,y]$，所以两个元素的和的平方一般多出一个交换子。正如[上一章](43_primitive_elements_of_tensor_hopf_algebras.md)的命题，特征 $p$ 的 Hopf 代数的原始空间对交换子和 $p$ 次幂封闭，因而是受限 Lie 代数。

## 44.2 中央关系和截断 PBW

设 $\mathfrak g$ 是受限 Lie 代数。在普通 $U(\mathfrak g)$ 内记

$$
z(x)=x^p-x^{[p]},\qquad
u(\mathfrak g)=U(\mathfrak g)/(z(x):x\in\mathfrak g).
$$

**引理。** $z(x)$ 中央，且 $z$ 可加、满足 $z(\lambda x)=\lambda^p z(x)$；故上述理想只需由任一组基 $(x_i)$ 的 $z_i=z(x_i)$ 生成。

**证明。** 第一节的结合计算与第二条受限恒等式给出 $[z(x),y]=0$ 对所有 $y\in\mathfrak g$ 成立，而这些元生成普通包络。两种 $p$ 幂的加法交叉项相同，求差抵消；标量式同理。基展开有限，故足以取这些有限线性组合生成的关系。

**定理（截断 PBW）。** 固定一组有序基 $(x_i)$。$u(\mathfrak g)$ 的基为按序排列的有限支撑单项式 $\prod_i x_i^{r_i}$，其中 $0\le r_i<p$。特别地 $\mathfrak g\to u(\mathfrak g)$ 注入；若 $\dim\mathfrak g=d<\infty$，则 $\dim u(\mathfrak g)=p^d$。

**证明。** 普通包络的 PBW 过滤里 $z_i$ 的最高符号是 $\overline{x_i}^{\,p}$，因为 $x_i^{[p]}$ 至多占一个 Lie 因子。考虑 $U(\mathfrak g)$ 中所有元素

$$
\Bigl(\prod_i z_i^{q_i}\Bigr)\Bigl(\prod_i x_i^{r_i}\Bigr),
\qquad q_i\ge0,\quad 0\le r_i<p .
$$

它们的最高符号是不同的 $\prod_i\overline{x_i}^{\,p q_i+r_i}$，且穷尽交换单项式，因为每个指数都有唯一的带余除法。线性组合在最高层不可能相消，故这是一组线性无关元；按 PBW 阶数逐层剥离又证明其张成。中央性说明对 $z_i$ 的乘法只是把相应 $q_i$ 加一。故所取理想恰由至少一个 $q_i>0$ 的基元素张成；把这些基元素删去便得结论。一阶生成元都保留，维数则按指数独立选择计数。

**推论。** 在继承的 PBW 过滤里，
$\operatorname{gr}u(\mathfrak g)\simeq S(\mathfrak g)/(\overline{x_i}^{\,p}:i\in I)$。

**证明。** 上述构造的降阶过程没有使用超过待化简元素阶数的基元素。因此截断单项式的最高符号仍以其总指数给出伴随分次的基；而每个 $\overline{x_i}^{\,p}$ 被 $x_i^p=x_i^{[p]}$ 杀掉。由这些共同的单项式基得到同构。

## 44.3 Hopf 结构、原始元与自由对象

**命题。** $u(\mathfrak g)$ 继承 Hopf 结构，且 $P(u(\mathfrak g))=\mathfrak g$。

**证明。** 在 $U(\mathfrak g)$ 中 $x,x^{[p]}$ 原始，所以由上一章的命题 $z(x)$ 也原始。于是它们生成余理想，余单位为零且反极把每个原始的 $z(x)$ 送到 $-z(x)$，故可取 Hopf 商。受限包络里一次原始元已注入。反过来，若原始元的最高 PBW 阶数 $m\ge2$，它在截断多项式代数中的最高符号也原始。取该符号中系数非零且总次数为 $m$ 的一项 $\overline x^\alpha$，再挑一个 $\alpha_i>0$。在余乘里拆出 $\overline{x_i}\otimes\overline{x}^{\,\alpha-e_i}$ 的系数为非零原系数乘 $\alpha_i$；两个张量因子都是截断基元素，且这对指数唯一确定 $\alpha$，没有别项抵消。由于 $0<\alpha_i<p$，这是不允许的混合项。因此 $m\le1$，再用余单位去掉常数即得结论。

**定理（自由受限 Lie 代数）。** $R=P(T(V))$ 带普通交换子和 $p$ 次幂，是 $V$ 上的自由受限 Lie 代数。

**证明。** 上一章的原始元基由普通 Lie 括号基 $b_i$ 的迭代 $p$ 次幂组成，所以 $R$ 作为受限 Lie 代数由 $V$ 生成。给任意受限 Lie 代数 $\mathfrak a$ 和线性映射 $f:V\to\mathfrak a$，先把 $\mathfrak a$ 注入 $u(\mathfrak a)$，再借张量代数的自由性得到代数同态 $T(V)\to u(\mathfrak a)$。它保余乘和余单位，因为这些等式在原始生成元 $V$ 上成立；所以原始元映到 $P(u(\mathfrak a))=\mathfrak a$。限制后保交换子和幂，得到所求受限 Lie 同态。生成性给唯一性。自由的是带 $[p]$ 的对象，不是把同一原始空间当成只带普通括号的自由对象。

## 习题

<div data-mb-exercise="ch44-ex01">

设 $p=3$。用 $t$ 系数的定义算出 $s_1(x,y)$ 和 $s_2(x,y)$，并把 $(x+y)^{[3]}$ 完全写出。

</div>

<div data-mb-exercise="ch44-ex02">

在二维矩阵代数中令 $x=E_{11},\,y=E_{12}$。证明 $k x+k y$ 是受限 Lie 子代数，算出括号及每个 $a x+b y$ 的受限幂。写出其受限包络按 $y<x$ 排序的基和维数。

</div>

<div data-mb-exercise="ch44-ex03">

令 $\mathfrak g=k x$，且 $x^{[p]}=\lambda x$。写出受限包络及其原始空间。若 $\lambda=0$，说明环为何局部；若 $\lambda\ne0$，说明它为何是有限个域的直积。

</div>

<div data-mb-exercise="ch44-ex04">

延续习题 44.2，取 $p=2$。求自然表示 $u(\mathfrak g)\to M_2(k)$ 的像与核，说明 Lie 子代数的忠实表示为何未必给出整个受限包络的忠实表示。

</div>

<div data-mb-exercise="ch44-ex05">

令 $V=k a+k b$ 且 $p=2$。证明张量 Hopf 原始空间 $P(T(V))$ 到一维零受限幂的交换 Lie 代数 $k e$ 有唯一的受限 Lie 同态取 $a\mapsto e,\ b\mapsto e$。求它在字长二基上的值，并给出一个有相同字母取值、但不受限的普通 Lie 同态。

</div>
