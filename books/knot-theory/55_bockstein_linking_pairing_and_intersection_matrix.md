# 第五十五章　挠链接型为什么一定非退化，又怎样由一个四维整数交数矩阵的逆读出

上一章通过实际二链求得透镜空间的分数链接型，并用它排除两个有理纽结的等价性。本章先给出一般闭定向三维流形上的上同调解释，说明非退化性并非只在透镜例子中发生。然后考虑一个四维流形的边界，通过整数交数格得到其边界挠群和分式配对，建立未来用于纽结切片障碍的计算方法。

## 55.1 Bockstein 与对偶的精确关系

设 $Y$ 为闭连通定向三维流形，$G=\operatorname{Tor}H_1(Y;\mathbb Z)$。系数短正合列

$$
 0\to\mathbb Z\to\mathbb Q\to\mathbb Q/\mathbb Z\to0
$$

产生 Bockstein 同态

$$
 \beta:H^1(Y;\mathbb Q/\mathbb Z)\longrightarrow H^2(Y;\mathbb Z).
$$

由长正合列及有限生成性，$\operatorname{im}\beta$ 恰为 $H^2(Y;\mathbb Z)$ 的挠子群：因为其后到有理上同调的映射恰好杀掉整数挠元。此处和下文使用整数 Poincaré 对偶 $\operatorname{PD}_Y:H_1(Y;\mathbb Z)\simeq H^2(Y;\mathbb Z)$。

给定 $a\in G$，取 $\eta\in H^1(Y;\mathbb Q/\mathbb Z)$ 满足 $\beta\eta=\operatorname{PD}_Y(a)$。对 $b\in G$，定义

$$
 B(a,b)=\langle\eta,b\rangle\in\mathbb Q/\mathbb Z.
 \tag{55.1}
$$

若 $\eta$ 换成另一原像，则二者之差来自 $H^1(Y;\mathbb Q)$；有理系数的一次上同调类作为有理值同态在挠循环上取值为零。因此 (55.1) 与原像选择无关。

说明它与第五十四章的二链定义一致：若 $a$ 由 $\alpha$ 表示，$p\alpha=\partial A$，则以分数二链 $A/p$ 与一链的横截交数给出有理一次上链。其上边界是整数二上链，即表示 $\alpha$ 的 Poincaré 对偶（由交链边界公式）。因此模整数的一上链是 cocycle，Bockstein 恰为 $\operatorname{PD}_Y(a)$。在表示 $b$ 的循环 $\gamma$ 上取值成为 $A\cdot\gamma/p\bmod\mathbb Z$。取与上一章相同的交数和对偶定向约定，即

$$
 \boxed{\lambda_Y(a,b)=\langle\beta^{-1}\operatorname{PD}_Y(a),b\rangle
       =\langle\eta\smile\operatorname{PD}_Y(b),[Y]\rangle.}
 \tag{55.2}
$$

第二式是 cap/cup 对偶公式；括号中的 $\beta^{-1}$ 表示任一原像，并非宣称 $\beta$ 在一般流形上为同构。

## 55.2 非退化性

**定理 55.1。** 闭定向三维流形的挠链接型诱导同构

$$
 G\longrightarrow\operatorname{Hom}(G,\mathbb Q/\mathbb Z),
 \qquad a\longmapsto\lambda_Y(a,\cdot).
 \tag{55.3}
$$

**证明。** 由 universal coefficient 定理的一次情形，$H^1(Y;\mathbb Q/\mathbb Z)=\operatorname{Hom}(H_1(Y),\mathbb Q/\mathbb Z)$（$H_0$ 自由）。同理 $H^1(Y;\mathbb Q)=\operatorname{Hom}(H_1(Y),\mathbb Q)$。限制同态到 $G$ 的映射满射：把 $H_1(Y)=\mathbb Z^b\oplus G$ 选一个分裂，则 $G$ 上任一同态可零延拓至自由部分。其核正是从 $H^1(Y;\mathbb Q)$ 来的类：在挠部分取零的映射只由自由生成元的 $\mathbb Q/\mathbb Z$ 值决定，每个值可任取一个有理数提升。

因此 Bockstein 短正合段给

$$
 \operatorname{Tor}H^2(Y;\mathbb Z)\simeq
 H^1(Y;\mathbb Q/\mathbb Z)/\operatorname{im}H^1(Y;\mathbb Q)
 \simeq\operatorname{Hom}(G,\mathbb Q/\mathbb Z).
$$

通过 Poincaré 对偶从 $G$ 进入此同构，所得确实是 (55.3)，因配对公式 (55.2)。证毕。

结合第五十四章二链定义的对称性，这说明挠链接型是有限群上的完美对称双线性配对。对有理同调三维球面，整个 $H_1(Y;\mathbb Z)$ 都是挠群，且 $H^1(Y;\mathbb Q)=H^2(Y;\mathbb Q)=0$，此时 $\beta$ 自身就是同构。

## 55.3 四维交数格与其对偶格

设 $X$ 为紧连通定向光滑四维流形，$\partial X=Y$（外法向在前的边界定向），假设 $Y$ 为有理同调三维球面，$H_1(X;\mathbb Z)=0$，且 $H_2(X;\mathbb Z)$ 自由。记该自由群的某一整基 $e_1,\ldots,e_n$ 的交数矩阵为 $Q=(e_i\cdot e_j)$。

由 Poincaré–Lefschetz 对偶及 universal coefficient 定理，

$$
 H_2(X,Y;\mathbb Z)\simeq H^2(X;\mathbb Z)
       \simeq\operatorname{Hom}(H_2(X;\mathbb Z),\mathbb Z).
$$

故相对群为对偶自由格，取相对基 $u_i$ 满足 $e_i\cdot u_j=\delta_{ij}$。因 $H_2(Y)=0$（闭定向三维且 $H_1(Y)$ 有限），相对长正合列中的相关段为

$$
 0\to H_2(X;\mathbb Z)\xrightarrow{Q}
 H_2(X,Y;\mathbb Z)\xrightarrow{\partial}
 H_1(Y;\mathbb Z)\to0.
$$

这里首个箭头正是 $Q$，因为相对像与每个绝对基的交数给相对坐标。于是 $Q$ 非奇异（商群有限），并得到

$$
 \boxed{H_1(Y;\mathbb Z)\simeq\mathbb Z^n/Q\mathbb Z^n,\qquad
                     |H_1(Y;\mathbb Z)|=|\det Q|.}
 \tag{55.4}
$$

当 $Q$ 为幺模矩阵时边界一阶同调消失。一般情况下，Smith 正规形给全部循环因子，未必只有一个。

## 55.4 为什么是负的逆矩阵

设整数列向量 $u,v$ 分别代表相对二循环以及它们在边界上的一循环 $\alpha,\gamma$。用一般位置使边界循环互不相交，相对二循环在内部横截并在边界领圈按乘积方式延拓。取有理边界二链 $P$ 满足 $\partial P=\alpha$（$[\alpha]$ 为挠元）；按领圈将 $P$ 稍推入内部并加短环带保留同一边界。由相对代表 $U$ 减去这只盖 $P$，得到有理绝对二循环。其相对像为 $u$，故根据前节在有理同调中的同构，它的绝对坐标为 $Q^{-1}u$。

令 $V$ 为 $v$ 的整相对代表，则与上述绝对二循环的交数为 $v^TQ^{-1}u$。另一方面它也等于 $U$ 与 $V$ 的整交数，减去 $P$ 与边界 $\gamma$ 的有理交数：领圈交点的符号正是边界交数符号，因为 $V$ 的定向在边界由外向法向再接 $\gamma$ 的方向给出，使二链 $P$ 的两个切向量越过外法向时无符号改变。从而取模整数得到

$$
 \boxed{\lambda_Y([u],[v])=-u^TQ^{-1}v\pmod{\mathbb Z}.}
 \tag{55.5}
$$

这一符号使用边界外法向在前，反转定向则反号。若将 $u$ 改成 $u+Qz$，表达式的改变是 $-z^Tv$，为整数，所以确实定义于商群。非退化性也可完全由矩阵证明：若它对所有整数 $v$ 为零，则 $Q^{-1}u$ 的每个坐标均为整数，故 $u$ 属于 $Q\mathbb Z^n$。

## 55.5 两个交数格实例

若 $Q=(p)$，$p>0$，边界挠群为 $\mathbb Z/p\mathbb Z$，其特定生成元的配对为 $-1/p$，与第五十四章斜率 $q=1$ 的读数兼容。

若

$$
 Q=\begin{pmatrix}2&-1\\-1&3\end{pmatrix},\qquad
 Q^{-1}=\frac15\begin{pmatrix}3&1\\1&2\end{pmatrix},
$$

则行列式为五，商群为 $\mathbb Z/5\mathbb Z$。关系 $2u_1-u_2=0$、$-u_1+3u_2=0$ 说明 $u_1$ 为生成元，且 $u_2=2u_1$。其 $u_1$ 自链接为 $-3/5$，$u_2$ 为 $-2/5$，因为 $4(-3/5)\equiv-2/5\bmod\mathbb Z$。因此与第一种 $Q=(5)$ 比较，两者虽然挠群阶相同，但因模五单位平方只有 $1,4$，$3$ 不在 $\pm1$ 的平方类中；如果这些矩阵分别作为满足假设的四维填充的实际交数矩阵，两个边界就不能无定向同胚。

本章矩阵公式针对给定的四维填充，并未声称任意呈示矩阵都直接产生某个纽结覆盖。下一章会选择四维有理同调球填充，利用同一个配对建立与整群阶数更精细的切片障碍。

## 习题

<div data-mb-exercise="ch55-ex01">

**练习 55.1。** 对 $H_1(Y)=\mathbb Z\oplus\mathbb Z/4$，描述 $H^1(Y;\mathbb Q/\mathbb Z)$ 与 $\operatorname{im}H^1(Y;\mathbb Q)$，计算其商群。

</div>

<div data-mb-exercise="ch55-ex02">

**练习 55.2。** 设 $Q=\operatorname{diag}(3,5)$，计算边界挠群阶和两个分量上的链接型，自链接 $\lambda((1,1),(1,1))$ 为何？

</div>

<div data-mb-exercise="ch55-ex03">

**练习 55.3。** 对 55.5 节的二阶矩阵，验证 $u_1,u_2$ 生成关系及其交叉链接读数与 $u_2=2u_1$ 一致。

</div>

<div data-mb-exercise="ch55-ex04">

**练习 55.4。** 若整数非奇异对称矩阵 $Q$ 的呈示群上某个 $[u]$ 与所有 $[v]$ 的 (55.5) 配对都为零，直接用矩阵证明 $[u]=0$。

</div>

<div data-mb-exercise="ch55-ex05">

**练习 55.5。** 若 $P$ 是整数幺模矩阵，$Q'=P^TQP$，证明两者呈示群上的负逆矩阵链接型同构，明确写出群同构的矩阵表达。

</div>

[查看本章题解](SOLUTIONS.md#第五十五章)
