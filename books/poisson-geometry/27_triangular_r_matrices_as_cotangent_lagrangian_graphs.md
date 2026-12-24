# 第二十七章　三角 r 矩阵为何恰好给余切代数中的拉格朗日图

第二十五章已经区分了两类条件：固定双向量 $r$ 给出的群上张量 $r^L-r^R$，只需要 Schouten 自括号共轭不变就可以满足 Jacobi；而三角型要求更强的 $[r,r]=0$。上一章从 Lie 双代数构造带不变对称配对的双 Lie 代数。现在把原 Lie 代数嵌入最简单的余切半直积，可以看到三角条件具有一个精确的几何意义：由 $r$ 将对偶分量倾斜得到的各向同性图，是不是新的互补 Lie 子代数。

## 27.1 余切 Lie 代数及图子空间

设 $\mathfrak g$ 是实有限维 Lie 代数，取零余循环对应的 Drinfeld 双

$$
\mathfrak d_0=\mathfrak g\ltimes\mathfrak g^*,
$$

其中 $\mathfrak g^*$ 作为阿贝尔 Lie 代数，而 $\mathfrak g$ 通过余伴随作用作用于它。沿上一章的约定，括号与自然对称配对为

$$
\begin{aligned}
[X+\alpha,Y+\beta]_0&=[X,Y]
+\operatorname{ad}_X^*\beta-\operatorname{ad}_Y^*\alpha,\\
B(X+\alpha,Y+\beta)&=\beta(X)+\alpha(Y).
\end{aligned}
$$

由上一章定理，此括号满足 Jacobi，配对非退化且不变。

给固定双向量 $r\in\bigwedge^2\mathfrak g$，定义映射 $R:\mathfrak g^*\to\mathfrak g$，规定

$$
\beta(R\alpha)=r(\alpha,\beta).
$$

由于双向量反对称，满足 $\beta(R\alpha)=-\alpha(R\beta)$。考虑其图

$$
L_r=\{R\alpha+\alpha:\alpha\in\mathfrak g^*\}\subset\mathfrak d_0.
$$

一个维数为 $\dim\mathfrak g$ 且相对于 $B$ 各向同性的子空间称为 Lagrangian 子空间（此处为分裂符号对称形式下的极大各向同性）。这个图首先具有纯线性代数的完全刻画。

**命题 27.1（互补的 Lagrangian 图）。** $L_r$ 总是 Lagrangian 子空间，且 $\mathfrak d_0=\mathfrak g\oplus L_r$。反过来，每个与 $\mathfrak g$ 互补的 Lagrangian 子空间都唯一写成这种图。

**证明。** 配对在图上为

$$
B(R\alpha+\alpha,R\beta+\beta)
=\beta(R\alpha)+\alpha(R\beta)=0.
$$

投影到 $\mathfrak g^*$ 将图线性同构到该分量，所以图具有一半维数，又与 $\mathfrak g$ 交为零，两者直和就是整个 $\mathfrak d_0$。一个各向同性子空间 $L$ 总包含于自己的正交补；非退化配对给 $\dim L^\perp=\dim\mathfrak d_0-\dim L$，半维数时必相等，故图是极大各向同性。

反过来，若 $L$ 为与 $\mathfrak g$ 互补的 Lagrangian 子空间，投影到 $\mathfrak g^*$ 无核且同维，因此可逆。由其逆映射的原分量定义唯一线性映射 $R$，使 $L$ 成为 $R$ 的图。其各向同性意味着 $\beta(R\alpha)+\alpha(R\beta)=0$，所以 $(\alpha,\beta)\mapsto\beta(R\alpha)$ 是反对称双线性形式；有限维自然对偶将它唯一识别为 $\mathfrak g$ 的一个双向量 $r$。这给所求对应。$\square$

注意：命题27.1 只涉及向量空间和对称配对，任何 $r$ 都成立；还没有说图在 Lie 括号下封闭。

## 27.2 混合括号的残差与三角方程

对任意 $\alpha,\beta\in\mathfrak g^*$，直接按余切括号计算两个图向量的括号，

$$
[R\alpha+\alpha,R\beta+\beta]_0
=[R\alpha,R\beta]+\operatorname{ad}_{R\alpha}^*\beta
-\operatorname{ad}_{R\beta}^*\alpha.
$$

记

$$
[\alpha,\beta]_r=
\operatorname{ad}_{R\alpha}^*\beta-\operatorname{ad}_{R\beta}^*\alpha.
$$

要让刚才的括号仍在图内，原分量必须恰等于 $R$ 作用于其对偶分量。

**定理 27.2（Lagrangian 图的 Lie 子代数判据）。** 对任意 $r$，以下条件等价：

1. $L_r$ 是 $\mathfrak d_0$ 的 Lie 子代数；
2. 对全部 $\alpha,\beta\in\mathfrak g^*$，有 $[R\alpha,R\beta]=R[\alpha,\beta]_r$；
3. $[r,r]=0$，即三角方程成立。

**证明。** 第一与第二条件的等价由上述两个图向量的括号及图的唯一定义直接得到。为了连接第三条件，取任意 $\gamma\in\mathfrak g^*$，写 $U=R\alpha$、$V=R\beta$、$W=R\gamma$。由反对称映射的定义，

$$
\begin{aligned}
\gamma([U,V]-R[\alpha,\beta]_r)
&=\gamma([U,V])+[\alpha,\beta]_r(W)\\
&=\gamma([U,V])+\alpha([V,W])+\beta([W,U]).
\end{aligned}
$$

最后一式用了对偶括号的显式定义及两种余伴随的符号。

现在证明这个循环和恰为 $\frac12[r,r](\alpha,\beta,\gamma)$，采用第二十五章相同的 Schouten 约定。取原 Lie 代数的一组基 $e_1,\ldots,e_d$，写

$$
r=\frac12\sum_{i,j}r^{ij}e_i\wedge e_j,\qquad
r^{ij}=-r^{ji}.
$$

则 $R\alpha=\sum_{i,j}\alpha(e_i)r^{ij}e_j$。用第二十五章的分解双向量 Schouten 括号公式展开 $[r,r]$。四个类型的项，在交换反对称系数的两个指标后完全相同，故两次 $1/2$ 的系数与四项相消，得到

$$
[r,r]=\sum_{i,j,k,l}r^{ij}r^{kl}[e_i,e_k]\wedge e_j\wedge e_l .
$$

把它同 $\alpha\wedge\beta\wedge\gamma$ 配对，展开外积的六个排列。这六项可两两合并成三对：交换 $(i,j)$ 与 $(k,l)$ 会让普通括号与剩余外积各取一次反号，故每对相同。对其中由 $\alpha$ 读取括号的正向项，

$$
\sum_{i,j,k,l}r^{ij}r^{kl}\alpha([e_i,e_k])
\beta(e_j)\gamma(e_l)=\alpha([V,W]),
$$

因为 $\sum_{i,j}r^{ij}\beta(e_j)e_i=-R\beta=-V$，对 $\gamma$ 类似，两负号相消。另两项只是变量循环，故六项之和等于

$$
2\big(\alpha([V,W])+\beta([W,U])+\gamma([U,V])\big).
$$

结合开头的残差式，得到

$$
\gamma([R\alpha,R\beta]-R[\alpha,\beta]_r)
=\tfrac12[r,r](\alpha,\beta,\gamma).
$$

因此若 $[r,r]=0$，所有残差与 $\gamma$ 的配对均为零，残差本身为零；反之，若所有残差为零，则三向量的配对恒零，故 $[r,r]=0$。这完成三个条件的等价证明。$\square$

## 27.3 三角条件下得到的对偶 Lie 括号

如果 $r$ 为三角型，定理27.2 说明 $(\mathfrak d_0,\mathfrak g,L_r)$ 为一个新的 Manin 三元组。上一章从 Manin 三元组恢复 Lie 双代数的构造，此时给出 $\mathfrak g^*$ 上的括号正是 $[\alpha,\beta]_r$：图投影到其对偶分量是同构，且由图闭合公式可知它保持括号。于是 $[\cdot,\cdot]_r$ 自动满足 Jacobi，不需要另做三重括号的逐项展开。

它所对偶的余循环是什么？对原向量 $X$，直接应用余伴随定义，

$$
[\alpha,\beta]_r(X)
=\beta([X,R\alpha])-\alpha([X,R\beta]).
$$

另一方面，按照伴随作用在外积上的导子法则和上一章的外积配对恒等式，

$$
\begin{aligned}
(\operatorname{ad}_Xr)(\alpha,\beta)
&=-r(\operatorname{ad}_X^*\alpha,\beta)
-r(\alpha,\operatorname{ad}_X^*\beta)\\
&=-\alpha([X,R\beta])+\beta([X,R\alpha]).
\end{aligned}
$$

故两式完全一致。这证明新的 Lie 双代数余循环为 $\delta_r(X)=\operatorname{ad}_X r$，恰和第二十五章的余边界构造一致。在三角型下，$R:\mathfrak g^*\to\mathfrak g$ 还是 Lie 代数同态，因为定理27.2 第二个条件正是同态等式。

为了区分不同的结构，原余切双 $\mathfrak d_0$ 在这里没有改变 Lie 括号；改变的是其中作为对偶分量的互补子代数，从平坦的 $\mathfrak g^*$ 换成图子代数 $L_r$。相同的双 Lie 代数可以拥有不同的 Manin 三元组拆分，恢复出的余循环也随拆分改变。

## 27.4 两个低维例子：图闭合与图不闭合

先在仿射 Lie 代数 $[H,E]=E$ 取 $r=H\wedge E$。对偶基为 $h,e$，有 $Rh=E$、$Re=-H$。图由 $E+h$、$-H+e$ 张成。根据余切半直积公式，

$$
[E+h,-H+e]_0=E+h.
$$

因为原分量 $[E,-H]=E$，对偶分量 $\operatorname{ad}_E^*e-\operatorname{ad}_{-H}^*h=h$，故其确在图内。对应的对偶括号为 $[h,e]_r=h$，余循环为 $\delta_r(H)=H\wedge E$、$\delta_r(E)=0$，与第二十四章的二维例子相符。

接着在 $\mathfrak{sl}_2$ 上用第二十五章的基 $H,E,F$ 和 $r=E\wedge F$。若对偶基为 $h,e,f$，则 $Re=F$、$Rf=-E$。图中的两个向量为 $F+e$、$-E+f$。它们的原分量括号是 $[F,-E]=H$。而 $\operatorname{ad}_F^*f-\operatorname{ad}_{-E}^*e=0$：两个余向量在 $H$ 上都取值 $-2$，在 $E,F$ 上都取值零。因此

$$
[F+e,-E+f]_0=H+0.
$$

这个非零纯原分量不可能属于与 $\mathfrak g$ 互补的图，故 $L_r$ 不是 Lie 子代数。这与第二十五章的 $[r,r]=2H\wedge E\wedge F\ne0$ 一致。

然而，同一个 $r=E\wedge F$ 的群上张量 $r^L-r^R$ 在 $SL_2(\mathbb R)$ 仍是 Poisson 张量，因为其 Schouten 自括号伴随不变。因此必须保留三种不同判断：伴随不变的修正三角条件、普通三角条件、余切半直积内的 Lagrangian 图闭合。后两种等价，第一种一般更弱；它不要求余切半直积内的这个简单图必须闭合。

## 习题

<div data-mb-exercise="ch27-ex01">

当 $\mathfrak g$ 是阿贝尔 Lie 代数，证明任意 $r$ 都给互补 Lagrangian 图 Lie 子代数，并确定恢复的余循环。

</div>

<div data-mb-exercise="ch27-ex02">

设 $U,V$ 为两个线性无关的原 Lie 代数向量，$r=U\wedge V$。证明其图为 Lie 子代数当且仅当 $\operatorname{span}\{U,V\}$ 自身为 Lie 子代数。

</div>

<div data-mb-exercise="ch27-ex03">

在三维 Heisenberg Lie 代数 $[X,Y]=Z$（$Z$ 中心）中，分别对 $r_1=X\wedge Z$ 与 $r_2=X\wedge Y$ 检查三角条件和图闭合性。对不闭合的情况找出一对图向量的括号反例。

</div>

<div data-mb-exercise="ch27-ex04">

正文仿射代数中改取 $r=cH\wedge E$，其中 $c\ne0$。写出 $R$、图的两个基向量和对偶括号，验证 $R$ 保持新对偶括号。

</div>

<div data-mb-exercise="ch27-ex05">

给任意 $r$ 定义线性变换 $T_r(X+\alpha)=X+R\alpha+\alpha$。证明它保持对称配对并把 $\mathfrak g^*$ 送到 $L_r$；再说明即使 $r$ 三角，这一线性变换也未必保持原半直积 Lie 括号，给出仿射代数反例。

</div>

[查看习题解答](SOLUTIONS.md#第二十七章)
