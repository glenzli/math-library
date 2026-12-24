# 第二十八章　射影空间的对角线，为什么会给出整数对偶基

在两个射影空间的乘积里，怎样用一个方程组表达「两条线其实相同」？只要把第一条线送入第二条线的商空间：像变成零，恰好说明两条线相同。把这个判别式写成向量丛截面，就能用外幂描述对角线。外幂的同一组系数，又恰好把[上一章](27_projective_fixed_point_euler_character_and_perfect_pairing.md)的三角配对矩阵变成严格的整数对偶基。

## 28.1 两条线相等的条件是一个正则零点

沿用 $T$ 为紧环面、$R=R(T)$ 为整数表示环。令 $V=\bigoplus_{i=0}^n\mathbb C_{w_i}$，其中 $n\ge1$，$w_i$ 两两不同。记 $X=\mathbb P(V)$，取的是复直线，$L=\mathcal O(-1)$ 是重言线，$Q=(X\times V)/L$ 是秩 $n$ 的商丛。若谈代数层，使用同一组权的复代数环面作用。令 $p_1,p_2:X\times X\to X$ 为投影，定义 $L_1=p_1^*L$、$Q_2=p_2^*Q$。组合
$$
L_1\longrightarrow (X\times X)\times V\longrightarrow Q_2
$$
给出 $E=L_1^\vee\otimes Q_2$ 的等变截面 $s$。在 $(\ell_1,\ell_2)$ 处，它为零当且仅当 $\ell_1\subseteq\ell_2$，即 $\ell_1=\ell_2$，所以零点集是对角线 $\Delta$。

在 $\Delta$ 附近取同一仿射图，把 $V$ 写为 $\mathbb C e_0\oplus W$，两条线分别用 $e_0+x,e_0+y$ 生成，其中 $x,y\in W$。通过
$$
a e_0+w\longmapsto w-ay
$$
把第二条线的商认作 $W$，截面 $s$ 就写成 $x-y$。因此它的 $n$ 个分量不是偶然在同一点为零：换成坐标 $(x-y,y)$ 后，它们就是前 $n$ 个坐标函数，依次模去前面的函数，下一分量仍不是零因子。

**命题 28.1（对角线的 Koszul 交错和）。** 在 $X\times X$ 上，$s$ 的对偶外幂 Koszul 复形是 $\mathcal O_\Delta$ 的局部自由解消。其向量丛交错和在 $K_T^0(X\times X)$ 定义一个类
$$
D_\Delta=\sum_{j=0}^n(-1)^j\, L^j\boxtimes[\bigwedge\nolimits^j Q^\vee].
\tag{28.1}
$$
这里 $\boxtimes$ 表示两投影拉回后作张量；$\mathcal O_\Delta$ 本身不是 $X\times X$ 上的向量丛。

**证明。** Koszul 复形用截面 $s$ 作用在 $\bigwedge^\bullet E^\vee$ 上作内乘微分。对角线附近，在上述仿射图上是 $n$ 个差坐标的 Koszul 复形。一个非零因子对应两项复形，其唯一零次同调是模去该因子；每加一个坐标，复形可看成在此前复形上取乘该坐标的映射锥。其长正合列只会留下零次商，因为新坐标在此前的零次商上仍单射。归纳后，唯一零次同调正是坐标环模去所有差坐标，即 $\mathcal O_\Delta$。对角线之外局部有某个截面分量可逆，其两项复形可缩；相应的 Koszul 复形全正合。因此得到所述解消。每一项 $\bigwedge^j E^\vee$ 等于 $L_1^j\otimes\bigwedge^j Q_2^\vee$，交错和即（28.1）。

## 28.2 外幂公式恰解出对偶基

记 $\mathcal K=K_T^0(X)$，以 $L^i$ 表示相应的 K 类，沿用上一章的整 Euler 读数 $\mathcal E:\mathcal K\to R$。令 $\alpha_i=w_i^{-1}$，并用 $e_j(\alpha)$、$h_j(\alpha)$ 分别表示基本对称多项式与完全齐次对称多项式。所有这两类多项式的零次项都取一，负次数项取零。由对偶重言序列
$$
0\longrightarrow Q^\vee\longrightarrow X\times V^\vee\longrightarrow L^\vee\longrightarrow0
$$
和短正合列的外幂乘法（见[第十八章](18_splitting_principle_and_integral_adams_operations.md)），得到
$$
[\bigwedge\nolimits^j Q^\vee]
=\sum_{r=0}^j(-1)^r e_{j-r}(\alpha)L^{-r}.
\tag{28.2}
$$
这是在形式变量中将 $\prod_i(1+\alpha_i t)$ 除以 $1+L^{-1}t$ 后读第 $j$ 项；后者常数项为一，所以不需要在 $R$ 中除以任何权差。

**定理 28.2（对偶基的整公式）。** 对 $0\le j\le n$，令 $D_j=(-1)^j[\bigwedge^j Q^\vee]$。则
$$
\mathcal E(L^i D_j)=\delta_{ij}\quad(0\le i,j\le n),\qquad
a=\sum_{j=0}^n L^j\mathcal E(a D_j)\quad(a\in\mathcal K).
\tag{28.3}
$$

**证明。** 将（28.2）乘 $L^i$。在 $r<i$ 的项中，$1\le i-r\le n$，故 $\mathcal E(L^{i-r})=0$。若 $i>j$，因此全部为零；若 $i=j$，仅 $r=j$ 的项给 $(-1)^j$。若 $i<j$，余下各项用 $\mathcal E(L^{i-r})=h_{r-i}(\alpha)$，得到
$$
\mathcal E(L^i[\bigwedge\nolimits^j Q^\vee])
=(-1)^i\sum_{r'=0}^{j-i}(-1)^{r'}e_{j-i-r'}(\alpha)h_{r'}(\alpha).
$$
这份和等于 $\prod_i(1+\alpha_i t)\prod_i(1+\alpha_i t)^{-1}=1$ 的第 $j-i>0$ 次系数，所以为零。当 $i=j$ 的非零值再乘 $(-1)^j$ 即为一，证明第一个式子。$1,L,\ldots,L^n$ 是 $\mathcal K$ 的整基；将任一类先按这组基展开，再取 $\mathcal E(a D_j)$，即可逐个取出其系数，得第二式。

由此（28.1）可看成 $\sum_j L^j\boxtimes D_j$。与第二坐标做 Euler 配对时，它把类原样还给第一坐标。这个断言在给定射影空间的整数 K 环内经（28.3）直接验证，不是对任意紧复流形的解析推出作一种新定义。

## 28.3 非对角固定点处为什么自动为零

对坐标固定点 $(P_i,P_j)$，$L_1$ 的权为 $w_i$，$Q_2^\vee$ 的权为 $w_s^{-1}$（$s\ne j$），故
$$
D_\Delta|_{(P_i,P_j)}
=\prod_{s\ne j}(1-w_i/w_s)
=\begin{cases}
0,&i\ne j,\\
E_i,&i=j,
\end{cases}
\tag{28.4}
$$
其中 $E_i=\lambda_{-1}(T_{P_i}^*X)$。当 $i\ne j$，乘积中出现 $s=i$ 的零因子；这和截面在该点非零、Koszul 纤维复形可缩完全一致。当 $i=j$，该式沿对角线读出的正是余切方向的 Euler 类，因为 $T_X\simeq\operatorname{Hom}(L,Q)$。

将（28.4）与上一章的固定点读数配合，也可立即核对（28.3）的再现现象：第一坐标固定在 $P_i$ 时，第二坐标的全部分式只剩 $j=i$ 一项，$E_i$ 与分母相消，读出原来的 $a(w_i)$。但整数对偶基的证明没有用这些逐点除法。忘去群作用、所有权送到一之后，局部分式不能逐个代入，对角线式和整配对仍成立。

## 习题

<div data-mb-exercise="ch28-ex01">

在 $n=1$ 时设权为 $w_0,w_1$。由行列式关系写出 $Q^\vee$，求对角线类的两个外积项；再用 $K$ 环的二次关系直接核对 $\mathcal E(LD_1)=1$。

</div>

<div data-mb-exercise="ch28-ex02">

在 $n=2$ 用 $e_1,e_2$ 表示 $V^\vee$ 的权的基本对称函数，明确写出 $D_2$；逐项用 Euler 读数核对 $\mathcal E(D_2)$、$\mathcal E(LD_2)$、$\mathcal E(L^2D_2)$。

</div>

<div data-mb-exercise="ch28-ex03">

当 $i\ne j$ 时，不用计算权的乘积，以 Koszul 复形的纤维内乘微分说明 $D_\Delta|_{(P_i,P_j)}=0$。构造一个具体同伦将这个纤维复形收缩。

</div>

<div data-mb-exercise="ch28-ex04">

在普通的 $\mathbb{CP}^2$ 上忘去等变结构，分别用重言序列和行列式写出 $D_1$、$D_2$；验证 $D_2=L$ 确与（28.2）的普通版本相容。

</div>

<div data-mb-exercise="ch28-ex05">

将 $\mathbb{CP}^1\times\mathbb{CP}^1$ 的普通对角线类拉回对角线，并在基 $1,1-L$ 中表示。计算这个类的普通 Euler 读数。

</div>
