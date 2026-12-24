# 第二十九章　一个 Euler 多项式，怎样读回射影空间的整数 K 类

在 $\mathbb{CP}^2$ 里，秩二的商丛 $Q$ 与一条正次数线丛 $L^{-1}$ 都给出 Euler 数三。若把它们各自扭上多次 $\mathcal O(1)$，两列读数就会分开。射影空间中这列数不必一直算下去：有限差分可以从少数几个位置直接找出 K 类的整数系数，且不需要在 $\mathbb Q$ 上解一个 Vandermonde 方程。

## 29.1 一道超平面使次数降一

对普通射影空间 $X=\mathbb{CP}^n$（$n\ge1$），设 $L=\mathcal O(-1)$，$\eta=1-L$。由[第十六章](16_projective_space_and_integral_k_ring.md)，$K^0(X)=\mathbb Z[\eta]/(\eta^{n+1})$。记 $\mathcal E$ 为[第二十七章](27_projective_fixed_point_euler_character_and_perfect_pairing.md)忘掉等变权后的整 Euler 读数。对任意 K 类 $a$，定义整数序列
$$
P_a(k)=\mathcal E(a L^{-k}),\qquad k\in\mathbb Z .
\tag{29.1}
$$
在线丛上这就是全纯层上同调的交错维数；对这里的全局 K 类使用已构造的线性读数，不需要预先证明一个一般流形上的解析指标等式。

用多项式约定
$$
B_m(k)=\binom{k+m}{m},\qquad
\binom{x}{m}=\frac{x(x-1)\cdots(x-m+1)}{m!}
$$
（$m\ge0$，$m=0$ 为空积），并约定 $B_m=0$ 若 $m<0$。由[第二十六章](26_equivariant_projective_line_bundle_cech_cohomology.md)的线丛同调，$P_1(k)=B_n(k)$ 对所有整数 $k$ 成立：在 $k\ge0$ 时数次数 $k$ 的齐次单项式；当 $-n\le k<0$ 时为零；当 $k\le-n-1$ 时，用
$\binom{k+n}{n}=(-1)^n\binom{-k-1}{n}$ 与顶次上同调核对。这个多项式约定不能换成「凡是负上标都取零」。

取后向差分 $\nabla P(k)=P(k)-P(k-1)$。因为 $\eta=1-L$，用持定同一个扭转变量得到
$$
P_{\eta a}(k)=P_a(k)-P_a(k-1)=\nabla P_a(k).
\tag{29.2}
$$
而 Pascal 恒等式给 $\nabla B_m=B_{m-1}$。这在整个多项式环上成立：可先在所有足够大的整数处由普通二项式恒等式得到，再以多项式唯一性延伸。于是
$$
P_{\eta^j}(k)=B_{n-j}(k)\qquad(0\le j\le n).
\tag{29.3}
$$

这里的降次也有几何含义。选 $j$ 条独立线性方程，其交集是 $\mathbb{CP}^{n-j}\subset X$。在交集附近，独立方程可作为法向仿射坐标；仿照[上一章](28_projective_diagonal_koszul_and_euler_dual_bases.md)的正则 Koszul 论证，其结构层有局部自由解消，向量丛交错和为 $\sum_{r=0}^j(-1)^r\binom{j}{r}L^r=(1-L)^j$。故用差分读到的正是低一维射影线性截面逐次切出的读数；对 $j=0$ 就是原来的 $X$。

## 29.2 在负一下手，一次差分找一项

记 $\operatorname{Int}_{\le n}(\mathbb Z)$ 为次数至多 $n$ 且在每个整数点取整数值的有理系数多项式组成的加法群，零多项式也包含在内。

**定理 29.1（Euler 读数的整数反演）。** $a\mapsto P_a$ 给出加法群同构
$$
K^0(\mathbb{CP}^n)\ \cong\ \operatorname{Int}_{\le n}(\mathbb Z).
\tag{29.4}
$$
若 $a=\sum_{j=0}^n c_j\eta^j$，则
$$
c_j=(\nabla^{n-j}P_a)(-1).
\tag{29.5}
$$
特别地，只须知道 $P_a(-1),P_a(-2),\ldots,P_a(-n-1)$ 就足够恢复全部整数系数。

**证明。** $B_0,\ldots,B_n$ 的次数依次为 $0,\ldots,n$，最高系数分别为 $1/m!$，故它们是次数至多 $n$ 的有理多项式基。对 $r,m\ge0$，差分恒等式给
$$
(\nabla^r B_m)(-1)=
\begin{cases}
1,&m=r,\\
0,&m\ne r.
\end{cases}
\tag{29.6}
$$
确切地，若 $r>m$，差分因次数下降而为零；若 $r=m$，结果是 $B_0=1$；若 $r<m$，则 $B_{m-r}(-1)=\binom{m-r-1}{m-r}=0$。每个 $B_m$ 在非负整数处取整数值；负整数处也因 $\binom{-a}{m}=(-1)^m\binom{a+m-1}{m}$（$a\ge1$）而取整数值。反过来，若 $P$ 在整数点取整数值，其在 $B_m$ 基的系数由（29.6）算为 $\nabla^mP(-1)$，是整数值的有限整线性组合。因此 $B_0,\ldots,B_n$ 也是 $\operatorname{Int}_{\le n}(\mathbb Z)$ 的整数基。再用（29.3），$a$ 的 $\eta$ 基逐项映到 $B$ 基的逆序，得（29.4）与（29.5）。第 $r$ 次后向差分在 $-1$ 处只用从 $-1$ 到 $-1-r$ 的整数点，故给出最后的取值范围。

例如在 $\mathbb{CP}^2$ 上，若三个读数从 $-1$ 开始为 $1,3,6$，零、一、二次差分分别为 $1,-2,1$。因此 $a=\eta^2-2\eta+1=L^2$。用这组值反演并不要求事先猜到它是一条线丛的类。

## 29.3 多项式能恢复类，但不能把虚类变成真丛

由于 $\eta$ 的秩为零，$a$ 的秩恰是 $c_0$；由（29.3），$n!\,[k^n]P_a(k)=c_0$。秩为零时，$P_a$ 必少掉最高次数，但不一定恒零。这个例子解释了为何不能把单个整数 $\mathcal E(a)$ 当作完整读数。若普通射影面上 $Q$ 为秩二商丛，由重言序列 $[Q]=3-L=2+\eta$，而 $L^{-1}=1+\eta+\eta^2$。两者在 $k=0$ 的读数同为三，却有
$$
P_Q=2B_2+B_1,\qquad P_{L^{-1}}=B_2+B_1+B_0,
$$
首项系数不同，因而不是同一个 K 类。

整数值多项式的完整范围只对应虚向量丛。比如在 $n\ge2$ 时取 $a=1+\eta^2$。它的秩为一，行列式为平凡线丛：把 $\eta^2$ 展开为 $1-2L+L^2$，按虚类的行列式公式，两个 $L^{-1}$ 和 $L^2$ 正好抵消。若 $a$ 由一个实际秩一向量丛表示，该丛就是它自己的行列式，因此必是平凡线丛，K 类应为一；这与 $\eta^2$ 是非零基元矛盾。故（29.4）既不宣称任意多项式来自实际向量丛，也不声称相同 K 类的实际丛必须同构。

## 习题

<div data-mb-exercise="ch29-ex01">

在 $\mathbb{CP}^2$ 上某类 $a$ 的 $P_a(-1),P_a(-2),P_a(-3)$ 分别为 $4,1,0$。求 $\eta$ 基系数，并把 $P_a(k)$ 写成 $B_0,B_1,B_2$ 的线性组合。

</div>

<div data-mb-exercise="ch29-ex02">

在 $\mathbb{CP}^3$ 里，分别计算 $\eta^2,\eta^3$ 的 Euler 多项式和秩。用线性截面的 Koszul 描述解释两个不同次数的答案。

</div>

<div data-mb-exercise="ch29-ex03">

在 $\mathbb{CP}^2$ 比较商丛 $Q$ 与 $L^{-1}$。找出 $k=1$ 时的读数，并说明一般只知道 $k=0$ 的 Euler 数不能求秩。

</div>

<div data-mb-exercise="ch29-ex04">

对 $n\ge2$ 取整数 $r$，考虑 $1+r\eta^2$。证明这个类由一个实际秩一向量丛表示的充要条件是 $r=0$，并写出它的 Euler 多项式。

</div>

<div data-mb-exercise="ch29-ex05">

已知 $\mathbb{CP}^2$ 上某类的 Euler 多项式为 $\binom{k+4}{2}$。只用 $k=-1,-2,-3$ 的值恢复其整数 K 类，然后在线丛读数公式上再次验算。

</div>
