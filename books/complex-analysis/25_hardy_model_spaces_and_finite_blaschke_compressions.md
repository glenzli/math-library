# 第二十五章　模型空间与有限 Blaschke 压缩移位

若把所有在原点消去三阶的函数从 $H^2$ 中删去，留下的只是常数项、一次项和二次项，乘 $z$ 会把最后一项推到删去的部分。若删去的不是原点三阶零，而是若干不同位置、甚至带重数的零，留下的空间就不再由几个单项式直接给出。上一章的 $\theta H^2$ 恰好提供这种删去操作的一般形式。本章先用一个再生核记录剩余空间如何读取点值，再证明当 $\theta$ 是有限 Blaschke 积时，逐个零点可给出正交基，零点重数也能直接从压缩后的移位矩阵读出。

## 25.1　不变空间的正交补和投影过的点值

对内函数 $\theta$，定义**模型空间** $K_\theta=H^2\ominus\theta H^2$，令 $P_\theta$ 为到 $K_\theta$ 的正交投影。定义压缩移位 $T_\theta=P_\theta S|_{K_\theta}$。注意 $K_\theta$ 一般不对 $S$ 不变，所以不能把这里的压缩替换为不加投影的限制。因为 $\theta H^2$ 对 $S$ 不变，若 $g\in K_\theta$、$h\in\theta H^2$，则 $\langle S^*g,h\rangle=\langle g,Sh\rangle=0$。于是 $K_\theta$ 对 $S^*$ 不变，并且
$$
T_\theta^*=S^*|_{K_\theta},\qquad S^*f(z)=\frac{f(z)-f(0)}{z}.
$$
后一式中的商在原点取全纯延拓的值。反过来，每个真闭 $S^*$ 不变子空间的正交补都是非零闭 $S$ 不变子空间，所以由[上一章的 Beurling 定理](24_beurling_invariant_subspaces_and_cyclic_outer_functions.md)，这个真子空间是某个 $K_\theta$。整个 $H^2$ 是另外一个 $S^*$ 不变子空间，不是非零内函数的模型空间。

**命题 25.1（模型空间的再生核）。** 对 $w\in\mathbb D$，在内积对第一变量线性的约定下，记 $k_w(z)=(1-\bar w z)^{-1}$。则对 $g\in K_\theta$ 有 $\langle g,k_w^\theta\rangle=g(w)$，其中
$$
k_w^\theta(z)=\frac{1-\overline{\theta(w)}\theta(z)}{1-\bar w z},\qquad
\|k_w^\theta\|_2^2=\frac{1-|\theta(w)|^2}{1-|w|^2}.
$$

**证明。** 展开 $k_w$ 的几何级数得 $\langle f,k_w\rangle=f(w)$。若 $M_\theta$ 为乘 $\theta$ 的等距算子，则 $M_\theta M_\theta^*$ 是到 $\theta H^2$ 的正交投影，且 $M_\theta^*k_w=\overline{\theta(w)}k_w$：对任意 $f$ 取内积，两侧皆给出 $\theta(w)f(w)$。所以 $P_\theta k_w=k_w-M_\theta M_\theta^*k_w$ 是显示的 $k_w^\theta$。因为 $g$ 已在 $K_\theta$，投影不改变其与 $k_w$ 的内积；令 $g=k_w^\theta$ 即得范数公式。$\square$

例如当 $\theta(w)=0$ 时，原来的 $k_w$ 已经落在模型空间中；这正是因为删去的每个函数在 $w$ 的值都是零。若 $\theta$ 为模一常数，公式给出零核和零空间。

## 25.2　把乘积拆成可以计算的正交方向

**命题 25.2（乘积与正交基）。** 对任意内函数 $\theta,\phi$，
$$
K_{\theta\phi}=K_\theta\oplus\theta K_\phi.
$$
特别地，设 $B=b_{a_1}\cdots b_{a_N}$ 是有限 Blaschke 积，其中 $a_j\in\mathbb D$ 可重复，$b_0(z)=z$，非零 $a$ 用[第十九章的规范](19_blaschke_products_and_bounded_zero_sets.md)。那么 $\dim K_B=N$，一组正交规范基为
$$
e_j(z)=\left(\prod_{\ell<j} b_{a_\ell}(z)\right)
       \frac{\sqrt{1-|a_j|^2}}{1-\overline{a_j}z},\qquad 1\le j\le N.
$$
额外乘在 $B$ 上的常数相位不改变空间。

**证明。** 用 $H^2=K_\theta\oplus\theta H^2$，将 $H^2=K_\phi\oplus\phi H^2$ 经乘 $\theta$ 的等距算子送入右半部分，得 $H^2=K_\theta\oplus\theta K_\phi\oplus\theta\phi H^2$，是所需的拆分。对于单个因子，先证 $b_aH^2=\{f\in H^2:f(a)=0\}$。正向由 $b_a(a)=0$ 得。反向若 $f(a)=0$，则 $q=f/b_a$ 的可去点在 $a$，可补成全纯函数；对固定 $|a|<r_0<1$，当 $r\ge r_0$ 时圆周 $|z|=r$ 上有 $|b_a(z)|\ge(r_0-|a|)/2$，因为分子模至少是 $r_0-|a|$，分母模至多为二。对 $a=0$ 直接用 $|z|=r$。故 $q$ 的径向平方均值在 $r\ge r_0$ 上由 $f$ 的 $H^2$ 范数一致控制，小半径上的均值由全纯函数在闭盘 $|z|\le r_0$ 有界控制。由定义 $q\in H^2$。这个点值零子空间的正交补为 $\mathbb Ck_a$；将 $k_a$ 单位化，再逐因子迭代拆分，得到给出的基。$\square$

基依赖零点排列顺序，维数不依赖。以 $B=z\,b_a$ 为例，先取 $1$，再在正交的 $zH^2$ 部分取 $zk_a/\|k_a\|_2$；若交换两个因子，通常得到另一组基。相比之下，本空间里每个点能否读到、每个零点的重数是多少，是不依赖选基的事实。

## 25.3　零点重数怎样变成 Jordan 链

**定理 25.3（有限压缩移位的块）。** 设 $B$ 是次数 $N\ge1$ 的有限 Blaschke 积，互异零点为 $a$，重数记 $m_a$。则对每个 $a$，$T_B^*$ 有且只有一个特征值为 $\bar a$ 的 Jordan 块，大小是 $m_a$。因此 $T_B$ 的特征多项式和最小多项式都等于 $\prod_a(\lambda-a)^{m_a}$。

**证明。** 固定零点 $a$，对 $0\le s<m_a$ 构造
$$
u_{a,s}(z)=\frac{z^s}{(1-\bar a z)^{s+1}}.
$$
这是 $H^2$ 中的向量：幂级数系数至多是固定阶数的多项式乘几何衰减；$a=0$ 时它为单项式。展开得到 $z^n$ 的系数在 $n\ge s$ 时为 $\binom ns\bar a^{\,n-s}$，故 $\langle f,u_{a,s}\rangle=f^{(s)}(a)/s!$。对 $\theta=B$，所有 $Bf$ 在 $a$ 处这几阶导数都为零，所以 $u_{a,s}\in K_B$。又由后移公式得
$$
(S^*-\bar a I)u_{a,0}=0,\qquad
(S^*-\bar a I)u_{a,s}=u_{a,s-1}\quad (1\le s<m_a).
$$
事实上 $u_{a,s}(0)=0$ 当 $s\ge1$，此时作差就是乘 $(1-\bar a z)/z$；$s=0$ 时直接展开几何级数。每条链独立，因对非零线性关系应用与最大非零下标同次数的 $(S^*-\bar a I)$，只留下该项的非零倍数 $u_{a,0}$。不同的链也独立：若链中向量的和为零，固定一个 $a$，以 $\prod_{b\ne a}(T_B^*-\bar b I)^{m_b}$ 消去其他链。它在 $a$ 的链上可逆，因为每个因子是非零标量加幂零算子，逆由有限几何和给出。于是每条链的合成向量为零。链的总长度为 $N$，与已证的维数相同，所以它们合成一个 Jordan 基。取伴随将特征值共轭，块大小不变；对角块的特征多项式取乘积，最小多项式取各块最小多项式的最小公倍式。这些块的根互异，故两者相等。$\square$

**例 25.4（同样两个方向，不同的矩阵）。** $B=z^2$ 给 $K_B=\operatorname{span}\{1,z\}$，压缩使 $1\mapsto z$、$z\mapsto0$，是一个大小二的幂零块；$B=z\,b_{1/2}$ 也有二维模型空间，却给两个一维块，特征值分别为 $0$ 与 $1/2$。两者的差别不只在特征值表：第一次的点值和一阶导数属于同一条后移链，第二次的两个点值各自就是特征向量代表的泛函。

这些计算属于有限 Blaschke 积的情形。奇异内函数或无限积的模型空间仍有命题 25.1 的核，但不应套用有限维的 Jordan 结论。延伸阅读见 [S. R. Garcia 与 W. T. Ross, *Model spaces: a survey*](https://arxiv.org/abs/1312.5018)。

## 习题

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** 当 $B=z^3$，求 $k_w^B$、其平方范数，以及 $T_B$ 在有序基 $(1,z,z^2)$ 下的矩阵。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** 当 $B=z\,b_{1/2}$，按零点顺序 $0,1/2$ 写出正交规范基。另求 $T_B^*$ 的两个点核特征向量及其特征值，并区分这两组基是否都正交。

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 当 $B=b_a^2$，在导数再生核有序基 $(u_{a,0},u_{a,1})$ 下求 $T_B^*$ 的矩阵。说明这个二维算子可否在任何基下对角化。

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** 对 $t>0$ 的单原子奇异内函数 $S_t$，求 $k_0^{S_t}$ 与其平方范数。解释为什么「盘内无零点」不等价于模型空间为零。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 设 $a\in\mathbb D\setminus\{0\}$，取 $B=z\,b_a^2$。求 $T_B$ 的特征多项式和最小多项式，并分别给出 $T_B^*$ 在两个特征值处的一条完整 Jordan 链。

</div>

[查看本章习题解答](SOLUTIONS.md#第二十五章)
