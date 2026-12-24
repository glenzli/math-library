# 第二十八章　只看点和直线，怎样算出秩三拟阵的 Chow 环

在有四个点、没有三个共线的图形里，两点定一线。可以给每个点和每条线各放一个符号，只在两级闭集相容时保留它们的乘积。这样得到的分次代数最初显得有很多生成元和关系，但只要沿着点与线的关联走一遍，就会发现每一个入射点线对都代表同一个二次类。直线的自乘反而是它的负数。这一正一负是下一章对数凹不等式的直接来源。

## 28.1　把闭集之间的可比性写成乘法

设 $M$ 是有限简单秩三拟阵，地集 $E$，点数 $n=|E|$。简单即无环元且无平行元，因此秩一闭集恰为各单点。把秩二闭集称为直线，记所有直线的集合为 $\mathcal L$。任意两点 $e\ne f$ 的秩为二，闭包给出唯一的直线 $\ell(e,f)$；两个包含这对点的秩二闭集都必须等于该闭包。每条直线至少含两点，而且不是整个 $E$。这里用的是[第九章](09_flat_lattices_and_geometric_lattice_axioms.md)的闭集与秩，不要求在任何域上画出这组点线。

**定义 28.1（实 Chow 环）。** 在实系数交换多项式环中，为每个点取一次元 $x_e$，为每条线取一次元 $y_\ell$。令 $A^\bullet(M)$ 是以下关系给出的分次商环：
$$
 \begin{gathered}
 x_e x_f=0 \quad(e\ne f),\qquad
 y_\ell y_j=0\quad(\ell\ne j),\qquad
 x_e y_\ell=0\quad(e\notin\ell),\\
 a_e-a_f=0,\qquad a_e=x_e+\sum_{\ell\ni e}y_\ell .
 \end{gathered}
\tag{28.1}
$$
第一行恰是不可比的非空真闭集的乘积；第二行比较包含某个点的闭集和。令 $\alpha$ 为各 $a_e$ 的公共类。定义只取点线和不包含关系，和前面的 Orlik–Solomon 外代数不同：这里乘法交换，而不是反交换。

**命题 28.2（一次元的坐标）。** $\{\alpha\}\cup\{y_\ell:\ell\in\mathcal L\}$ 是 $A^1(M)$ 的基，且 $x_e=\alpha-\sum_{\ell\ni e}y_\ell$。

**证明。** 先在生成元张成的向量空间中，用各 $a_e$ 替换各 $x_e$，同时保留所有 $y_\ell$。由于 $a_e$ 含 $x_e$ 的系数为一、其余项全是 $y_\ell$，这是可逆的基变换。一次关系只有 $a_e-a_f$，在新的基下恰好把所有 $a_e$ 合为一个自由坐标。二次关系不产生一次关系。$\square$

## 28.2　一个入射乘积就张成二次部分

**定理 28.3（秩三的完整乘法）。** 任取入射点线对 $e\in\ell$，令 $h=x_e y_\ell$。它与选取无关且不为零。记 $d_e=|\{\ell:e\in\ell\}|$，则
$$
 \begin{aligned}
 &\alpha^2=h,\qquad \alpha y_\ell=0,\qquad y_\ell^2=-h,\\
 &x_e y_\ell=\mathbf1_{\{e\in\ell\}}h,\qquad
 x_e^2=(1-d_e)h .
 \end{aligned}
\tag{28.2}
$$
因此 $A^0(M)=\mathbb R$，$A^2(M)=\mathbb Rh$，而 $A^k(M)=0$ 对 $k\ge3$ 成立。

**证明。** 对固定 $\ell$，选一点 $u\notin\ell$，用 $a_u$ 计算 $\alpha y_\ell$。其点项不入射；各直线项也都不是 $\ell$。故乘积为零。换用 $e\in\ell$ 的 $a_e$ 算同一乘积，只有 $x_e y_\ell$ 和 $y_\ell^2$ 能留下，所以 $x_e y_\ell=-y_\ell^2$。这一步说明同一直线上的入射乘积相同。

对任意 $e\ne f$，用 $x_e a_f$ 算 $x_e\alpha$。点项 $x_e x_f$ 为零，而经过 $f$ 的直线中只有 $\ell(e,f)$ 也经过 $e$。所以 $x_e\alpha=x_e y_{\ell(e,f)}$。交换两点并用上一步知 $x_e\alpha=x_f\alpha$。任一条线上的入射乘积因此都是各 $x_e\alpha$ 的共同值 $h$。于是 $\alpha^2=\alpha a_e=h$。再用 $h=x_e a_e=x_e^2+d_e h$ 得点变量的自乘。一次元的基与二次表说明 $A^2(M)$ 至多一维。

为了确认 $h$ 没有被其它二次关系消成零，在取商前的二次多项式空间上定义线性函数 $\mathscr D$。令它在 $x_e^2$ 上取 $1-d_e$，在 $y_\ell^2$ 上取 $-1$，在 $x_e y_\ell$ 上取 $\mathbf1_{\{e\in\ell\}}$，在其余二次单项式上取零。这当然消去不可比乘积。对任何点 $u$，有 $\mathscr D(a_u y_\ell)=0$：若 $u$ 入射，两个值 $1$ 和 $-1$ 相消，否则都为零。也有 $\mathscr D(a_u x_e)=1$：若 $u=e$，由 $1-d_e+d_e=1$；否则只有唯一的共同直线贡献 $1$。所以 $\mathscr D$ 也消去一次关系乘任意一次元。所列两类正是关系理想在二次的全部生成部分，故 $\mathscr D$ 下降为 $A^2(M)$ 上的线性函数，且 $\mathscr D(h)=1$。

最后 $h y_\ell=\alpha^2 y_\ell=0$，而 $h\alpha=(x_e y_\ell)\alpha=0$。它们与一次基相乘全为零，给出 $A^3(M)=0$。环由一次元生成，所有更高次也消失。$\square$

定义 $\deg:A^2(M)\to\mathbb R$ 为 $\deg(h)=1$。这是一个二次部分上的线性函数；这里的「度数」不是说 $h$ 属于一次部分。全表可以用统一坐标压缩成一行：若 $v=c\alpha+\sum_\ell v_\ell y_\ell$，$w=d\alpha+\sum_\ell w_\ell y_\ell$，则
$$
 \deg(vw)=cd-\sum_{\ell\in\mathcal L}v_\ell w_\ell .
\tag{28.3}
$$

**例 28.4。** 在一致拟阵 $U_{3,4}$ 中，所有六对点都是直线，每个点经过三条线。故 $A^1(M)$ 为七维，$x_e^2=-2h$；不同点对应的积仍为零。取含 $e$ 的直线 $\ell$，则 $(x_e+y_\ell)^2=-2h+2h-h=-h$。这不是欧氏内积：直线方向在度数配对下恰为负。

对任意秩的构造和由此产生的 Hodge 理论，可参阅 [Adiprasito、Huh 与 Katz 的原文](https://annals.math.princeton.edu/2018/188-2/p01)。本章只证明简单秩三的代数表，不假定一般定理、代数簇或几何实现。

## 习题

<div data-mb-exercise="ch28-ex01">

在 $U_{3,3}$ 中，把 $\alpha$ 和三条直线写为一次基。逐项计算 $(x_1+y_{\{1,2\}})^2$，再用一次基核算同一结果。

</div>

<div data-mb-exercise="ch28-ex02">

在 $U_{3,4}$ 中，将 $x_1-x_2$ 展开为直线变量，并据此计算其平方。再用点变量的乘积独立核对。

</div>

<div data-mb-exercise="ch28-ex03">

设一个简单秩三拟阵有五个点，四个点在同一条直线上，另一个点在该直线外。列出所有直线，分别求内、外两种点的自乘，并计算一次部分的维数。

</div>

<div data-mb-exercise="ch28-ex04">

证明配对 $A^k(M)\times A^{2-k}(M)\to\mathbb R$、$(v,w)\mapsto\deg(vw)$ 在 $k=0,1,2$ 时均非退化。说明非退化不等于正定。

</div>

<div data-mb-exercise="ch28-ex05">

若两个简单秩三拟阵的直线总数相同，证明把地集和原始点变量忘掉后，它们的实分次 Chow 环同构。说明给定原始点、线两组类时，如何从乘法中恢复入射关系。

</div>

[本章习题解答](SOLUTIONS.md#第二十八章)
