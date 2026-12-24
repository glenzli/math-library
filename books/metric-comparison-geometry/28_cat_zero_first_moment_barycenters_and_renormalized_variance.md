# 第二十八章　只有一阶矩时的 CAT(0) 重心与相对方差

测度把很少的重量放得很远，平方距离积分仍可能在每一点都等于无穷。这时不能直接说“最小化平方距离”，但仍可以比较两个候选点的平方距离之差：远处同有的二次项会相消，留下的增长只有一次。第十三章已用有限支撑逼近构造一阶矩重心；本章直接给它一个可最小化的有限能量，并用相同的能量证明一阶矩下的方差不等式。

## 28.1　在积分之前把共同的远处增长减掉

设 $X$ 是完备可分的 $\operatorname{CAT}(0)$ 空间，$\mu$ 是 Borel 概率，且对于一个基点 $o$ 有 $m_o=\int d(o,x)\,\mu(dx)<\infty$。由三角不等式，这个条件不依赖所选基点。定义
$$
E_o(z)=\int_X\bigl(d(z,x)^2-d(o,x)^2\bigr)\,\mu(dx).
\tag{28.1}
$$
括号中的差是一个函数，不是两个可能无穷的积分之差。因平方差分解与三角不等式，
$$
|d(z,x)^2-d(o,x)^2|\le d(z,o)\bigl(d(z,o)+2d(o,x)\bigr),
$$
所以该积分有限。换基点只会加一个不依赖 $z$ 的有限常数。

**定理 28.1（重心的相对能量刻画）。** $E_o$ 有唯一最小点 $b_\mu$。对所有 $z\in X$，
$$
\int_X\bigl(d(z,x)^2-d(b_\mu,x)^2\bigr)\,\mu(dx)
\ \ge\ d(z,b_\mu)^2 .
\tag{28.2}
$$

**证明。** 设 $r=d(z,o)$。从 $d(z,x)\ge |r-d(o,x)|$ 得 $E_o(z)\ge r^2-2rm_o$，故其下确界有限。连续性来自差分估计
$$
|E_o(z)-E_o(w)|\le d(z,w)\int_X(d(z,x)+d(w,x))\,\mu(dx);
$$
在一个有界的候选域内，右端积分有统一的有限上界。在从 $z$ 到 $w$ 的测地线 $\gamma$ 上，平方距离比较积分后给
$$
E_o(\gamma(t))\le(1-t)E_o(z)+tE_o(w)-t(1-t)d(z,w)^2 .
$$
取 $t=1/2$ 应用于一列极小化点，用下确界比较中点的值，便知这列点是 Cauchy。完备性与能量连续性给最小点；若有两个极小点，同一个中点估计迫使两点相同。

现在让测地线从最小点 $b_\mu$ 指向 $z$。因 $E_o(\gamma(t))\ge E_o(b_\mu)$，上面的比较给 $E_o(z)-E_o(b_\mu)\ge(1-t)d(z,b_\mu)^2$。令 $t\downarrow0$ 就得到（28.2）。凡具有二阶矩的情形，（28.1）只是把通常平方能量减去一个常数；在只有一阶矩时，差仍能直接进入同一证明。参看 [Sturm 的原文](https://www.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Karl-Theodor_Sturm/papers/paper41.pdf)。

## 28.2　用相对方差直接比较两个重心

对两个一阶矩概率 $\mu,\nu$，记 $W_1(\mu,\nu)$ 为耦合成本 $\int d(x,y)\,\pi(dx,dy)$ 的下确界。以下给[第十三章](13_cat_zero_barycenters_jensen_and_transport.md)收缩结论的另一个证明，不先把它们截成有限支撑。

**命题 28.2（相对方差的运输估计）。** 有 $d(b_\mu,b_\nu)\le W_1(\mu,\nu)$，因而此处的极小点与第十三章的连续延伸重心一致。

**证明。** 将（28.2）分别用于 $\mu$ 的候选点 $b_\nu$ 与 $\nu$ 的候选点 $b_\mu$，再把两个不等式相加。记 $D=d(b_\mu,b_\nu)$，对任意耦合 $\pi$ 得
$$
2D^2\le\int\bigl[d(b_\nu,x)^2-d(b_\mu,x)^2
 +d(b_\mu,y)^2-d(b_\nu,y)^2\bigr]\,d\pi.
$$
每一份差的绝对可积性已由一阶矩估计保证。由[第二十四章的四点配对界](24_cat_zero_resolvents_and_four_point_pairings.md)，方括号至多 $2D\,d(x,y)$。若 $D>0$，除以 $2D$ 再对耦合取下确界，得所求；$D=0$ 时自然成立。两种重心在有限支撑时一致；有限支撑分布在 $W_1$ 中稠密，第十三章证明了这一点，因此两种收缩延伸相同。

## 28.3　Jensen 不等式不需要函数值的二阶矩

**定理 28.3（一阶矩下的 Jensen）。** 若 $f:X\to(-\infty,+\infty]$ 下半连续、沿测地线凸，且 $f$ 对 $\mu$ 可积，则
$$
f(b_\mu)\le\int_X f(x)\,\mu(dx).
$$

**证明。** 先看一个非空闭凸集 $C$，若 $\mu(C)=1$，则 $b_\mu$ 必在 $C$ 中。否则令 $p$ 为 $b_\mu$ 在 $C$ 上的[最近点](12_cat_zero_midpoint_comparison_and_projections.md)。投影不等式对 $x\in C$ 给 $d(b_\mu,x)^2\ge d(b_\mu,p)^2+d(p,x)^2$。将净差积分后，得到 $E_o(b_\mu)-E_o(p)\ge d(b_\mu,p)^2>0$，与最小性相反。

再在完备 $\operatorname{CAT}(0)$ 积空间 $X\times\mathbb R$ 中取 $f$ 的上图集 $\{(x,s):f(x)\le s\}$，其闭性与测地凸性分别来自所设的两个条件。将 $x$ 送到 $(x,f(x))$；只在 $f$ 有限的满测集取此式，其余零测点可任意填值。该概率的一阶矩由原测度的一阶矩和 $\int |f|$ 控制，且集中在上图集中。它的相对能量按平方和距离拆成 $X$ 项与实轴项。后者只涉及有限的差 $\int[(s-f(x))^2-(s_0-f(x))^2]\,\mu(dx)$，最小点为 $\int f\,d\mu$。故积重心为 $(b_\mu,\int f\,d\mu)$，必须在上图集中，即得结论。不必为了用上图法而额外假设 $f$ 有二阶矩。

## 习题

<div data-mb-exercise="ch28-ex01">

给 $2^j$（$j\ge1$）赋质量 $3\cdot4^{-j}$，得实线上的概率。求一阶矩、判断二阶矩，并从（28.1）直接求重心。

</div>

<div data-mb-exercise="ch28-ex02">

设实值 $Y$ 只有一阶绝对矩，均值为 $m$。分别以 $0$ 和 $a$ 为参照点，写出其相对能量，证明两个表达式的差与候选点无关。

</div>

<div data-mb-exercise="ch28-ex03">

若 $C$ 为非空闭凸集，证明 $d(b_\mu,C)\le\int d(x,C)\,\mu(dx)$。提示：先证明到 $C$ 的距离沿测地线凸。

</div>

<div data-mb-exercise="ch28-ex04">

设 $\lambda>0$、$z_0\in X$，且 $\int e^{\lambda d(x,z_0)}\,\mu(dx)<\infty$。用 Jensen 给出 $d(b_\mu,z_0)$ 的一个对数上界。

</div>

<div data-mb-exercise="ch28-ex05">

在实线上，将一个有一阶绝对矩的分布 $\mu$ 整体平移 $t$，得到 $\nu$。不用最优运输的存在定理，证明 $d(b_\mu,b_\nu)=W_1(\mu,\nu)=|t|$。

</div>
