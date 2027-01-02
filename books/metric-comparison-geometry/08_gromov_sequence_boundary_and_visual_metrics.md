# 第八章　Gromov 序列边界与视觉度量

在一棵向外不断分叉的树上，两个位置离根都很远，并不意味着它们在同一个方向；要看的是从根出发的两条路一起走了多久。四点条件允许这种读数有统一误差，却仍然能把“终将沿着同一方向走”的序列放进一个等价类。本章先不假定空间里有最短路。我们处理两个问题：怎样在任意有四点误差的度量空间中定义方向，以及怎样让两个方向之间的接近程度成为真正的距离，而不只是一条形式上像距离的指数公式。

## 8.1 Gromov 边界序列及其等价关系

设度量空间 $(X,d)$ 非空，满足第六章的 $\delta$-四点条件。用 $o\in X$ 作基点，记
$$
(x\mid y)_o=\frac{d(o,x)+d(o,y)-d(x,y)}2.
$$
前面已证明 $0\le(x\mid y)_o\le\min\{d(o,x),d(o,y)\}$，以及
$$
(x\mid z)_o\ge\min\{(x\mid y)_o,(y\mid z)_o\}-\delta.
\tag{8.1}
$$
对双指标读数 $a_{nm}$，本章的 $\liminf_{n,m\to\infty}a_{nm}$ 表示 $\lim_{N\to\infty}\inf_{n,m\ge N}a_{nm}$；上极限相应使用尾部上确界。尤其 $a_{nm}\to+\infty$ 要求每个阈值最终对**所有** $n,m\ge N$ 都成立。

**定义 8.1（序列边界）。** 若 $(x_n\mid x_m)_o\to+\infty$，称 $x=(x_n)$ 为 Gromov 序列。对两个这样的序列，定义
$$
x\sim y\quad\Longleftrightarrow\quad(x_n\mid y_m)_o\longrightarrow+\infty.
$$
边界 $\partial_\infty X$ 是这些序列按 $\sim$ 分成的等价类。一个 Gromov 序列必满足 $d(o,x_n)\to+\infty$，但反方向不成立。

**命题 8.2（等价、换基点与对角检验）。** 上述关系是等价关系，序列及其等价关系的定义都与 $o$ 无关。若 $x,y$ 已经是 Gromov 序列，则只需检查 $(x_n\mid y_n)_o\to+\infty$ 就能判定 $x\sim y$。

**证明。** 自反和对称从定义得到。若 $x\sim y$ 且 $y\sim z$，给定阈值 $A$，取足够靠后的 $x_n,y_j,z_m$，使两项 $(x_n\mid y_j)_o$ 和 $(y_j\mid z_m)_o$ 都大于 $A+\delta$，(8.1) 给出 $(x_n\mid z_m)_o>A$，而且对所有足够大的 $n,m$ 成立。换到任意基点 $p$，原积只改变两项基点距离，故
$$
\bigl|(x\mid y)_p-(x\mid y)_o\bigr|\le d(o,p).
\tag{8.2}
$$
这不改变发散。最后若对角项发散，(8.1) 给出
$$
(x_n\mid y_m)_o\ge\min\{(x_n\mid y_n)_o,(y_n\mid y_m)_o\}-\delta.
$$
右侧对整个尾部发散。反向是取 $m=n$。

**例 8.3（直线的两个方向）。** 取 $X=\mathbb R$、$o=0$。若 $x,y$ 同号，则积为 $\min\{|x|,|y|\}$；异号时为零。一个 Gromov 序列的绝对值必须趋于无穷，其符号也必须最终固定，否则每个尾部都有积为零的一对。正向和负向各给一个边界点。交替序列 $x_n=(-1)^n n$ 离开每个有界集，却没有确定的边界方向。

## 8.2 边界 Gromov 积

**定义 8.4（边界积）。** 对 $\xi,\eta\in\partial_\infty X$，取
$$
P_o(\xi,\eta)=
\inf_{\substack{x\in\xi\\y\in\eta}}\ {}
\liminf_{n,m\to\infty}(x_n\mid y_m)_o.
\tag{8.3}
$$
这里 $x,y$ 都是完整的代表序列，不是空间中的单点。取下确界是本书采用的约定；它不用先选出一对优先代表，也不要求这对代表的积有通常极限。

**引理 8.5（不同代表只能改变有限量）。** 若 $\xi=\eta$，每对代表的积都趋于无穷。若 $\xi\ne\eta$，则 $P_o(\xi,\eta)<\infty$，且任取代表 $x\in\xi,y\in\eta$，
$$
P_o(\xi,\eta)\le\liminf_{n,m}(x_n\mid y_m)_o
\le\limsup_{n,m}(x_n\mid y_m)_o
\le P_o(\xi,\eta)+2\delta .
\tag{8.4}
$$

**证明。** 相同类的结论就是等价关系的定义。对任意另一对代表 $x'\in\xi,y'\in\eta$，设 $A$ 是严格小于原来那对代表积的上极限的有限数。选 $N$ 使 $(x'_n\mid x_i)_o$ 和 $(y_j\mid y'_m)_o$ 对指标皆不小于 $N$ 时都至少为 $A$。由上极限的定义，可再取一对 $i,j\ge N$ 使 $(x_i\mid y_j)_o>A$。沿 $x'_n,x_i,y_j,y'_m$ 连用两次 (8.1)，任意 $n,m\ge N$ 都有
$$
(x'_n\mid y'_m)_o\ge A-2\delta .
$$
若原来的上极限无穷，令 $A$ 任意大可知原代表的下极限也无穷，故两类相同。否则令 $A$ 递增到上极限，得到该上极限至多为新代表的下极限加 $2\delta$。对新代表取下确界就给出 (8.4)。

**命题 8.6（边界上的三点比较）。** 边界积非负、对称，只在对角上为无穷，并满足
$$
P_o(\xi,\zeta)\ge
\min\{P_o(\xi,\eta),P_o(\eta,\zeta)\}-\delta.
\tag{8.5}
$$
对不同的 $\xi,\eta$，$|P_o(\xi,\eta)-P_p(\xi,\eta)|\le d(o,p)$。

**证明。** 前三条来自定义和引理。任取代表 $x\in\xi,y\in\eta,z\in\zeta$。给定分别严格小于 $P_o(\xi,\eta),P_o(\eta,\zeta)$ 的有限阈值 $A,B$，两个对应的混合积最终分别至少为 $A,B$。固定任一足够靠后的 $y_j$，用 (8.1)，对所有足够大的 $n,m$ 得 $(x_n\mid z_m)_o\ge\min\{A,B\}-\delta$。取下极限，再对 $x,z$ 取下确界，最后让阈值递增；无穷值的情形也包括在内。换基点的估计对每个代表的下极限由 (8.2) 成立，因此对下确界也成立。

## 8.3 边界指数函数与链度量

给定 $\varepsilon>0$，令 $q(\xi,\eta)=\exp[-\varepsilon P_o(\xi,\eta)]$，约定 $\exp(-\infty)=0$，并记 $K=e^{\varepsilon\delta}$。由 (8.5)，
$$
q(\xi,\zeta)\le K\max\{q(\xi,\eta),q(\eta,\zeta)\}.
\tag{8.6}
$$
这是带常数的最大值不等式，不宜直接称 $q$ 为度量；练习 8.5 会构造一个即使 $K$ 很小，三角不等式仍然失败的边界。

**定理 8.7（链化得到视觉度量）。** 若 $K^2\le2$，定义
$$
\rho_{o,\varepsilon}(\xi,\eta)=
\inf_{\substack{N\ge1\\\xi_0=\xi,\ \xi_N=\eta}}
\sum_{i=1}^N q(\xi_{i-1},\xi_i).
\tag{8.7}
$$
这是真正的度量，并且 $K^{-2}q\le\rho_{o,\varepsilon}\le q$。对同一个 $\varepsilon$，换基点后两度量只相差因子 $e^{\varepsilon d(o,p)}$ 以内。这里满足指数双边估计的度量称为视觉度量。

**证明。** 单边链给上界。对任一链记总长 $S$，用边数归纳证明 $q(\xi_0,\xi_N)\le K^2S$。若只有一边，结论立即；若 $S=0$，全链各点相同。其余情况，选一项跨过累计长度 $S/2$ 的相邻步 $\xi_j\to\xi_{j+1}$，两侧子链的总长都不超过 $S/2$。若子链为空，把其端点读数记零。连用两次 (8.6) 再用归纳假设，
$$
q(\xi_0,\xi_N)
\le K^2\max\{q(\xi_0,\xi_j),q(\xi_j,\xi_{j+1}),q(\xi_{j+1},\xi_N)\}
\le K^2\max\{K^2S/2,S\}=K^2S .
$$
取下确界便有下界，特别是不同点的链距离为正。对称来自倒转链，三角不等式来自拼接两条任意接近各自下确界的链。换基点时，由命题 8.6，每条边的 $q$ 至多乘或除 $e^{\varepsilon d(o,p)}$，对链和与下确界保持这个比较。

因此边界上 $\xi_j\to\xi$ 当且仅当 $P_o(\xi_j,\xi)\to+\infty$。换另一个允许的指数也不改拓扑：若 $\varepsilon'>0$，相应指数读数是旧读数的 $\varepsilon'/\varepsilon$ 次方，两个视觉度量分别与各自的读数双边可比。在度量空间里序列收敛刻画拓扑，所以以下不在边界记号中再写参数。条件 $\varepsilon\delta\le(\log 2)/2$ 是这里构造的充分条件；当 $\delta=0$ 时不限制正指数。

**例 8.8（公共前缀就是一条视觉尺度）。** 二叉树的顶点是有限二进制词，边长 $1$，从空词出发。若两词的最长公共前缀为 $w$，两词之间的路径退回 $w$ 再分开，所以根积恰是 $|w|$。Gromov 序列的每个固定长度的前缀最终不变，反过来沿一个无限词取前缀就得到 Gromov 序列。因此边界点是无限词，边界积是公共前缀长度，不同代表没有误差。此时 $K=1$，(8.6) 本身就是超度量不等式，即三角估计中的和可换成最大值。和给定词共享前 $k$ 位的所有无限词恰好组成半径 $e^{-\varepsilon k}$ 的闭球；这些球描述的是方向，而不是空间中远点之间的普通距离。

标准的序列边界和视觉度量可对照 [Kapovich 与 Benakli, *Boundaries of hyperbolic groups*, §2](https://arxiv.org/abs/math/0202286)。这里直接从本书固定的四点口径证明 (8.4) 和 (8.7)，尚未使用最短路或紧致性。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 若 $x=(x_n)$ 是 Gromov 序列且 $d(x_n,y_n)\le H$ 对所有 $n$ 成立，直接用积证明 $y=(y_n)$ 也是 Gromov 序列、并与 $x$ 等价。再用直线举例说明：只知道对角项 $(x_n\mid y_n)_o\to\infty$，但不预先知道两列是 Gromov 序列，不能推出混合项发散。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 把例 8.8 改为有 $b\ge2$ 个字母的无限词树。取 $\varepsilon=\log b$。证明每个半径 $b^{-k}$ 的闭球恰由 $b$ 个两两不交且半径 $b^{-(k+1)}$ 的闭球构成。用有限覆盖与分离点分别给出该边界的最小半径 $b^{-k}$ 闭球覆盖数。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 在无限二叉词树中把基点由空词 $o$ 改为有限词 $w$。对两个不同无限词，记 $\ell(w,\xi)$ 为有限词和无限词的最长公共前缀长度，求 $P_w(\xi,\eta)$；说明 (8.2) 在边界上可达到等号。计算 $w=010,\xi=01000\ldots,\eta=01111\ldots$ 的数值。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 设 $X,Y$ 都满足某个有限的四点条件，且 $f:X\to Y$ 使任意点对的距离改变至多 $A$。证明 $f$ 诱导边界单射。若 $Y$ 每点距某个像点至多 $R$，证明边界映射满射，并在基点 $o,f(o)$ 下证明
$$
P_o(\xi,\eta)-\tfrac32 A-2R
\le P_{f(o)}(f_*\xi,f_*\eta)
\le P_o(\xi,\eta)+\tfrac32 A
\qquad(\xi\ne\eta).
$$
对两个空间选同一个足够小的视觉指数，推得这时的边界对应为双 Lipschitz。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 给矩形 $[0,L]\times[0,1]$ 用曼哈顿距离，在 $a_0=(0,1),b_0=(L,0),c_0=(L,1)$ 各接一条长度无穷的射线，取拼接后的路长度量和基点 $o=(0,0)$。证明所得空间可用统一参数 $\delta=2$，求三个端点方向 $a,b,c$ 的边界积。取 $L=20,\varepsilon=(\log2)/4$，比较 $q(a,b)$ 与 $q(a,c)+q(c,b)$，再求链距离 $\rho_{o,\varepsilon}(a,b)$。

</div>
