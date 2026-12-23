# 第二十一章　有限维逼近怎样定义 Leray–Schauder 度

在 Banach 空间里没有一个可以直接给导数取「行列式正负」的有限维坐标表，闭有界集也可能完全不紧。然而许多积分方程或解算子有另一种紧性：把整个有界区域送进去，像可以被有限多个小球覆盖。若方程写成 $x-K(x)=0$，只须把这个紧像逼近到有限维，零点便自动也落入有限维。本章要核实最容易被略过的两个问题：扩大近似所在的子空间会不会改变度，以及逐时刻紧的映射族为什么还不足以保证沿时间的度不变。

## 21.1　由紧像取得边界间隔与有限维近似

设 $X$ 为实 Banach 空间，$U\subset X$ 为非空有界开集。$K:\overline U\to X$ 连续且 $K(\overline U)$ 相对紧，简称 $K$ 紧。假设 $x\ne K(x)$ 对所有 $x\in\partial U$ 成立。除去零维平凡情形，可设 $\partial U$ 非空。虽然 $\partial U$ 通常不紧，仍有
$$
\delta=\inf_{x\in\partial U}\|x-K(x)\|>0.
$$
否则取边界上的序列 $x_j$ 使残量趋于零。$K(x_j)$ 有收敛子列，于是同一子列的 $x_j$ 也收敛到边界点 $x$，连续性给 $x=K(x)$，矛盾。

对任意 $\varepsilon>0$，可构造连续 $k_\varepsilon:\overline U\to X$，其像在有限维空间中且 $\|k_\varepsilon-K\|_\infty<\varepsilon$。取 $K(\overline U)$ 闭包的有限 $\varepsilon/2$ 网 $(y_j)$。对 $y$ 在该闭包内，令 $w_j(y)=\max(0,\varepsilon/2-\|y-y_j\|)$，取网时让每个 $y$ 到某个中心的距离严格小于 $\varepsilon/2$，保证权总和为正。定义
$$
k_\varepsilon(x)=
\frac{\sum_j w_j(K(x))\,y_j}{\sum_j w_j(K(x))}.
$$
非零权所选的中心都在 $K(x)$ 的 $\varepsilon/2$ 球内，凸组合仍在该球内。这种有限维像近似允许 $k_\varepsilon$ 非线性，不要求 Banach 空间有任意逼近紧算子的有限秩线性投影。

取 $0<\varepsilon<\delta/3$，令 $F$ 为任意包含 $k_\varepsilon$ 像的有限维子空间，$U_F=U\cap F$。把等式左侧限制到 $F$ 上，定义候选数
$$
\deg_{\mathrm{LS}}(I-K,U,0)
=\deg\bigl(I_F-k_\varepsilon|_{\overline{U_F}^{\,F}},\,U_F,\,0\bigr),
$$
右侧是[上一章的 Brouwer 度](20_brouwer_degree_by_signed_regular_zeros.md)。这里闭包是 $F$ 内的相对闭包。$\partial_F U_F\subseteq F\cap\partial_X U$，所以近似不可能给相对边界增加零点。任选 $F$ 的一组定向坐标，同时用于定义域和靶；变换坐标只把导数矩阵共轭，不改变度的符号约定。若 $U_F$ 为空，则右侧按零计。

## 21.2　扩大有限维空间并不会增加新的符号

**引理 21.1（降维引理）。** 若 $k:\overline U\to F$ 连续、$F\subseteq G$ 均为有限维子空间、且 $x-k(x)$ 在 $\partial U$ 无零，则在 $G$ 或 $F$ 中计算 $I-k$ 的 Brouwer 度，结果相同。

**证明。** 任一零点必须属于 $F$。在 $F$ 中，零点集 $Z$ 是有限维闭有界集 $\overline{U_F}^{\,F}$ 中的闭子集，故紧；由边界假设它包含于 $U_F$。若 $Z$ 为空，两边的度都为零。否则在 $F$ 内选一个含 $Z$ 且闭包紧包含于 $U_F$ 的有界开集 $O$。任选线性补空间 $Y$ 使 $G=F\oplus Y$，用紧性取足够小的 $r>0$ 使 $\overline O+\overline B_Y(0,r)\subset U\cap G$。用 Brouwer 度的切除，只需在乘积区域 $O\times B_Y(0,r)$ 计算度。这里可取同伦
$$
(x,y)\longmapsto (x-k(x+t y),y),\qquad 0\le t\le1.
$$
每个零点都要求 $y=0$，于是 $x$ 始终属于原来的 $Z$；故没有边界碰撞。取 $t=0$ 时得到 $x-k(x)$ 与恒等 $y$ 的乘积，后者在球内的度为一，乘积公式给出 $F$ 上的度。若补空间为零，论证就是恒等比较。$\square$

**定理 21.2（定义不依赖近似；联合紧同伦）。** 上述 Leray–Schauder 度不依赖有限维近似及子空间的选择。若 $K_t$ 共同给出连续映射 $[0,1]\times\overline U\to X$，其总像相对紧，且所有时刻的边界都无固定点，则 $\deg_{\mathrm{LS}}(I-K_t,U,0)$ 与 $t$ 无关。若度不为零，则 $K$ 在 $U$ 有固定点。

**证明。** 两个近似方法选出 $k_0,k_1$ 后，在二者值域所在的子空间之和 $G$ 中分别使用降维引理。取 $k_t=(1-t)k_0+tk_1$；每个 $k_t$ 与 $K$ 的距离小于 $\delta/3$，故有限维同伦无边界碰撞，度相同。对于联合紧的同伦，若边界残量没有统一正下界，可用总像的相对紧性抽取 $K_{t_j}(x_j)$ 收敛子列，再使 $t_j$ 收敛；于是 $x_j$ 同时收敛到边界、且在极限时刻成为固定点，矛盾。有了统一间隔，就可用一套有限网对整个同伦作有限维近似，在同一个子空间使用 Brouwer 同伦不变性。最后若整个 $\overline U$ 都无固定点，原来证明边界间隔的方法原样用在 $\overline U$ 上，得到全域统一间隔。选一个足够逼近的有限维近似，其方程也无零，度为零。$\square$

## 21.3　一个实际的度计算与必要的紧性提醒

**例 21.3（秩一方向决定符号）。** 取 $e\in X$ 和连续线性泛函 $\ell$，使 $\ell(e)=1$。设 $K(x)=\lambda\ell(x)e$，$U$ 是以原点为中心的开球，且 $\lambda\ne1$。固定点若存在，必在 $\mathbb R e$ 上；一维限制为 $(1-\lambda)s$。由于 $K$ 自己已经是有限维值域近似，
$$
\deg_{\mathrm{LS}}(I-K,U,0)=\operatorname{sgn}(1-\lambda).
$$
当 $\lambda=1$，整个直线上的点是不动点，因而开球边界不再适用定义。这个例子中，度变号时突破的正是边界假设。

**例 21.4（逐个时刻紧，不等于同伦总像紧）。** 在实空间 $\ell^2$，选择单位向量 $u(t)$，$t\in(0,1]$，连续地满足 $u(1/n)=e_n$。具体可在 $[1/(n+1),1/n]$ 内沿 $\operatorname{span}\{e_n,e_{n+1}\}$ 的单位圆四分之一段连接端点。令 $K_t x=2\langle x,u(t)\rangle u(t)$ 当 $t>0$，$K_0=0$。每个 $K_t$ 都是紧算子；$t\downarrow0$ 时 $u(t)$ 进入任意远的尾部，故对固定 $x$ 有 $\langle x,u(t)\rangle\to0$。结合 $\|K_t\|\le2$，得到 $(t,x)\mapsto K_t x$ 的联合连续性。对 $t>0$，$I-K_t$ 在一维方向乘 $-1$，在正交方向为恒等，故它是等距且无球面零点；$t=0$ 也没有。可是对于单位开球 $U$，$\deg_{\mathrm{LS}}(I-K_t,U,0)$ 在 $t>0$ 为 $-1$、在 $t=0$ 为 $1$。这里缺失的是总像紧性：$K_{1/n}e_n=2e_n$ 无收敛子列。甚至统一的边界下界也不能自己代替总像紧性。

**应用（先验界给度为一）。** 若 $K$ 紧，且对所有 $t\in[0,1]$，$x=tK(x)$ 的解均不在固定球的边界上，则 $I-tK$ 是联合紧的同伦，因为 $\{t y:t\in[0,1],y\in\overline{K(\overline U)}\}$ 紧。起点为恒等，度为一，故终点有解。这给[第九章 Schaefer 论证](09_schaefer_bounds_and_integral_equations.md)补上一条信息：在这样的球内，不只是有一个固定点，其带符号的有限维逼近总计数等于一。有关该度的发展见 [Mawhin, *Leray–Schauder degree: a half century of extensions and applications*](https://www.tmna.ncu.pl/static/files/v14n2-01.pdf)。

## 习题

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 沿用例 21.3。分别取 $\lambda=2,\ 1/2,\ 1$，判断度是不是有定义，并在有定义时求出其值。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 在实 Hilbert 空间 $\ell^2$ 中设 $K(x)=(2x_1-x_1^3)e_1$。求以零为中心、半径分别为 $2,\ 1/2$ 的开球中的 Leray–Schauder 度，列出实际固定点；说明为何无限多个坐标不贡献额外符号。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 设 $K$ 是实 $\ell^2$ 上的对角算子，$Ke_j=\lambda_j e_j$，其中实数 $\lambda_j\to0$ 且全不等于 $1$。用有限截断证明单位开球中的度等于 $(-1)^{\#\{j:\lambda_j>1\}}$。对 $\lambda_1=3,\lambda_2=2,\lambda_3=-3,\lambda_j=1/j$（$j\ge4$）求度。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 将例 21.4 改写成 $K_t x=c\langle x,u(t)\rangle u(t)$（常数 $c$ 实，$K_0=0$）。分别判定 $c<1$、$c=1$、$c>1$ 时，单位开球的度是否跨 $t=0$ 改变；再判断何时总像相对紧。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 在 $X=C([0,1],\mathbb R)$ 取上确界范数，令
$$
K(x)(s)=s+2\int_0^s\tanh(x(t))\,dt.
$$
在半径四的开球中证明 $K$ 紧，计算 $I-K$ 的度，并把固定点写成一个初值问题的解。

</div>

[查看本章习题解答](SOLUTIONS.md#第二十一章)
