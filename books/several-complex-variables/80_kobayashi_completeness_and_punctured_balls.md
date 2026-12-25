# 第八十章　完备性：普通边界与被删去的点所需的代价

一个域上的圆盘链距离可以很好地区分内部点，却仍可能允许一列点以有限的代价接近缺口。对有界凸域，每个边界点都有一个支撑半空间，而半空间自身的内蕴距离在靠近其边界时发散。多复变中的穿孔球则是另一种情形：删掉中心以后，大多数圆盘根本不受影响，少数经过中心的圆盘也能用横向扰动避开它。

## 80.1　支撑半空间从边界凸性而来

设 $D\subset\mathbb C^n$ 为非空有界凸域，固定 $p\in\partial D$。先证明存在单位向量 $\nu$ 满足
$$
                       \operatorname{Re}\langle z-p,\nu\rangle<0,
                              \qquad z\in D,
\tag{80.1}
$$
这里 Hermitian 内积第一变量线性。为此，从任意 $x_0\in D$ 沿经过 $p$ 的直线略向外延伸，取 $w_j=p+(p-x_0)/j$。这些点不属于 $\overline D$：若某 $w_j\in\overline D$，则 $p$ 是它与 $x_0$ 的内分点，应属于 $D$。最后这个事实可直接证明：取 $x_0$ 附近一枚包含在 $D$ 的球及趋近 $w_j$ 的 $D$ 内点，凸组合所得球的半径保持为正，中心趋于 $p$，最终涵盖 $p$。

在紧凸集 $\overline D$ 上选离 $w_j$ 最近的 $q_j$。沿 $q_j$ 到任意 $z\in\overline D$ 的线段，平方距离到 $w_j$ 在起点不能下降，所以
$$
         \operatorname{Re}\langle z-q_j,w_j-q_j\rangle\le0 .
$$
且 $\|w_j-q_j\|\le\|w_j-p\|\to0$，故 $q_j\to p$。对单位向量 $(w_j-q_j)/\|w_j-q_j\|$ 取收敛子列得 $\nu$，上述不等式取极限给弱不等式。若 $z\in D$ 处取等号，向 $\nu$ 略移仍在开集 $D$ 内，却使实部为正，矛盾。于是 (80.1) 成立。

令 $H=\{w\in\mathbb C:\operatorname{Re} w>0\}$，$F(z)=\langle p-z,\nu\rangle$。由 (80.1)，$F:D\to H$ 全纯且 $F(z)\to0$ 当 $z\to p$。对 $u\in H$，双全纯变换
$$
                          T_u(w)=\frac{w-u}{w+\bar u}
\tag{80.2}
$$
将 $H$ 送到 $\Delta$ 且将 $u$ 送到零；圆盘逆映射为 $(u+\bar u\,\zeta)/(1-\zeta)$，可用
$$
             1-|T_u(w)|^2=\frac{4\operatorname{Re}u\,\operatorname{Re}w}
                                      {|w+\bar u|^2}
\tag{80.3}
$$
核对值域。由第七十六章可知 $k_H(u,w)=\operatorname{arctanh}|T_u(w)|$；固定 $u$ 而 $w\to0$ 时，模趋一，距离趋无穷。因此从任何固定 $x\in D$ 出发，由全纯不增性，
$$
              k_D(x,z)\ge k_H(F(x),F(z))\longrightarrow+\infty
                           \qquad(z\to p).
\tag{80.4}
$$

## 80.2　边界无穷远与凸域完备性

**定理 80.1。** 每个非空有界凸域的 Kobayashi 距离是完备距离。

**证明。** 有界域的 $k_D$ 分离点（第七十六章）。取 $M>\sup_{z\in D}\|z\|$。对于不同的 $a,b\in D$，选单位向量 $v=(a-b)/\|a-b\|$，用试验函数 $\langle z,v\rangle/M:D\to\Delta$。因为 $\rho_\Delta(\alpha,\beta)\ge|\alpha-\beta|/2$，
$$
                          k_D(a,b)\ge c_D(a,b)
                                       \ge\frac{\|a-b\|}{2M}.
\tag{80.5}
$$
所以关于 $k_D$ 的 Cauchy 列在 Euclidean 意义下也是 Cauchy 列，有极限 $p\in\overline D$。若 $p$ 在边界，(80.4) 说明它与任意固定项的 $k_D$ 距离趋无穷；这与 Cauchy 列有界矛盾。因此 $p\in D$。局部径向圆盘上界（第七十九章）使 Euclidean 收敛也给 $k_D$ 收敛。故完备。

同一论证说明闭的有限半径 $k_D$ 球是 Euclidean 紧集：若序列趋向边界则距离趋无穷，否则取域内收敛子列；连续性保持闭球条件。

## 80.3　穿孔单位球不产生额外距离

令 $D=\mathbb B^n\setminus\{0\}$，$n\ge2$。包含映射使 $k_D\ge k_{\mathbb B^n}|_{D\times D}$。现在给反向估计。固定不同的 $a,b\in D$，由[第七十七章](77_intrinsic_metrics_on_ball_and_polydisc.md)可取极值圆盘
$$
        h(\zeta)=\Phi_a^{-1}(\zeta v),\quad
        v=\Phi_a(b)/\|\Phi_a(b)\|,\quad c=\|\Phi_a(b)\|\in(0,1),
$$
满足 $h(0)=a,h(c)=b$，参数代价等于 $k_{\mathbb B^n}(a,b)$。这枚圆盘落在过 $a,b$ 的复仿射直线上：在 (77.1) 中代入 $\zeta v$，可以将分式整理为 $a$ 加上一个固定向量的标量倍数。若该直线不含零点，则原圆盘已经全纯映入 $D$。

若该直线含零点，记它为 $L$（此时是复线性子空间），选单位向量 $u$ 垂直于 $L$。取 $q\in(c,1)$，圆盘 $h(q\zeta)$ 的像包含于球的一个紧子集；取非零复数 $\epsilon$ 足够小，则
$$
           h_{q,\epsilon}(\zeta)
               =h(q\zeta)+\epsilon\zeta(\zeta-c/q)u
\tag{80.6}
$$
仍全纯映入球。它在 $\zeta=0,c/q$ 取值 $a,b$，这两点非零；其余参数的 $u$ 方向分量非零，所以整个像避开零点。故 $k_D(a,b)\le\operatorname{arctanh}(c/q)$；令 $q\uparrow1$ 得反向估计。于是
$$
                           k_D=k_{\mathbb B^n}|_{D\times D}.
\tag{80.7}
$$
因此例如 $z_j=(1/(j+2),0,\ldots,0)$ 是 $k_D$-Cauchy 列，但不收敛到 $D$ 内。尽管 $k_D$ 是距离，它却不完备。这里利用一个正交的复方向绕开穿孔；在一维没有这个方向。

## 习题

<div data-mb-exercise="ch80-ex01">

**练习 80.1。** 在右半平面 $H$ 中，计算正实数 $s>0$ 与 $1$ 的 Kobayashi 距离。验证它在 $s\downarrow0$ 时发散。

</div>

<div data-mb-exercise="ch80-ex02">

**练习 80.2。** 在双圆盘取边界点 $p=(1,1/2)$。用一个坐标构造支撑半平面函数 $F$，并用 (80.4) 显式估计 $z=(1-t,1/2)$ 到 $x=(0,0)$ 的距离（$0<t<1$）。与第七十七章的公式比较。

</div>

<div data-mb-exercise="ch80-ex03">

**练习 80.3。** 固定 $u\in H$，证明当 $w\to0$ 时，$k_H(u,w)\ge \frac12\log(1/\operatorname{Re}w)-C$，其中 $C$ 是一个仅依赖 $u$ 的有限常数（在足够小邻域中）。解释此估计为何仍允许斜着接近边界。

</div>

<div data-mb-exercise="ch80-ex04">

**练习 80.4。** 当 $n\ge2$ 时，证明穿孔球 $D=\mathbb B^n\setminus\{0\}$ 上的 Carathéodory 距离也等于完整球距离的限制。用 Hartogs 延拓和最大模原理，不用 (80.6)。

</div>

<div data-mb-exercise="ch80-ex05">

**练习 80.5。** 对正实数 $s,t\in(0,1)$，在穿孔球中计算 $a=(s,0,\ldots,0)$、$b=(t,0,\ldots,0)$ 的 $k_D$ 距离。用它直接检验趋向穿孔的一列正实点是 Cauchy 列。

</div>

[本章习题解答](SOLUTIONS.md#第八十章)
