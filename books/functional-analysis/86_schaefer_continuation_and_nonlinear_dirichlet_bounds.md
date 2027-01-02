# 第八十六章　Schaefer 延拓与非线性 Dirichlet 问题的先验界

Schauder 不动点定理需要连续映射具有相对紧的像并保持闭凸集。对于非线性边值问题，常可借助极值原理获得一族中间方程解的统一先验界，却难以直接证明原映射保持某个闭球。Schaefer 不动点定理以这样的先验估计为假设，在有界集的像相对紧的条件下建立不动点的存在性。

## 86.1 临时截断，但最终不触碰截断

设 $X$ 为 Banach 空间，$T:X\to X$ 连续，且把有界集映成相对紧集。假设

$$
\mathcal S=\{x\in X:x=\lambda Tx,\quad 0\le\lambda\le1\}
$$

有界。选 $R>\sup_{x\in\mathcal S}\|x\|$，定义径向回缩

$$
r_R(y)=
\begin{cases}
y,&\|y\|\le R,\\
Ry/\|y\|,&\|y\|>R.
\end{cases}
$$

在球面边界两种定义一致，因此该径向回缩连续，不要求范数可微。$r_R T$ 是闭球 $B_R$ 的连续自映射，且其像相对紧：$T(B_R)$ 的紧闭包在连续映射 $r_R$ 下的像仍紧。由 [Schauder 定理](85_schauder_fixed_points_via_compact_approximation.md)，得 $x=r_R(Tx)$。若 $\|Tx\|>R$，则 $x=\lambda Tx$，其中 $\lambda=R/\|Tx\|\in(0,1)$，且 $\|x\|=R$，与统一先验界矛盾。于是 $\|Tx\|\le R$，所以 $x=Tx$。

这就是 Schaefer 不动点定理的一种形式。该定理仅要求有界集的像相对紧；不以各个 $\lambda$ 对应的方程均有解为前提。所需条件仅为所有中间方程的解组成有界集。

## 86.2 零边界的 Green 算子

在 $[0,1]$ 上考虑

$$
-u''+g(u)=h(t),\qquad u(0)=u(1)=0,
$$

其中 $h$、$g$ 连续，且 $u g(u)\ge0$ 对每个实数 $u$ 成立。$g$ 可以增长得很快，不假定 Lipschitz。取 $X=\{u\in C([0,1]):u(0)=u(1)=0\}$ 和一致范数。定义对 $q\in C([0,1])$ 的线性算子

$$
(Bq)(t)=\int_0^1G(t,s)q(s)\,ds,\qquad
G(t,s)=\min(t,s)\bigl(1-\max(t,s)\bigr).
$$

以 $s=t$ 为分点拆分积分：

$$
(Bq)(t)=(1-t)\int_0^t s q(s)\,ds+t\int_t^1(1-s)q(s)\,ds.
$$

两次求导得到 $(Bq)''=-q$，函数在两个端点处均为零。又因为 $G\ge0$ 以及 $\int_0^1G(t,s)\,ds=t(1-t)/2$，有 $\|Bq\|_\infty\le\|q\|_\infty/8$；其一阶导数的上确界范数不超过 $\|q\|_\infty/2$。因此有界函数族 $q$ 经该算子映射后得到一致有界且等度连续的函数族 $Bq$，由 Arzelà–Ascoli 定理知其相对紧。

令 $Tu=B(h-g(u))$。$g$ 在每个有界区间内一致连续，所以Nemytskii 算子 $u\mapsto g(u)$ 对一致范数连续，且把有界集映为有界集。再与 $B$ 复合，知 $T$ 连续且将有界集映为相对紧集。其不动点必属于 $C^2$ 并满足边值方程，反之，由线性零边界问题解的唯一性知经典解亦满足相应不动点方程。

## 86.3 先验界来自符号，而不是增长速度

设 $u=\lambda Tu$，$0\le\lambda\le1$，则 $u$ 满足 $-u''+\lambda g(u)=\lambda h$。记 $H=\|h\|_\infty$。下面证明对任意中间方程的解均有

$$
|u(t)|\le \frac H2 t(1-t).
$$

取 $w_\varepsilon(t)=(H+\varepsilon)t(1-t)/2$。若 $u-w_\varepsilon$ 在某点为正，则由端点条件，其正最大值在某个内点 $t_*$ 达到。在该点 $u(t_*)>w_\varepsilon(t_*)\ge0$，故 $g(u(t_*))\ge0$。然而

$$
(u-w_\varepsilon)''(t_*)
=\lambda(g(u(t_*))-h(t_*))+H+\varepsilon
\ge H+\varepsilon-\lambda H>0,
$$

与内点最大值的二阶必要条件矛盾。对 $-u$ 同理：将中间方程的右端改为 $-h$，非线性函数改为 $\widetilde g(v)=-g(-v)$，仍满足 $v\widetilde g(v)\ge0$。令 $\varepsilon\downarrow0$，得所述界，特别是所有中间解的范数不超过 $H/8$。应用86.1的 Schaefer 定理即得原边值问题存在经典解。该先验估计利用的是非线性项的符号条件，而非其增长速度。

## 86.4 单调性另行给唯一性

若还假设 $g$ 非减，两个解 $u,v$ 的差 $w=u-v$ 满足

$$
-w''+g(u)-g(v)=0,\qquad w(0)=w(1)=0.
$$

乘 $w$ 后积分并分部积分：

$$
\int_0^1 |w'(t)|^2\,dt+\int_0^1(g(u)-g(v))(u-v)\,dt=0.
$$

两项积分均非负，故 $w'\equiv0$，再由端点条件知 $w=0$。先验界仅利用 $u g(u)$ 的符号，唯一性则利用非线性函数的单调性；前者并不蕴涵后者。即使这里的解唯一，Schaefer 定理也未建立原 $u_{n+1}=Tu_n$ 迭代的收敛性。

## 86.5 习题

<div data-mb-exercise="ch86-ex01">

若 $T:X\to X$ 连续、把有界集映成相对紧集，且 $\sup_{x\in X}\|Tx\|\le M$，证明 Schaefer 的先验有界条件成立。再说明如何直接应用 Schauder 定理。

</div>

<div data-mb-exercise="ch86-ex02">

在实线取 $T(x)=2x$，求 $\mathcal S$ 与不动点集。说明该例对 Schaefer 定理充分性与必要性的含义。

</div>

<div data-mb-exercise="ch86-ex03">

在 86.2 取 $g\equiv0$、$h\equiv H$，其中 $H>0$。求出显式解，并讨论 $\|u\|_\infty\le H/8$ 中的常数是否为适用问题族上的最佳常数。

</div>

<div data-mb-exercise="ch86-ex04">

把区间改为 $[a,b]$，长度 $L=b-a>0$。写出零边界 Green 核与 $B$ 的一致范数界，说明改后的 Schaefer 先验界是什么。

</div>

<div data-mb-exercise="ch86-ex05">

令 $g(u)=u+u^3$，$h\ge0$ 连续。证明在本章假设下存在唯一经典解，并证明其非负性。说明唯一性为何不能直接保证迭代收敛。

</div>

[本章习题解答](SOLUTIONS.md#第八十六章)
