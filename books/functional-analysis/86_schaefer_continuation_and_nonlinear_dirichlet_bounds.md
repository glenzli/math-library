# 第八十六章　Schaefer 延拓与非线性 Dirichlet 问题的先验界

一个紧算子在有界集上有相对紧的像，未必直接把某个球送回自身。对非线性边值问题，常见的情况反而是：虽然估不准算子的整体值，任何候选解一旦假设存在，就能由极值原理限制振幅。Schaefer 的做法正合这个次序。只要从零逐步接上算子的所有中间方程，其解都逃不出一个大球，就可以把先验界变成存在性。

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

它在边界两式相接，故连续，不需要范数可微。$r_R T$ 是闭球 $B_R$ 的连续自映射，且像相对紧：$T(B_R)$ 的紧闭包经过连续 $r_R$ 后仍紧。由 [Schauder 定理](85_schauder_fixed_points_via_compact_approximation.md)，得 $x=r_R(Tx)$。若 $\|Tx\|>R$，则 $x=\lambda Tx$，其中 $\lambda=R/\|Tx\|\in(0,1)$，且 $\|x\|=R$，与先验界矛盾。于是 $\|Tx\|\le R$，所以 $x=Tx$。

这就是 Schaefer 不动点定理的一种形式。它只需要有界集上的紧性；也不要求所有 $\lambda$ 都已知有解。所需条件是：如果某个中间方程有解，就要能给同一个上界。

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

将积分按 $s=t$ 分开：

$$
(Bq)(t)=(1-t)\int_0^t s q(s)\,ds+t\int_t^1(1-s)q(s)\,ds.
$$

逐次求导得 $(Bq)''=-q$，端点为零。又因为 $G\ge0$ 以及 $\int_0^1G(t,s)\,ds=t(1-t)/2$，有 $\|Bq\|_\infty\le\|q\|_\infty/8$；一次导数的范数不超过 $\|q\|_\infty/2$。因此有界的一族 $q$ 被送到一致有界、等度连续的一族 $Bq$，由 Arzelà–Ascoli 得相对紧。

令 $Tu=B(h-g(u))$。$g$ 在每个有界区间内一致连续，所以复合 $u\mapsto g(u)$ 对一致范数连续，且把有界集映为有界集。再接上 $B$，即得到 $T$ 的连续性和有界集上的紧性。其不动点必属于 $C^2$ 并满足边值方程，反过来经典解也经线性零边界问题的唯一性满足固定点式。

## 86.3 先验界来自符号，而不是增长速度

假定 $u=\lambda Tu$，$0\le\lambda\le1$，则 $u$ 满足 $-u''+\lambda g(u)=\lambda h$。记 $H=\|h\|_\infty$。我们证明对所有中间解都有

$$
|u(t)|\le \frac H2 t(1-t).
$$

取 $w_\varepsilon(t)=(H+\varepsilon)t(1-t)/2$。若 $u-w_\varepsilon$ 有正值，则最大值在某个内点 $t_*$ 达到。此处 $u(t_*)>w_\varepsilon(t_*)\ge0$，故 $g(u(t_*))\ge0$。然而

$$
(u-w_\varepsilon)''(t_*)
=\lambda(g(u(t_*))-h(t_*))+H+\varepsilon
\ge H+\varepsilon-\lambda H>0,
$$

与内点最大值的二阶必要条件冲突。对 $-u$ 同理：其右端变为 $-h$，非线性变为 $\widetilde g(v)=-g(-v)$，仍保持 $v\widetilde g(v)\ge0$。令 $\varepsilon\downarrow0$，得所述界，特别是所有中间解的范数不超过 $H/8$。由 86.1 可知原边值问题有解。非线性项可以剧烈增长，但在正峰和负谷处的符号会帮忙，而不会与右端一起把解往外推。

## 86.4 单调性另行给唯一性

若还假设 $g$ 非减，两个解 $u,v$ 的差 $w=u-v$ 满足

$$
-w''+g(u)-g(v)=0,\qquad w(0)=w(1)=0.
$$

乘 $w$ 后积分并分部积分：

$$
\int_0^1 |w'(t)|^2\,dt+\int_0^1(g(u)-g(v))(u-v)\,dt=0.
$$

两项非负，故 $w'\equiv0$，再由端点条件知 $w=0$。先验界只用了 $u g(u)$ 的符号，唯一性用了比较两点的单调性；这两条不能混写成同一个条件。即使这里的解唯一，Schaefer 方法也还没有给出原始 $u_{n+1}=Tu_n$ 的收敛证明。

## 86.5 习题

<div data-mb-exercise="ch86-ex01">

若 $T:X\to X$ 连续、把有界集映成相对紧集，且 $\sup_{x\in X}\|Tx\|\le M$，证明 Schaefer 的先验条件自动成立。再说明此时怎样直接用 Schauder。

</div>

<div data-mb-exercise="ch86-ex02">

在实线取 $T(x)=2x$，求 $\mathcal S$ 与不动点集。这个例子说明 Schaefer 的有界条件是必要还是充分？

</div>

<div data-mb-exercise="ch86-ex03">

在 86.2 取 $g\equiv0$、$h\equiv H$，其中 $H>0$。显式求解，并核对 $\|u\|_\infty\le H/8$ 的常数能否对全体问题继续缩小。

</div>

<div data-mb-exercise="ch86-ex04">

把区间改为 $[a,b]$，长度 $L=b-a>0$。写出零边界 Green 核与 $B$ 的一致范数界，说明改后的 Schaefer 先验界是什么。

</div>

<div data-mb-exercise="ch86-ex05">

令 $g(u)=u+u^3$，$h\ge0$ 连续。说明按本章条件有且只有一个经典解，再证明它处处非负。不要把唯一性当成迭代已经收敛的理由。

</div>

[本章习题解答](SOLUTIONS.md#第八十六章)
