# 第八十六章　Schaefer 不动点定理与非线性 Dirichlet 问题的先验估计

Schauder 不动点定理需要连续映射具有相对紧的像并保持闭凸集。对于非线性边值问题，常可借助极值原理获得一族中间方程解的统一先验界，却难以直接证明原映射保持某个闭球。Schaefer 不动点定理以这样的先验估计为假设，在有界集的像相对紧的条件下建立不动点的存在性。

## 86.1 Schaefer 不动点定理的径向回缩证明

设 $X$ 为 Banach 空间，$T:X\to X$ 连续，且把有界集映成相对紧集。假设

$$
\mathcal S=\{x\in X:x=\lambda Tx,\quad 0\le\lambda\le1\}
$$

有界，则 $0\in\mathcal S$（取 $\lambda=0$），故可取实数 $R>0$ 使 $R>\sup_{x\in\mathcal S}\|x\|$。定义整个空间上的径向回缩

$$
r_R(y)=
\begin{cases}
y,&\|y\|\le R,\\
Ry/\|y\|,&\|y\|>R.
\end{cases}
$$

由于 $R>0$，该回缩在开球内与闭球外部分连续，并在球面处两种定义一致，故处处连续。它在闭球 $B_R=\{y:\|y\|\le R\}$ 上恒等。$r_R\circ T$ 为 $B_R$ 的连续自映射，且其像相对紧，因为包含于紧集 $r_R(\overline{T(B_R)})$。由 [Schauder 定理](85_schauder_fixed_points_via_compact_approximation.md)，存在 $x\in B_R$ 满足 $x=r_R(Tx)$。若 $\|Tx\|>R$，则 $x=\lambda Tx$，其中 $\lambda=R/\|Tx\|\in(0,1)$，且 $\|x\|=R$。这与 $\mathcal S$ 的范数上界严格小于 $R$ 矛盾，故 $\|Tx\|\le R$，回缩恒等，从而 $x=Tx$。

这就是 Schaefer 不动点定理的一种形式。该定理仅要求有界集的像相对紧；不以各个 $\lambda$ 对应的方程均有解为前提。所需条件仅为所有中间方程的解组成有界集。

## 86.2 零边界问题的 Green 算子

在 $[0,1]$ 上考虑

$$
-u''+g(u)=h(t),\qquad u(0)=u(1)=0,
$$

其中 $h:[0,1]\to\mathbb R$、$g:\mathbb R\to\mathbb R$ 连续，且 $u g(u)\ge0$ 对每个实数 $u$ 成立。$g$ 可以增长得很快，不假定 Lipschitz。取实 Banach 空间 $X=\{u\in C([0,1];\mathbb R):u(0)=u(1)=0\}$ 和一致范数，它是连续实函数空间的闭子空间。定义对 $q\in C([0,1])$ 的线性算子

$$
(Bq)(t)=\int_0^1G(t,s)q(s)\,ds,\qquad
G(t,s)=\min(t,s)\bigl(1-\max(t,s)\bigr).
$$

以 $s=t$ 为分点拆分积分：

$$
(Bq)(t)=(1-t)\int_0^t s q(s)\,ds+t\int_t^1(1-s)q(s)\,ds.
$$

由微积分基本定理，$(Bq)'(t)=-\int_0^t sq(s)\,ds+\int_t^1(1-s)q(s)\,ds$，再求导有 $(Bq)''=-q$；端点公式表明 $Bq$ 两端为零，因此 $B:C([0,1];\mathbb R)\to X$ 确为有界线性算子。因 $G\ge0$ 且 $\int_0^1G(t,s)\,ds=t(1-t)/2$，有 $|Bq(t)|\le\|q\|_\infty t(1-t)/2$，故 $\|Bq\|_\infty\le\|q\|_\infty/8$。又 $|(Bq)'(t)|\le\|q\|_\infty[t^2+(1-t)^2]/2\le\|q\|_\infty/2$。因此有界函数族的像一致有界且等度连续，由 Arzelà–Ascoli 定理在连续函数空间中相对紧；因 $X$ 为闭子空间，该像亦在 $X$ 中相对紧。

定义 $Tu=B(h-g(u))$。若 $u_n\to u$ 于一致范数，则各 $u_n$ 与 $u$ 的值域包含于某个固定有界闭区间，因 $g$ 在该区间一致连续，得 $g(u_n)\to g(u)$ 于一致范数；由 $B$ 的连续性知 $T$ 连续。若 $\|u\|_\infty\le L$，则 $\|h-g(u)\|_\infty\le\|h\|_\infty+\max_{|s|\le L}|g(s)|$，故 $T$ 将有界集映为相对紧集。若 $Tu=u$，由 $B$ 的导数及边界性质，$u\in C^2([0,1])$ 且满足原方程与零边界。反之，原方程的经典解与 $B(h-g(u))$ 的差满足齐次线性方程 $w''=0$ 和零边界，故该差恒为零，亦为不动点。

## 86.3 符号条件下的先验估计与存在性

设 $u=\lambda Tu$（$0\le\lambda\le1$）。由于 $Tu\in C^2([0,1])$ 且满足零边界条件，$u$ 亦有相应正则性和边界条件，并由 $B$ 的定义满足 $-u''+\lambda g(u)=\lambda h$。记 $H=\|h\|_\infty$。下面证明对所有这样的中间解均有

$$
|u(t)|\le \frac H2 t(1-t).
$$

取 $w_\varepsilon(t)=(H+\varepsilon)t(1-t)/2$。若 $u-w_\varepsilon$ 在某点为正，则由端点条件，其正最大值在某个内点 $t_*$ 达到。在该点 $u(t_*)>w_\varepsilon(t_*)\ge0$，故 $g(u(t_*))\ge0$。然而

$$
(u-w_\varepsilon)''(t_*)
=\lambda(g(u(t_*))-h(t_*))+H+\varepsilon
\ge H+\varepsilon-\lambda H>0,
$$

这与内点最大值处二阶导数不大于零矛盾，故 $u(t)\le w_\varepsilon(t)$。对 $v=-u$，中间方程变为 $-v''+\lambda\widetilde g(v)=-\lambda h$，其中 $\widetilde g(s)=-g(-s)$ 满足 $s\widetilde g(s)\ge0$，且 $v$ 仍满足零边界。应用同一论证得 $-u(t)\le w_\varepsilon(t)$，令 $\varepsilon\downarrow0$ 得所述点态界。由于 $\max_{[0,1]}t(1-t)=1/4$，所有中间解均满足 $\|u\|_\infty\le H/8$。因此由86.1 Schaefer 定理存在不动点，按86.2的等价性即得原方程的经典解。估计只依赖源项界及非线性函数的符号，不依赖后者的增长速度。

## 86.4 单调性条件下的唯一性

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
