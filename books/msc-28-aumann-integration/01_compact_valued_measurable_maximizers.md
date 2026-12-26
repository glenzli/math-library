# 第一章　逐点的最优选择何时可测

在每次观测中，容许的输出可能是一条线段，也可能是几个相互分离的点。给定一个方向，可以在每个容许集合里选择一个内积最大的点。紧性保证每次都有最大点，但把这些点合成一个函数时，还需要知道哪些观测能在给定开集里选到最大点。先检查原集合对闭集的命中，再把最大值限制在这些闭集上，就能把这个可测性问题化成实函数的比较。

## 1.1 用命中事件描述可测集合值

设 $(X,\Sigma)$ 是非空可测空间，$d\ge1$，$\mathcal K_d$ 表示 $\mathbb R^d$ 的所有非空紧子集。对 $F:X\to\mathcal K_d$，若每个开集 $O\subseteq\mathbb R^d$ 的命中事件

$$
[F\cap O\ne\varnothing]=\{x\in X:F(x)\cap O\ne\varnothing\}
$$

都属于 $\Sigma$，称 $F$ **命中可测**。它的可测选择是从 $(X,\Sigma)$ 到带 Borel $\sigma$ 代数的 $\mathbb R^d$ 的可测函数 $s$，使 $s(x)\in F(x)$ 对每个 $x$ 成立。在这一章，选择的约束逐点成立。

**外部输入（Kuratowski–Ryll-Nardzewski 选择定理）。** 设 $(X,\Sigma)$ 是可测空间，$Y$ 是完备可分度量空间。若 $F$ 的每个值都是 $Y$ 中的非空闭集，并且每个开集的命中事件可测，则存在一个可测选择 $s:X\to Y$。本章使用 $Y=\mathbb R^d$ 且值紧的情形，来从极大点集合中取选择。原证明见 Kuratowski 与 Ryll-Nardzewski, *A general theorem on selectors*（1965），对应的闭值论证也见本书系《描述集合论》第十三章。[原作者的定理说明](https://dml.cz/bitstream/handle/10338.dmlcz/700857/Toposym_02-1966-1_55.pdf)

固定 $q\in\mathbb R^d$，$x\mapsto\operatorname{dist}(q,F(x))$ 可测，因为对 $r>0$，距离小于 $r$ 的事件恰是命中开球 $B(q,r)$。后面的方向最优问题需要限制到闭集，这一步会用到值域的紧性。

## 1.2 把容许值截到闭集以后

**引理 1.1（闭集命中与限制）。** 若 $F:X\to\mathcal K_d$ 命中可测，$C\subseteq\mathbb R^d$ 闭，则 $X_C=\{x:F(x)\cap C\ne\varnothing\}$ 属于 $\Sigma$。若 $X_C$ 非空，在其迹 $\sigma$ 代数上，$x\mapsto F(x)\cap C$ 仍是命中可测的非空紧值映射。

**证明。** 若 $C=\varnothing$，第一项直接成立。对非空闭集 $C$，其开 $1/n$ 邻域为 $C_n=\{z:\operatorname{dist}(z,C)<1/n\}$，有

$$
X_C=\bigcap_{n\ge1}[F\cap C_n\ne\varnothing].
$$

正向直接。反向对固定 $x$ 从每个 $F(x)\cap C_n$ 中选一个点，紧性给出在 $F(x)$ 内收敛的子列。极限与 $C$ 的距离为零，因 $C$ 闭而属于 $C$。右边是可数交，故 $X_C$ 可测。

若 $O$ 是真开集，写 $C\cap O$ 为递增闭集 $C\cap\{z:\operatorname{dist}(z,O^c)\ge1/n\}$ 的并。每个闭集命中事件可测，故 $[F\cap C\cap O\ne\varnothing]$ 是这些事件的可数并。当 $O=\mathbb R^d$ 时，命中事件就是 $X_C$。于是限制后的映射在 $X_C$ 上命中可测，且其值是原紧集的非空闭子集。$\square$

例如 $F(x)=[-x,2-x]$，$x\in[0,1]$，在截到 $[3/2,\infty)$ 时，只有 $x\in[0,1/2]$ 还有容许值。限制映射在这个可测域上取紧区间值，可继续比较方向最优值。

## 1.3 极大点自己也组成可测集值映射

固定 $p\in\mathbb R^d$。对命中可测的 $F:X\to\mathcal K_d$，定义支撑函数在方向 $p$ 的读数和相应的极大点集

$$
h_F(x,p)=\max_{z\in F(x)}\langle p,z\rangle,\qquad
G_p(x)=\{z\in F(x):\langle p,z\rangle=h_F(x,p)\}.
$$

紧性给出最大值的存在性及极大点集的非空紧性。若 $p=0$，读数恒为零，极大点集就是原值 $F(x)$。

**定理 1.2（可测的方向极大选择）。** 在上述条件下，$h_F(\cdot,p)$ 是实可测函数，$G_p$ 命中可测。因此存在可测选择 $s_p:X\to\mathbb R^d$，使 $s_p(x)\in F(x)$ 且 $\langle p,s_p(x)\rangle=h_F(x,p)$ 对所有 $x\in X$ 成立。

**证明。** 对每个实数 $t$，$h_F(x,p)>t$ 当且仅当 $F(x)$ 命中开半空间 $\{z:\langle p,z\rangle>t\}$，故读数可测。现在用任意闭集 $C\subseteq\mathbb R^d$ 测试极大点。若 $X_C\ne\varnothing$，引理 1.1 表明 $F_C=F\cap C$ 在 $X_C$ 上满足同样的可测性，因此 $h_{F_C}(\cdot,p)$ 可测。由于最大值可以在各个紧交集上取得，$G_p(x)$ 命中 $C$ 当且仅当 $x\in X_C$ 且 $h_{F_C}(x,p)=h_F(x,p)$。这给出闭集的可测命中事件。若 $X_C=\varnothing$，该事件为空。

对真开集 $O$，仍将 $O$ 写成闭集 $\{z:\operatorname{dist}(z,O^c)\ge1/n\}$ 的可数并，得到 $G_p$ 的开集命中事件可测。全集的命中事件是 $X$。最后对 $G_p$ 应用闭值可测选择定理，得到逐点取到最大值的 $s_p$。$\square$

对于 $F(x)=\{(x,t):-x\le t\le 2-x\}$、$x\in[0,1]$，每个值可用参数 $t=-x+2r$ 及 $r\in[0,1]\cap\mathbb Q$ 给出一列稠密点。一个开集命中 $F(x)$ 当且仅当命中其中至少一个这种点，故命中事件为可测集的可数并。对方向 $p=(a,b)$，当 $b\ge0$ 可选择 $(x,2-x)$，读数为 $ax+b(2-x)$。当 $b<0$ 时选择 $(x,-x)$，读数为 $ax-bx$。在这个例子中可测极大选择能直接写出。一般紧值则由定理中的闭集比较来构造。

紧值条件也让取到最大值成为可能。例如若所有容许值均为开区间 $(0,1)$，方向 $p=1$ 的上确界仍是 $1$，却没有任何逐点取到上确界的选择。

## 1.4 记录全部选择的可积控制

令 $r_F(x)=\max_{z\in F(x)}|z|$。从 $\{r_F>t\}=[F\cap\{z:|z|>t\}\ne\varnothing]$ 知 $r_F$ 可测。每个可测选择的范数由 $r_F$ 逐点控制。另对所有 $p,q\in\mathbb R^d$ 有

$$
|h_F(x,p)-h_F(x,q)|\le r_F(x)|p-q|,
$$

因为对任意 $z\in F(x)$，两个线性读数之差的绝对值至多 $|z|\,|p-q|$，两边分别对 $z$ 取上确界即可得到双向估计。下一章给 $X$ 配上有限测度，$r_F$ 的可积性会给所有选择同时提供积分界。

## 习题

<div data-mb-exercise="aumann-01-two-point-values">

**1.1　两个可测候选点。** 设 $a,b:X\to\mathbb R$ 都可测。证明 $F(x)=\{a(x),b(x)\}$ 命中可测，给出方向 $p\in\mathbb R$ 的支撑函数和一个可测极大选择。

</div>

<div data-mb-exercise="aumann-01-closed-truncation">

**1.2　截到闭半轴上。** 对 $F(x)=[-x,2-x]$（$0\le x\le1$），取 $C=[3/2,\infty)$。求精确的命中域 $X_C$、各点的限制集 $F(x)\cap C$，以及在限制集上沿负方向 $p=-1$ 的极大选择。

</div>

<div data-mb-exercise="aumann-01-vertical-segments">

**1.3　倾斜方向读不同的端点。** 对正文的竖线段 $F(x)$，求方向 $(2,-1)$ 和 $(0,1)$ 的支撑读数与极大选择，并计算 $r_F(x)$。

</div>

<div data-mb-exercise="aumann-01-measurability-obstruction">

**1.4　逐点有选择还缺什么。** 令 $X=[0,1]$ 带 $\Sigma=\{\varnothing,X\}$，令 $F(0)=\{0\}$，而 $F(x)=\{1\}$ 对 $x>0$ 成立。证明它的唯一逐点选择不可测，并指出哪个开集的命中测试失效。

</div>

<div data-mb-exercise="aumann-01-variable-directions">

**1.5　方向也随观测改变。** 设 $p:X\to\mathbb R^d$ 可测且逐点有限。用简单函数逼近与支撑函数的不等式证明 $x\mapsto h_F(x,p(x))$ 可测。

</div>
