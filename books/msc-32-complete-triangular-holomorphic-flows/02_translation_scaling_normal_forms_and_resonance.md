# 第二章　底坐标走直线或转一周，纤维留下什么

底坐标若向右匀速移动，我们可以沿底方向积分，把纤维的伸缩和偏移一起吸收到坐标中。底坐标若绕原点转，事情却不完全一样：要消去一项 $w^n$，需要除以两个增长率的差，一个来自底坐标的 $n$ 次幂，一个来自纤维本身。差为零时，任意小的底环也能留下纤维平移。把时间取为正好绕完一周，这个留下来的变化可以在原纤维上直接看见。

## 平移底流的全局坐标

沿用定理 1.2，且仍以 $\dot{ }$ 表示复时间导数。若 $\dot w=d\ne0$，可令新底坐标为 $w/d$，使 $\dot w=1$；下面的 $a,b$ 记在新坐标中。若 $\dot w=cw+d$ 且 $c\ne0$，用 $w+d/c$ 作底坐标可将底方程化为 $\dot w=cw$。这两种换元都是全局仿射双全纯映射。

**命题 2.1（平移底流可完全拉直）。** 设 $\dot w=1,\ \dot z=a(w)z+b(w)$。存在全局双全纯的纤维仿射换元 $(z,w)\mapsto(u,w)$，使 $\dot u=0,\ \dot w=1$。在这些坐标下，所有流不变的整函数恰为任意一个整函数作用在 $u$ 上。

**证明。** 取整原函数 $A'(w)=a(w)$、$B'(w)=e^{-A(w)}b(w)$。令
$$
u=e^{-A(w)}z-B(w);
\qquad z=e^{A(w)}(u+B(w)).
$$
逆式整，故换元双全纯。按链式法则，$\dot u=e^{-A}(a z+b)-A'e^{-A}z-B'=0$。因此流为 $(u,w)\mapsto(u,w+t)$。若整函数 $F(u,w)$ 对此流不变，令 $t=-w$ 得 $F(u,w)=F(u,0)$，所以 $F=f(u)$ 且 $f(u)=F(u,0)$ 整。反过来每个这样的 $f(u)$ 都不变。$\square$

## 伸缩底流只保留一个可能的共振项

**定理 2.2（伸缩底流的纤维仿射正规形）。** 设 $\dot w=cw,\ \dot z=a(w)z+b(w)$，其中 $c\ne0$。记 $\alpha=a(0)$。存在全局双全纯的纤维仿射换元 $(z,w)\mapsto(u,w)$，使
$$
\dot u=
\begin{cases}
\alpha u,&\alpha/c\notin\mathbb N_0,\\
\alpha u+\gamma w^n,&\alpha/c=n\in\mathbb N_0,
\end{cases}
\qquad \dot w=cw .
$$
在第二种情形，$\gamma$ 可能为零。它可按下面给出的正规化公式求出。

**证明。** 先取满足 $A(0)=0$ 的整函数 $A$，令
$$
A'(w)=\frac{a(w)-\alpha}{cw}.
$$
右侧在 $w=0$ 的奇点可去，故在全平面有整原函数。以 $y=e^{-A(w)}z$ 作第一步换元，得到 $\dot y=\alpha y+\beta(w)$，其中 $\beta=e^{-A}b$。第二步令 $u=y-B(w)$，便有
$$
\dot u=\alpha u+\beta(w)-\big(cw B'(w)-\alpha B(w)\big).
$$
若 $\beta(w)=\sum_{j\ge0}\beta_j w^j$，希望令 $B(w)=\sum_{j\ge0} B_j w^j$，其中对 $cj-\alpha\ne0$ 的次数取
$$
B_j=\frac{\beta_j}{cj-\alpha}.
$$
分母至多在一个非负整数 $n$ 处为零；在那里取 $B_n=0$，不能消去的系数为 $\gamma=\beta_n$。因为 $c\ne0$，除去可能的零分母后，$1/|cj-\alpha|$ 在 $j$ 上有统一上界：当 $j$ 大时它趋零，剩下只需看有限个非零分母。故 $B$ 的级数在任意闭圆盘都绝对且一致收敛，$B$ 整。两个换元的逆分别为 $z=e^A y$、$y=u+B(w)$，均全局整。因为 $cw\partial_w$ 在 $w^j$ 上乘以 $cj$，代回立刻得到正规形。$\square$

**推论 2.3（回归将共振变成可见的平移）。** 在无共振情形，正规形的流是 $(u,w)\mapsto(e^{\alpha t}u,e^{ct}w)$。若 $\alpha=cn$，则
$$
\Phi_t(u,w)=\big(e^{\alpha t}(u+\gamma t w^n),e^{ct}w\big).
$$
特别地，复时间 $T=2\pi i/c$ 的回归在共振情形是 $(u,w)\mapsto(u+\gamma T w^n,w)$。若 $\gamma\ne0$，这个流不能在全局双全纯坐标中化为具有原来两条指数 $\alpha,c$ 的纯对角流。

**证明。** 首先解得 $w(t)=e^{ct}w$。在共振情形，$w(t)^n=e^{\alpha t}w^n$，所以乘以积分因子后，$e^{-\alpha t}u(t)$ 的导数是常数 $\gamma w^n$。从零积分得到显式公式。无共振时纤维本来就是齐次线性方程，直接给出前式。若 $\alpha=cn$，在 $t=T$ 两个指数因子都为一；若 $\gamma\ne0$，回归对某个 $w$ 给出非零平移而不是恒等。具有相同 $\alpha,c$ 的纯对角流在这个时刻是恒等变换。任何全局共轭都会共轭这两个时间 $T$ 的变换，而非恒等变换不能与恒等共轭。$\square$

当 $c=1,\alpha=2$ 时，$w^3$ 在纤维方程里可以用一个三次的坐标平移去掉，因为 $3-2=1$；同一方程里若换成 $w^2$，分母成为零，复时间 $2\pi i$ 后便可见与 $w^2$ 成正比的纤维偏移。这给出一个不必逐时刻辨认向量场的检验：先绕底变量一周，再检查回到同一根纤维的变换是不是恒等。

## 习题

<div data-mb-exercise="triangular-normal-translation-first-integral">

**2.1** 设 $\dot w=1,\ \dot z=2w z+e^{w^2}$。给出平移正规化坐标，明确写出描述任意流不变整函数的形式。

</div>

<div data-mb-exercise="triangular-normal-scaled-removable-term">

**2.2** 设 $\dot w=w,\ \dot z=(2+w)z+e^w w^3$。按定理 2.2 找出仿射纤维换元，并求时间 $2\pi i$ 的变换。

</div>

<div data-mb-exercise="triangular-normal-resonance-return">

**2.3** 设 $\dot w=2w,\ \dot z=4z+1+3w^2+w^3$。写出正规形、剩下的共振项和时间 $\pi i$ 的回归变换。

</div>

<div data-mb-exercise="triangular-normal-incommensurable-periods">

**2.4** 对无共振的对角流 $\Phi_t(u,w)=(e^{\sqrt2 t}u,e^t w)$，分别求 $uw\ne0$、$u=0,w\ne0$、$w=0,u\ne0$ 与原点四种情形的复时间稳定子，即满足 $\Phi_t(u,w)=(u,w)$ 的时间集合。

</div>

<div data-mb-exercise="triangular-normal-weighted-invariants">

**2.5** 设共振正规形中 $\alpha=cn$，$n\ge1$。证明任何流不变的整函数是常数。提示：把原点 Taylor 级数按 $u^p w^q$ 的权 $np+q$ 分组。在每个给定的权空间上，$w^n\partial_u$ 是幂零算子。

</div>
