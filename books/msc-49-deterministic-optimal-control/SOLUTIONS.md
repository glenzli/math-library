# 习题解答

## 第一章　把一段最优行程从中间剪开

<div data-mb-solution="sol-det-opt-01-01" data-mb-for="det-opt-01-01">

**1.1** 写 $h=T-t$。积分动作界给出 $x-h\leq X(T)\leq x+2h$。若 $h>0$，区间中任意 $z$ 都由 $a\equiv (z-x)/h$ 达到。把 $y$ 投影到此区间得到 $z_*=\min\{x+2h,\max\{x-h,y\}\}$。于是

$$
V(t,x)=\min\bigl\{1,\max\{0,x-h-y,y-x-2h\}\bigr\},
$$

因为 $z_*$ 在可达集上最小化 $|z-y|$，而将距离截在 $1$ 处保持了这项单调性。$h>0$ 时，$a\equiv(z_*-x)/h$ 最优。$h=0$ 时，可达集缩为 $\{x\}$，公式给出 $g(x)$。

</div>

<div data-mb-solution="sol-det-opt-01-02" data-mb-for="det-opt-01-02">

**1.2** 每个终态满足 $|X(T)-x|\leq h$。反向给定 $z\in[x-h,x+h]$，令 $\theta=(z-x+h)/2$，则 $0\leq\theta\leq h$。在前 $\theta$ 时间内取 $a=1$，其余 $h-\theta$ 时间取 $a=-1$。净位移为 $\theta-(h-\theta)=z-x$，达到 $z$。当 $\theta$ 为 $0$ 或 $h$ 时，这就是常值控制。

</div>

<div data-mb-solution="sol-det-opt-01-03" data-mb-for="det-opt-01-03">

**1.3** 给可行控制取平均 $b=h^{-1}\int_t^T a(s)\,ds\in[0,1]$，则 $X(T)=x+hb$。将平方展开并用 $\int_t^T(a-b)\,ds=0$，得到

$$
\int_t^T a(s)^2\,ds=hb^2+\int_t^T(a(s)-b)^2\,ds\geq hb^2.
$$

等号当且仅当 $a=b$ 几乎处处。每个 $b$ 都可由常值控制实现，且 $b\mapsto hb^2+g(x+hb)$ 连续，在 $[0,1]$ 上取得最小值，这就给出所求公式。数值设定下终态 $b/2\in[0,1/2]$，故 $g(b/2)=1-b/2$，而

$$
\frac{b^2}{2}+1-\frac{b}{2}=\frac78+\frac12\left(b-\frac12\right)^2 .
$$

唯一最小平均值为 $b=1/2$，因此 $V=7/8$，且每个最优控制都与常值 $1/2$ 几乎处处相等。

</div>

<div data-mb-solution="sol-det-opt-01-04" data-mb-for="det-opt-01-04">

**1.4** 对同一个控制，两问题的轨迹相同。因此

$$
|J(t,x;a)-\widetilde J(t,x;a)|\leq \delta_g+\int_t^T e(s)\,ds,
$$

且右端与 $a$ 无关。对 $J\leq \widetilde J+\delta_g+\int e$ 和 $\widetilde J\leq J+\delta_g+\int e$ 分别对同一控制集合取下确界，即得值函数界。若 $e(s)=c\geq0$，取 $\ell=g=0$、$\widetilde\ell=c$、$\widetilde g=\delta_g$，则每条轨迹的成本差均为 $\delta_g+c(T-t)$，正好取等。

</div>

<div data-mb-solution="sol-det-opt-01-05" data-mb-for="det-opt-01-05">

**1.5** 设 $\Delta=T/(2n)\leq1$。每段轨迹从 $0$ 以斜率 $1$ 升到 $\Delta$，再降回 $0$，这段的运行成本为 $2\int_0^\Delta s^2\,ds=2\Delta^3/3$。总成本为

$$
n\frac{2\Delta^3}{3}=\frac{T^3}{12n^2}.
$$

$\|X^{a_n}_{0,0}\|_\infty\leq\Delta$，故轨迹一致趋于 $0$。若有子列 $a_{n_j}\to a$ 于 $L^1([0,T])$，则其积分轨迹一致趋于 $s\mapsto\int_0^s a(q)\,dq$，误差至多 $\|a_{n_j}-a\|_1$。两种极限必须相同，故这个积分对所有 $s$ 都为零。由微积分基本定理得 $a=0$ 几乎处处。另一方面，由范数连续性 $\|a\|_1=\lim_j\|a_{n_j}\|_1=T>0$，矛盾。

</div>

## 第二章　用一条微分不等式核验整段行程

<div data-mb-solution="sol-det-opt-02-01" data-mb-for="det-opt-02-01">

**2.1** 最快向右的动作是 $a=1$，所以先用它猜测

$$
W(t,x)=k(T-t)-\arctan(x+T-t).
$$

写 $z=y+T-s$，则 $W_t(s,y)=-k+1/(1+z^2)$、$W_x(s,y)=-1/(1+z^2)$，故

$$
R_W(s,y,a)=\frac{1-a}{1+z^2}\geq0.
$$

$W(T,\cdot)=g$，而 $a=1$ 的显式轨迹 $X(s)=x+s-t$ 使剩余量为零。所以 $V=W$，且在正时长区间中，剩余量为零几乎处处等价于 $a=1$ 几乎处处，这给出全部最优控制。

</div>

<div data-mb-solution="sol-det-opt-02-02" data-mb-for="det-opt-02-02">

**2.2** 有 $W_t=-1$、$W_x=0$，故 $R_W=a^2$。任一终态都有 $g(X(T))-W(T,X(T))=1$，于是成本恒等式给

$$
J(t,x;a)-W(t,x)=1+\int_t^T a(s)^2\,ds .
$$

积分项非负，且常值 $a=0$ 实现零积分。因此 $V(t,x)=W(t,x)+1$，最优控制正是与零动作几乎处处相等的控制。即使走出的轨迹处处使剩余量为零，非零的终端差仍会使下界严格。

</div>

<div data-mb-solution="sol-det-opt-02-03" data-mb-for="det-opt-02-03">

**2.3** 轨迹满足 $|X(s)|\leq |x|+c(s-t)$，故 $|X(s)-c(T-s)|\leq |x|+c(T-t)$。令 $B=1+(|x|+c(T-t))^2$，则第 2.3 节中剩余量的分母至多 $B$。在 $E$ 上分子至少为 $\rho$，在其他点剩余量非负。由于终端差为零，

$$
\varepsilon\geq J(t,x;a)-V(t,x)=\int_t^T R_W(s,X(s),a(s))\,ds
 \geq (\rho/B)|E|.
$$

移项就得到所求界。若 $\rho>2c$，则 $E$ 为空，该估计仍成立。

</div>

<div data-mb-solution="sol-det-opt-02-04" data-mb-for="det-opt-02-04">

**2.4** 当 $x>0$ 时，在首次到 $0$ 之前必有 $X'=-1$ 几乎处处，故 $X(s)=x-(s-t)$，首次到 $0$ 若发生，时刻必是 $t+x$。当 $x<0$ 时，首次到 $0$ 前有 $X'=1$ 几乎处处，所以 $X(s)=x+(s-t)$，若到 $0$ 则时刻必是 $t+|x|$。因此 $T-t\leq |x|$ 时，上述直线给出全程解，即使终点恰好等于 $0$，单个时刻的取值也不影响方程。若 $T-t>|x|$，任何全程解都必须先到 $0$，因为若从未到 $0$，前述直线在时段内会变号。随后从 $0$ 到 $T$ 将形成一条正长度的闭环轨迹，和第 2.4 节的结论矛盾。选择常值反馈 $\alpha(x)=1$ 仍处处最小化剩余量，并由 $X(s)=x+(s-t)$ 给出每个初态的全程解。

</div>

<div data-mb-solution="sol-det-opt-02-05" data-mb-for="det-opt-02-05">

**2.5** 固定 $0<t<T$，记 $h=T-t>0$。在 $|x|=h$ 时，扩张方向从零平段进入斜率绝对值为 $1$ 的一段。在 $|x|=h+2$ 时，从后一段进入值为 $2$ 的平段。因此恰在 $x=\pm h$ 与 $x=\pm(h+2)$ 四点没有关于 $x$ 的导数。其余点分三类。若 $|x|<h$ 或 $|x|>h+2$，函数在该点的时空邻域为常值，给出 $V_t=V_x=0$。若 $h<|x|<h+2$，则 $V=|x|-T+t$，$V_t=1$ 且 $V_x=\operatorname{sgn}(x)$。此模型下 $H(t,x,p)=\max_{|a|\leq1}(-ap)=|p|$，故在上述每个光滑点都有 $-V_t+|V_x|=0$。

</div>
