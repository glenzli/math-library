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

## 第三章　在值函数的折角上怎样检验方程

<div data-mb-solution="sol-det-opt-03-01" data-mb-for="det-opt-03-01">

**3.1** 在点 $(\tau_0,\tau_0)$ 附近，$\tau_0>0$ 保证 $x>0$，且上方截断 $2$ 不起作用，所以函数局部为 $\max\{0,x-\tau\}$。沿穿过该点的方向 $(1,1)$，它一直等于零。任一上方或下方测试在此方向的导数都必须为零。因此测试梯度 $(\phi_\tau,\phi_x)=(-\mu,\mu)$，其中 $\mu=\phi_x$。取 $\tau=\tau_0$ 及 $x=\tau_0+h$，下方测试在 $h>0$ 时给 $\mu\leq1$，在 $h<0$ 时给 $\mu\geq0$。反过来，$0\leq\mu\leq1$ 时 $\phi=\mu(x-\tau)$ 确实从下方贴合。上方测试在这两侧会同时要求 $\mu\geq1$ 与 $\mu\leq0$，所以不存在。每个下方测试都给 $\phi_\tau+|\phi_x|=-\mu+|\mu|=0$，故该点满足黏性条件。

</div>

<div data-mb-solution="sol-det-opt-03-02" data-mb-for="det-opt-03-02">

**3.2** 所有动作产生同一条轨迹，故

$$
V(t,x)=\int_t^T k(s)\,ds+g(x+(T-t)b),\qquad H(t,x,p)=-b\cdot p-k(t).
$$

令 $\phi$ 在某个内点 $(t,x)$ 接触 $V$。沿 $s\mapsto(s,x+(s-t)b)$，终端参数恒为 $x+(T-t)b$，所以 $V$ 的复合函数对 $s$ 可微，导数在 $s=t$ 为 $-k(t)$。测试差的复合函数在那里取局部极值，导数为零，故 $\phi_t(t,x)+b\cdot D_x\phi(t,x)=-k(t)$。代入 $H$ 得 $-\phi_t+H=0$，上方和下方测试均通过。

</div>

<div data-mb-solution="sol-det-opt-03-03" data-mb-for="det-opt-03-03">

**3.3** 令 $e(t)=\delta+\varepsilon(T-t)$。若 $\phi$ 从上方贴住 $W-e$，则 $\phi+e$ 从上方贴住 $W$，两者空间梯度相同，而 $(\phi+e)_t=\phi_t-\varepsilon$。将后者用于假设，得到 $-\phi_t+H\leq0$，故 $W-e$ 是次解。若 $\phi$ 从下方贴住 $W+e$，则 $\phi-e$ 从下方贴住 $W$，且 $(\phi-e)_t=\phi_t+\varepsilon$，得到 $-\phi_t+H\geq0$，故 $W+e$ 是上解。终端误差界给 $W(T,\cdot)-e(T)\leq g\leq W(T,\cdot)+e(T)$。两次应用比较定理，得 $W-e\leq V\leq W+e$。

</div>

<div data-mb-solution="sol-det-opt-03-04" data-mb-for="det-opt-03-04">

**3.4** 写 $h=T-t$。若 $h>0$，到终点 $z\in[x-h,x+h]$ 的任何轨迹均有 $\int_t^T|a(s)|\,ds\geq\left|\int_t^T a(s)\,ds\right|=|z-x|$，而常值控制 $(z-x)/h$ 取等。$h=0$ 时只有终点 $x$，成本也是零。对 $|x|\leq2$，把任一可达终点投影到连接 $0$ 和 $x$ 的闭区间，可以使 $|z-x|$ 与 $g(z)$ 都不升高。投影点仍可达，因为它与 $x$ 的距离没有增大。令 $m=|x|$，投影后的终点绝对值 $r$ 可以在 $[(m-h)_+,m]$ 中任选，此时总成本为 $r+\lambda(m-r)$。若 $\lambda\geq1$，取 $r=m$ 达到最低成本 $m$。若 $0\leq\lambda<1$，取 $r=(m-h)_+$，得到 $m-(1-\lambda)\min\{m,h\}$。这两种情形合写为

$$
V(t,x)=|x|-(1-\lambda)_+\min\{|x|,T-t\},\qquad |x|\leq2 .
$$

对任意 $p\in\mathbb R$，固定 $|a|$ 后可选动作符号使 $-ap=|a||p|$。再令 $|a|$ 在 $[0,1]$ 中最大化 $(|p|-\lambda)|a|$，得 $H(t,x,p)=(|p|-\lambda)_+$。

</div>

<div data-mb-solution="sol-det-opt-03-05" data-mb-for="det-opt-03-05">

**3.5** 推论 1.4 确保每个 $\mathcal T_hg$ 是有界 Lipschitz 函数，所以可以迭代。对时长 $r+s$ 的问题在时刻 $r$ 剪开。动力学与运行成本不随时间改变，从交接状态出发的后半段恰是长度 $s$ 的同类问题，其值为 $\mathcal T_sg$。因此前半段的动态规划值便是 $\mathcal T_r(\mathcal T_sg)$，与 $\mathcal T_{r+s}g$ 相同。若 $r=0$ 或 $s=0$，恒等式由 $\mathcal T_0$ 的定义给出。对任意控制，点态有序的两个终值保持成本排序，取下确界仍保序。若终值之差至多 $\Delta=\|g-\widetilde g\|_\infty$，同一控制的总成本之差也至多 $\Delta$。从两侧取下确界，再对初态取上确界，就得到收缩估计。

</div>

## 第四章　只改一小段动作，终点的变化从哪里来

<div data-mb-solution="sol-det-opt-04-01" data-mb-for="det-opt-04-01">

**4.1** 由命题证明已有 $\|z_h\|_\infty\leq C_Xh$。若 $D_xf$ 对状态的 Lipschitz 常数为 $L_{D f}$，则对相同动作，沿连接 $X^*(s)$ 与 $X_h(s)$ 的线段积分导数，余项至多 $\tfrac12 L_{D f}\|z_h(s)\|^2$。$D_x\ell$ 的对应常数给同型估计。故在针刺区间外，两个余项的全程积分均为 $O(h^2)$。在针刺区间内，余项点态分别至多 $2L_f C_Xh$ 和 $2L_\ell C_Xh$，区间长度为 $h$，贡献仍为 $O(h^2)$。终端 Taylor 余项至多 $\tfrac12\operatorname{Lip}(Dg)\|z_h(T)\|^2$。乘上有界伴随、加总这些误差，得到整条成本展开的误差为 $O(h^2)$。

</div>

<div data-mb-solution="sol-det-opt-04-02" data-mb-for="det-opt-04-02">

**4.2** 仍有 $|X(1)|\leq1$，故 $g(X(1))=\lambda X(1)$。目标恰等于 $\int_0^1(2s-2+\lambda)a(s)\,ds$。令 $s_*=(2-\lambda)/2$。当 $0\leq\lambda\leq2$，局部系数在 $s_*$ 之前为负、之后为正，故最优动作分别为 $1,-1$，在切换点可任选。最小成本为

$$
-\int_0^1 |2s-2+\lambda|\,ds=-\frac{(2-\lambda)^2+\lambda^2}{4}.
$$

后一等式由两个三角形的面积得到。当 $\lambda=0$，$s_*=1$，所以全程几乎处处取 $1$。当 $\lambda=2$，$s_*=0$，几乎处处取 $-1$。若 $\lambda>2$，系数全程为正，最优动作为 $-1$，成本为 $-(\lambda-1)$。任何最优控制都遵循相应的点态极小动作几乎处处，因为目标与最小值之差是一个非负函数的积分。

</div>

<div data-mb-solution="sol-det-opt-04-03" data-mb-for="det-opt-04-03">

**4.3** $\Phi'(z)=1+z^2>0$，且 $\Phi$ 严格递增并把 $\mathbb R$ 映到 $\mathbb R$。链式法则给 $\tfrac{d}{ds}\Phi(X(s))=a(s)$ 几乎处处，故

$$
\Phi(X(s))=\Phi(x)+\int_t^s a(q)\,dq .
$$

$g$ 亦严格递增，所以令 $a=-1$ 使终点最小。最优终点为 $z_*=\Phi^{-1}(\Phi(x)-(T-t))$，最低成本为 $\arctan z_*$。对任意控制，$b(s)=0$，且

$$
A(s)=-\frac{a(s)\Phi''(X(s))}{\Phi'(X(s))^2},\qquad
\frac{d}{ds}\Phi'(X(s))=-A(s)\Phi'(X(s))
$$

几乎处处。于是 $p(s)=g'(X(T))\,\Phi'(X(s))/\Phi'(X(T))$ 满足终端条件和伴随方程，由唯一性就是所求伴随。

</div>

<div data-mb-solution="sol-det-opt-04-04" data-mb-for="det-opt-04-04">

**4.4** 对 $a=0$，终态为 $0$，成本为 $1$。对 $a=1$，终态为 $\pi$，成本为 $-1$。两控制的终端梯度都是 $-\sin(X(T))=0$，且因 $f,\ell$ 与状态无关，两个伴随均恒为零。因此 $\mathcal P=p\,a=0$ 对所有动作成立，两条控制都满足必要条件。由于实余弦的最小值为 $-1$，后一控制已经达到可行的最小成本。

</div>

<div data-mb-solution="sol-det-opt-04-05" data-mb-for="det-opt-04-05">

**4.5** 任取另一可行控制 $a$ 和轨迹 $X$，写 $z=X-X^*$。速度界给 $X(s)\in K$，且 $z(t)=0$。因为两个状态方程都几乎处处成立，

$$
\begin{aligned}
J(t,x;a)-J(t,x;a^*)&=g(X(T))-g(X^*(T))\\
&\quad+\int_t^T\bigl(\mathcal P(s,X(s),p(s),a(s))
-\mathcal P(s,X^*(s),p(s),a^*(s))-p(s)\cdot z'(s)\bigr)\,ds .
\end{aligned}
$$

由两项支撑不等式及 $D_x\mathcal P(s,X^*(s),p(s),a^*(s))=-p'(s)$，右侧至少为

$$
p(T)\cdot z(T)-\int_t^T\bigl(p'(s)\cdot z(s)+p(s)\cdot z'(s)\bigr)\,ds
=p(t)\cdot z(t)=0 .
$$

等式来自绝对连续函数的乘积法则。所以任意可行控制的成本都不低于 $a^*$。

</div>

## 第五章　多少次换挡足以逼近连续控制

<div data-mb-solution="sol-det-opt-05-01" data-mb-for="det-opt-05-01">

**5.1** 写 $\tau=mh$。若有 $k$ 段取动作 $1$，其余 $m-k$ 段取 $-1$，终态为

$$
x+kh-(m-k)h=x-\tau+2kh,\qquad k=0,1,\ldots,m .
$$

每个整数 $k$ 都可以通过选择相应数量的正动作实现。连续时间问题在 $y\in[x-\tau,x+\tau]$ 时可达零误差，因为先取正动作 $(y-x+\tau)/2$ 时间，再取负动作走完余下的时间，恰好到 $y$。目标 $y$ 位于两个相邻离散终点之间或恰好在离散终点上。离散间距为 $2h$，故存在距 $y$ 不超过 $h$ 的离散终点，带截断的目标误差也至多 $h$。两值均非负，因此离散值相对真实值的差在 $[0,h]$ 内。

</div>

<div data-mb-solution="sol-det-opt-05-02" data-mb-for="det-opt-05-02">

**5.2** 真实终点为 $\int_0^1 s\,ds=1/2$。左端 Euler 添加 $h(jh)$，$j=0,\ldots,m-1$，故 $Y_m=h^2m(m-1)/2=(1-h)/2$。真实成本减离散成本为

$$
\arctan(1/2)-\arctan((1-h)/2).
$$

在 $[0,1/2]$ 上，$\arctan$ 的导数在 $[4/5,1]$ 内。两个终点之差是 $h/2$，故成本差在 $[2h/5,h/2]$ 内。

</div>

<div data-mb-solution="sol-det-opt-05-03" data-mb-for="det-opt-05-03">

**5.3** 只有在 $\theta$ 与 $kh$ 之间，两个控制取不同动作，且动作之差的绝对值为 $2$。所以 $\|a-a^h\|_{L^1}=2|\theta-kh|\leq h$。原终点是 $x+2\theta-1$，网格控制的终点是 $x+2kh-1$。于是后者减前者的有号误差为 $2(kh-\theta)$，绝对值与上述 $L^1$ 距离相同。当 $\theta$ 正好在两个网格时刻正中，任取其中之一均符合此界。

</div>

<div data-mb-solution="sol-det-opt-05-04" data-mb-for="det-opt-05-04">

**5.4** 若各段选择索引 $j_1,\ldots,j_m\in\{0,\ldots,2q\}$，终点为 $x-1+(j_1+\cdots+j_m)/(mq)$。反过来，对每个整数 $k\in[0,2mq]$，写成 $k=2q\ell+r$，其中 $0\leq r<2q$。先取 $\ell$ 个索引等于 $2q$，若 $r>0$ 再取一个索引等于 $r$，其余取零。若 $\ell=m$ 必有 $r=0$，因此总能用 $m$ 段实现。由此得到所述格点。真实问题可以取常动作 $y-x$ 到达 $y$，所以真实值为零；最接近 $y$ 的离散格点距它至多 $1/(2mq)$，于是离散值与真实值之差至多 $1/(2mq)$。

</div>

<div data-mb-solution="sol-det-opt-05-05" data-mb-for="det-opt-05-05">

**5.5** 时间连续模可取 $\omega_f(h)\leq L_{f,t}h$、$\omega_\ell(h)\leq L_{\ell,t}h$，所以命题 5.3 中

$$
E_h\leq \tau e^{L_f\tau}(L_{f,t}+L_f M_f)h .
$$

代入成本界可取

$$
K=(L_g+\tau L_\ell)\tau e^{L_f\tau}(L_{f,t}+L_f M_f)
+\tau(L_{\ell,t}+L_\ell M_f).
$$

这个常数控制的是同一条分段常值控制下，把真实轨迹的积分与终端读数换成 Euler 轨迹和左端求和的误差。它没有量化任意可测近优控制改成分段常值控制的误差。

</div>

## 第六章　车停在两个格点之间，下一步怎样计价

<div data-mb-solution="sol-det-opt-06-01" data-mb-for="det-opt-06-01">

**6.1** 对任一坐标 $i$，权重乘积允许先对其余坐标求和，得到 $\sum_\epsilon w_\epsilon\epsilon_i=\theta_i$，因为其余各坐标的两个权重和为 $1$。故

$$
\sum_\epsilon w_\epsilon z_\epsilon=\delta(k+\theta)=y.
$$

于是 $\sum_\epsilon w_\epsilon(b\cdot z_\epsilon+c)=b\cdot y+c$，即插值精确。公共面上的公式由两边相同的顶点权重给出，结论也适用于立方体边界。

</div>

<div data-mb-solution="sol-det-opt-06-02" data-mb-for="det-opt-06-02">

**6.2** 单步从 $z=0$ 出发，后继为 $a\in[0,1]$。只用时间网格时，选择 $a=1/3$ 得到成本 $0$，是最小值。状态格点表在 $0$ 和 $1$ 的终值分别为 $1/3$ 和 $2/3$。因此在整个动作可达区间 $[0,1]$ 上，线性插值是 $(1-a)/3+2a/3=(1+a)/3$，由 $a=0$ 取得最小值 $1/3$。网格终值没有在真正的折点 $1/3$ 处取样，所以插值后的最低成本较高。

</div>

<div data-mb-solution="sol-det-opt-06-03" data-mb-for="det-opt-06-03">

**6.3** 记两张表第 $j$ 层的最大范数距离为 $d_j$。在相同先前格点与相同动作下，首步运行成本差至多 $h e_j$，后继点相同，后续插值值之差由命题 6.1 控制在 $d_{j+1}$ 内。取两侧最小值可得 $d_j\leq h e_j+d_{j+1}$。由 $d_m\leq b$ 逐步倒推，得到 $d_0\leq b+h\sum_{j=0}^{m-1}e_j$。

</div>

<div data-mb-solution="sol-det-opt-06-04" data-mb-for="det-opt-06-04">

**6.4** 对每个顶点 $z_\epsilon$，从 $y$ 作一阶 Taylor 展开。沿连接线段积分二阶导数，余项绝对值至多 $\tfrac12M\|z_\epsilon-y\|^2$。对展开加权求和，习题 6.1 中的 $\sum_\epsilon w_\epsilon z_\epsilon=y$ 使一阶项抵消。再按坐标求平方距离的权平均，得到

$$
\sum_\epsilon w_\epsilon \|z_\epsilon-y\|^2
=\delta^2\sum_{i=1}^d\bigl[(1-\theta_i)\theta_i^2+\theta_i(1-\theta_i)^2\bigr]
=\delta^2\sum_{i=1}^d\theta_i(1-\theta_i)\leq d\delta^2/4.
$$

因此插值误差不超过 $Md\delta^2/8$。若所有 $W_j^D$ 都有统一的 Hessian 界 $M$，每层误差增长项可改为 $Md\delta^2/8$，第 $0$ 层再进行一次插值，总状态误差至多 $(m+1)Md\delta^2/8$。当 $\delta^2/h\to0$ 时这项趋零。

</div>

<div data-mb-solution="sol-det-opt-06-05" data-mb-for="det-opt-06-05">

**6.5** 从任一格点 $z$ 出发，正动作的后继为 $z+\delta/2$，两个插值顶点 $z,z+\delta$ 的权重均为 $1/2$。负动作同样给出 $z-\delta,z$ 两个顶点。这两个动作一起使下一层依赖集从当前每个格点增加左邻、原点和右邻。初层依赖集为 $\{0\}$。如果第 $j$ 层为 $\{k\delta:-j\leq k\leq j,\ k\in\mathbb Z\}$，则下一层的三个平移的并恰好是 $\{k\delta:-(j+1)\leq k\leq j+1,\ k\in\mathbb Z\}$，其中每个格点都来自某个正权插值。因此归纳得第 $j$ 层正好需要 $2j+1$ 个格点。

</div>
