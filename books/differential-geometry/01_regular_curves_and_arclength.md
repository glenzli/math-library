# 第一章　正则曲线与弧长

从 $(0,0)$ 到 $(1,0)$，可以有两种走法：
$$
\alpha(t)=(t,0),\qquad
\beta(t)=\left(\frac{t+t^2}{2},0\right),\qquad 0\le t\le 1.
$$
两种走法的横坐标都从 $0$ 严格递增到 $1$，所以画在纸上是同一条线段，而且都没有折返。但横坐标对 $t$ 的导数分别是 $1$ 和 $\frac12+t$：第一种走法匀速，第二种先比它慢，后来比它快。单看画出的线段，无法分辨这两种走法。因此，我们把曲线看成一个给出位置的映射，而不只是平面或空间里的点集。

## 1.1　同一条线段，不同的走法

以下取 $n\ge 1$，用 $\langle\cdot,\cdot\rangle$ 表示 $\mathbb R^n$ 的 Euclidean 内积，用 $\|\cdot\|$ 表示相应的范数。参数区间 $I\subset\mathbb R$ 至少含两个点，可以有端点，也可以无界。区间内的导数按通常方式计算；若端点属于区间，就用从区间内部取得的单侧导数。

**定义 1.1（正则曲线、速度与单位切向）**　设 $\gamma:I\to\mathbb R^n$ 连续，且各坐标函数都有连续的一阶导数，称 $\gamma$ 为 $C^1$ 曲线。向量 $\gamma'(t)$ 称为参数 $t$ 处的**速度向量**，其模
$$
v_\gamma(t)=\|\gamma'(t)\|
$$
称为**速率**。若对每个 $t\in I$ 都有 $v_\gamma(t)>0$，则称 $\gamma$ 为 $C^1$ **正则曲线**。此时
$$
T_\gamma(t)=\frac{\gamma'(t)}{v_\gamma(t)}
$$
称为参数 $t$ 处的**单位切向**。

速率确实是由近距离的位置变化得到的量：当 $h\to0$ 且 $t+h\in I$ 时，
$$
\frac{\|\gamma(t+h)-\gamma(t)\|}{|h|}
=\left\|\frac{\gamma(t+h)-\gamma(t)}{h}\right\|
\longrightarrow v_\gamma(t).
$$
正则性排除的是某一刻速度为零，并不排除曲线回到曾经经过的位置。单位切向也随参数给出：要问的是经过该位置的这一次朝哪个方向走。

## 1.2　把短弦加起来

拿直尺量一段弯路，能直接量出的是两点之间的弦。沿参数顺序多取一些点，再把相邻点间的弦长相加，便能避免把不同方向的位移互相抵消。由于短时间内的位移近似于速度向量乘以参数增量，这些弦长之和应当与速率的积分有关。

**定义 1.2（弧长）**　设 $\gamma:I\to\mathbb R^n$ 为 $C^1$ 曲线，且 $a,b\in I$、$a\le b$。定义参数段 $[a,b]$ 上的弧长为
$$
L_\gamma[a,b]=\int_a^b v_\gamma(t)\,dt.
$$
速率连续，所以积分存在；这里不要求曲线正则。当 $a=b$ 时，长度为零。整个区间 $I$ 上的长度定义为所有 $L_\gamma[a,b]$ 的上确界，允许取 $+\infty$。若 $I$ 本身是闭有界区间，由于速率非负，直接对整个区间积分即可。

**命题 1.1（折线对弧长的逼近）**　设 $\gamma$ 为 $C^1$ 曲线，$[a,b]\subset I$，且 $a<b$。对任意分割 $P$：$a=t_0<t_1<\cdots<t_m=b$，记
$$
\ell(P)=\sum_{i=1}^m\|\gamma(t_i)-\gamma(t_{i-1})\|.
$$
则 $L_\gamma[a,b]=\sup_P\ell(P)$；而且当分割的最长小段趋于零时，$\ell(P)$ 趋于 $L_\gamma[a,b]$。

**证明**　设 $a\le u\le v\le b$。逐坐标应用微积分基本定理，有 $\gamma(v)-\gamma(u)=\int_u^v\gamma'(t)\,dt$。对 $[u,v]$ 上连续的向量函数 $g$，有
$$
\left\|\int_u^v g(t)\,dt\right\|\le \int_u^v\|g(t)\|\,dt .
$$
若左边的积分向量非零，取沿它的单位向量 $e$，则左边等于 $\int_u^v\langle e,g(t)\rangle\,dt$，由内积不等式得到所需估计；积分向量为零时，不等式也成立。取 $g=\gamma'$，在分割的每一小段上应用此式并相加，得到 $\ell(P)\le L_\gamma[a,b]$。

反过来，给定 $\varepsilon>0$。$\gamma'$ 在闭区间 $[a,b]$ 上一致连续，故可取 $\delta>0$，使得当 $u,t\in[a,b]$ 且 $|t-u|<\delta$ 时，$\|\gamma'(t)-\gamma'(u)\|<\varepsilon$。若小段 $[u,v]$ 的长度小于 $\delta$，则
$$
\|\gamma(v)-\gamma(u)-(v-u)\gamma'(u)\|
\le \varepsilon(v-u).
$$
同时，范数的反三角不等式给出 $|v_\gamma(t)-v_\gamma(u)|<\varepsilon$，从而
$$
\int_u^v v_\gamma(t)\,dt\le (v-u)v_\gamma(u)+\varepsilon(v-u).
$$
短弦的长度至少是 $(v-u)v_\gamma(u)-\varepsilon(v-u)$。因此，对每小段长度都小于 $\delta$ 的分割，
$$
0\le L_\gamma[a,b]-\ell(P)\le 2\varepsilon(b-a).
$$
这样的分割总能取到，而 $\varepsilon$ 可以任意小。这既给出了上确界，也证明了折线长度的收敛。

## 1.3　换一只钟，长度会变吗？

开头的两种走法可以用同一套位置记录来描述：把第二种走法在时刻 $t$ 的位置，看成第一种走法在时刻 $\frac{t+t^2}{2}$ 的位置。一般地，我们用一个映射把新钟的读数换算成旧钟的读数。

**定义 1.3（微分同胚重参数化）**　设 $J,I$ 为参数区间。若 $\phi:J\to I$ 是双射，且 $\phi$ 与 $\phi^{-1}$ 都是 $C^1$，称 $\phi$ 为 $C^1$ **微分同胚**。对曲线 $\gamma:I\to\mathbb R^n$，称 $\widetilde\gamma=\gamma\circ\phi:J\to\mathbb R^n$ 为它的一个 $C^1$ 微分同胚重参数化。

本节用到的链式法则是：若 $\phi$ 在 $u$ 处可微，$f:I\to\mathbb R^n$ 在 $\phi(u)$ 处可微，且 $\phi$ 的值落在 $I$ 中，则
$$
(f\circ\phi)'(u)=f'(\phi(u))\phi'(u).
$$
向量情形逐坐标应用一元链式法则；在区间的端点，按区间内允许的增量取极限。

对 $\phi^{-1}\circ\phi$ 应用链式法则，得到 $(\phi^{-1})'(\phi(u))\phi'(u)=1$。因此，微分同胚的导数处处非零。由连续性和介值定理，它在整个区间上同号；再由中值定理，$\phi$ 或严格递增，或严格递减。对任意 $C^1$ 参数映射 $\phi$，链式法则都给出
$$
v_{\widetilde\gamma}(u)=v_\gamma(\phi(u))\,|\phi'(u)|.
$$
所以微分同胚保持正则性。对正则曲线，递增换参保留相应时刻的单位切向，递减换参则将它变为 $-T_\gamma(\phi(u))$。

积分换元用的是如下版本：若 $g:I\to\mathbb R$ 连续，$\phi:[c,d]\to I$ 为 $C^1$，则
$$
\int_c^d g(\phi(u))\phi'(u)\,du
=\int_{\phi(c)}^{\phi(d)}g(t)\,dt.
$$
右边是有向积分，上下限反序时取负。公式本身不要求 $\phi$ 单调：对 $g$ 的原函数与 $\phi$ 的复合应用链式法则，再用微积分基本定理即可。单调性在下面用来处理速率公式里的绝对值。

**命题 1.2（单调重参数化下的弧长不变性）**　设 $\gamma:I\to\mathbb R^n$ 为 $C^1$ 曲线，$\phi:J\to I$ 为单调的 $C^1$ 映射，$\widetilde\gamma=\gamma\circ\phi$。对 $c,d\in J$ 且 $c\le d$，有
$$
L_{\widetilde\gamma}[c,d]
=L_\gamma\bigl[\min\{\phi(c),\phi(d)\},\,\max\{\phi(c),\phi(d)\}\bigr].
$$
特别地，$C^1$ 微分同胚重参数化保持整个参数区间上的弧长。

**证明**　若 $\phi$ 单调递增（允许相等），则差商非负，故 $\phi'\ge0$。用速率公式和换元公式，得到
$$
L_{\widetilde\gamma}[c,d]
=\int_c^d v_\gamma(\phi(u))\phi'(u)\,du
=\int_{\phi(c)}^{\phi(d)}v_\gamma(t)\,dt.
$$
若 $\phi$ 单调递减，则 $\phi'\le0$，速率积分等于 $-\int_{\phi(c)}^{\phi(d)}v_\gamma(t)\,dt$，也就是从 $\phi(d)$ 到 $\phi(c)$ 的弧长。当 $c=d$ 时，两边均为零。若 $\phi$ 是微分同胚，原参数的每个闭子区间都对应新参数的一个闭子区间，反之亦然。对这些长度取上确界，便得到整个区间的结论。

长度不变不等于正则性不变。若放宽换参条件，允许 $\phi'$ 在某一点为零，即使原曲线在那里速率为正，换参后也会出现零速点。

![同一直线段的两种位置参数函数](figures/01_reparameterization.svg)

两条曲线在参数 $t$ 上有不同的位置记录，横坐标的起点、终点和单调性相同。弧长积分对两种正则走法都给出 $1$。

## 1.4　用走过的路程作参数

既然换钟不改变同一段行程的长度，就可以反过来用长度给钟定刻度，让相等的参数增量总是对应相等的路程。若零点选在行程中间，新读数在零点以前为负；负的是读数，不是长度。

**命题 1.3（弧长参数）**　设 $\gamma:I\to\mathbb R^n$ 为 $C^1$ 正则曲线，取 $t_0\in I$，令
$$
S(t)=\int_{t_0}^t v_\gamma(u)\,du,\qquad K=S(I).
$$
则 $K$ 是区间，$S:I\to K$ 是严格递增的 $C^1$ 微分同胚。记 $\tau=S^{-1}:K\to I$，则 $\widehat\gamma(s)=\gamma(\tau(s))$ 在 $K$ 上的速率恒为 $1$。这样的新参数 $s$ 称为**弧长参数**。

**证明**　由速率的连续性和微积分基本定理，$S'(t)=v_\gamma(t)>0$，在属于 $I$ 的端点也有相应的单侧公式。若 $a<b$ 且 $a,b\in I$，速率在 $[a,b]$ 上有正的最小值，因而
$$
S(b)-S(a)=\int_a^b v_\gamma(u)\,du>0.
$$
所以 $S$ 严格递增；由介值定理，$K$ 是区间。它的左右界分别是 $t$ 趋向 $I$ 左右两端时 $S(t)$ 的极限，允许为无穷。若原区间含有对应的端点，该界值就取到；若不含，严格递增性说明该侧没有最小值或最大值，因而界值不取到。特别地，若 $I=[a,b]$ 且 $t_0=a$，则 $K=[0,L_\gamma[a,b]]$。

现在检验一维反函数的可微性。严格递增先给出反函数 $\tau$，而且它是连续的：若 $t$ 是内点，在 $t$ 两侧各取一个靠近它的点，只要 $s$ 充分接近 $S(t)$，$s$ 就夹在这两点的 $S$ 值之间，故 $\tau(s)$ 夹在这两点之间。在属于区间的端点，只需从区间内的一侧作这个比较。令 $s_*=S(t)$，则
$$
\frac{\tau(s)-\tau(s_*)}{s-s_*}
=\left(\frac{S(\tau(s))-S(t)}{\tau(s)-t}\right)^{-1}
\longrightarrow \frac{1}{v_\gamma(t)}.
$$
这里能取倒数，关键在于 $S'(t)=v_\gamma(t)\ne0$；端点处用的仍是单侧极限。所得导数 $\tau'(s)=1/v_\gamma(\tau(s))$ 连续，所以逆映射确为 $C^1$。

最后，由链式法则，
$$
\widehat\gamma'(s)
=\frac{\gamma'(\tau(s))}{v_\gamma(\tau(s))}
=T_\gamma(\tau(s)).
$$
因此速率是 $1$，任意 $s_1\le s_2$ 之间的弧长就是 $s_2-s_1$。新钟的刻度确实量出了路程。

## 1.5　直线、圆与零速点

**例 1.1（直线）**　设 $p,w\in\mathbb R^n$，$w\ne0$，在区间 $I$ 上取 $\gamma(t)=p+tw$。则 $\gamma'(t)=w$，速率恒为 $\|w\|$，单位切向恒为 $w/\|w\|$。对 $a\le b$，
$$
L_\gamma[a,b]=(b-a)\|w\|=\|\gamma(b)-\gamma(a)\|.
$$
这里短弦加起来与直接量两端之间的距离相同，因为行走方向从未改变。取 $t_0\in I$，得到 $S(t)=\|w\|(t-t_0)$。解出旧参数 $t=t_0+s/\|w\|$，所以
$$
\widehat\gamma(s)=\gamma(t_0)+s\,\frac{w}{\|w\|},\qquad s\in S(I).
$$
若 $w=0$，曲线变成常值曲线，弧长为零，$S$ 也为常值，不能用作新参数。

**例 1.2（圆）**　设 $R>0$，取 $\gamma(t)=(R\cos t,R\sin t)$，$0\le t\le 2\pi$，其中 $t$ 用弧度计。求导得
$$
\gamma'(t)=R(-\sin t,\cos t),\qquad
v_\gamma(t)=R,\qquad T_\gamma(t)=(-\sin t,\cos t).
$$
因此从角度 $a$ 走到角度 $b$（$a\le b$），弧长是 $R(b-a)$。取 $t_0=0$，则 $S(t)=Rt$，整圈长 $2\pi R$，单位速率曲线为
$$
\widehat\gamma(s)=\bigl(R\cos(s/R),R\sin(s/R)\bigr),
\qquad 0\le s\le 2\pi R.
$$
若把原参数区间改为 $[0,4\pi]$，所得点集仍是同一个圆，弧长却是 $4\pi R$：积分记录了走过两圈的行程，不是把圆上的点只数一遍。

**例 1.3（有反函数，却没有可微的反函数）**　在 $[-1,1]$ 上取 $\gamma(t)=(t^3,0)$。它的速度向量是 $(3t^2,0)$，只在 $t=0$ 处为零。取 $t_0=0$，有
$$
S(t)=\int_0^t 3u^2\,du=t^3,\qquad L_\gamma[-1,1]=2.
$$
$S$ 仍然严格递增，并把 $[-1,1]$ 映到 $[-1,1]$。但它的反函数 $\tau(s)=\sqrt[3]{s}$ 在零点的差商为
$$
\frac{\tau(s)-\tau(0)}{s}=\frac{1}{|s|^{2/3}}\qquad(s\ne0),
$$
没有有限的极限。虽然代入后恰好得到单位速率曲线 $\gamma(\tau(s))=(s,0)$，这个换参却不是 $C^1$ 微分同胚。事实上，对任何 $C^1$ 微分同胚 $\phi$ 到原区间，令 $u_0=\phi^{-1}(0)$，就有 $(\gamma\circ\phi)'(u_0)=\gamma'(0)\phi'(u_0)=(0,0)$。允许的换参无法消除这个零速点。若速率在一整段非退化区间上恒为零，$S$ 在那段上更是常值，连单射性也不再有。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1**　设 $\gamma(t)=(t,t^2)$，$t\in\mathbb R$。求速率、单位切向和以 $t_0=0$ 定出的弧长函数 $S(t)$。计算 $[-1,1]$ 上的弧长，并确定 $S(\mathbb R)$。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2**　设 $\gamma(t)=(1/t,0)$，$t\in[1,\infty)$。取 $t_0=1$，求弧长函数、新参数区间及单位速率曲线。计算整个参数区间上的弧长，并说明新参数能否取到这个长度值。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3**　设 $\gamma:I\to\mathbb R^n$ 正则，$S$ 是选定的弧长函数，$\phi:J\to I$ 为 $C^1$ 微分同胚。证明 $\gamma\circ\phi$ 的速率恒为 $1$，当且仅当存在常数 $c\in\mathbb R$ 和 $\varepsilon\in\{1,-1\}$，使得对所有 $u\in J$，
$$
S(\phi(u))=\varepsilon u+c.
$$
据此说明，通过微分同胚相联系的两个单位速率参数只能相差平移，或反向再平移。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4**　设 $\gamma(t)=(t^2,t^3)$，$-1\le t\le1$。计算以 $t_0=0$ 定出的 $S(t)$ 和整段弧长。证明 $S$ 严格递增，但 $\eta=\gamma\circ S^{-1}$ 在新参数 $0$ 处不可微。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5**　设 $\gamma:[a,b]\to\mathbb R^n$ 是正则曲线，$a<b$。证明
$$
L_\gamma[a,b]\ge\|\gamma(b)-\gamma(a)\|,
$$
并证明等号成立当且仅当 $T_\gamma$ 在 $[a,b]$ 上为常向量。

</div>
