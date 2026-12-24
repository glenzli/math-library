# 第一百七十八章　真度量中的 Lipschitz 截断与一致逼近

紧支连续函数可以把局部信息限制在某个紧集附近，而 Lipschitz 函数还提供了统一的距离变化控制。若度量为真，则不仅可以从距离函数直接构造紧支截断，还能把无穷远消失的任意连续实函数一致逼近为紧支 Lipschitz 函数。本章给出显式截断和下确界逼近公式，并逐步核对它们的连续性、支集与误差。

## 178.1 到紧集的距离和尺度明确的截断

设 $(X,d)$ 为非空真度量空间，$C\subseteq X$ 为非空紧集。定义
$$
d(x,C)=\inf_{z\in C}d(x,z).
$$
对任意 $x,y$，由三角不等式对 $z\in C$ 有 $d(x,z)\le d(x,y)+d(y,z)$，对 $z$ 取下确界并交换 $x,y$ 得
$$
|d(x,C)-d(y,C)|\le d(x,y).
\tag{178.1}
$$
故距离函数为1-Lipschitz。对 $\delta>0$，定义
$$
u(x)=\max\left(0,1-\frac{d(x,C)}{\delta}\right).
\tag{178.2}
$$
则 $0\le u\le1$，在 $C$ 上 $u=1$，且 Lipschitz 常数至多 $1/\delta$，因为标量函数 $s\mapsto\max(0,1-s/\delta)$ 在 $[0,\infty)$ 上为 $1/\delta$-Lipschitz。

**命题178.1。** $u$ 的支集紧且包含于闭的 $\delta$-邻域 $\{x:d(x,C)\le\delta\}$。若 $U\supset C$ 为开集，还可以选择 $\delta>0$ 使支集包含于 $U$。

**证明。** $u(x)\ne0$ 蕴含 $d(x,C)<\delta$，由距离函数连续性，其非零集合的闭包包含于闭 $\delta$-邻域。选定 $c_0\in C$。紧集 $C$ 有界，故存在 $R$ 使 $C\subseteq\overline B_d(c_0,R)$。若 $d(x,C)\le\delta$，由于 $z\mapsto d(x,z)$ 在紧集 $C$ 上取到最小值，取 $z_0\in C$ 使 $d(x,z_0)\le\delta$，则
$$
d(x,c_0)\le d(x,z_0)+d(z_0,c_0)\le\delta+R.
$$
所以闭 $\delta$-邻域是紧闭球的闭子集，自身紧；支集是该紧集的闭子集，也紧。

若 $U=X$，任取 $\delta>0$ 即可。否则 $F=X\setminus U$ 为非空闭集，距离函数 $d(x,F)$ 仍为1-Lipschitz，且对每个 $x\in C$ 为正，因为 $C\cap F=\varnothing$ 且 $F$ 闭。由 $C$ 紧，此函数在 $C$ 的最小值 $\eta$ 严格为正。选 $0<\delta<\eta$，则不存在 $z\in F$ 使 $d(z,C)\le\delta$，因为任意 $x\in C$ 都有 $d(z,x)\ge d(x,F)\ge\eta$。故闭 $\delta$-邻域以及支集均包含于 $U$。$\square$

若 $C=\varnothing$，可以直接以零函数为截断，不必定义到空集的距离函数。这样的边界处理确保下文算法也适用于零函数。

## 178.2 紧支连续函数的一致连续性

记 $C_c(X)$ 为紧支实值连续函数，$C_0(X)$ 为无穷远消失的实值连续函数，即对每个 $\varepsilon>0$，$\{x:|f(x)|\ge\varepsilon\}$ 都紧。由第130章，$C_c(X)$ 在 $C_0(X)$ 中关于一致范数稠密。

**命题178.2。** 真度量空间上的每个 $f\in C_c(X)$ 都有界且一致连续。

**证明。** 若 $f=0$ 显然。否则记其非空紧支集为 $C$。$f$ 在 $C$ 上连续，故有界，而在 $X\setminus C$ 上为零，所以全局有界。取闭的1-邻域 $K=\{x:d(x,C)\le1\}$，由命题178.1的证明它紧。$f$ 在 $K$ 上连续，故一致连续。给定 $\varepsilon>0$，取 $0<\delta<1$ 足够小，使 $x,y\in K$、$d(x,y)<\delta$ 时有 $|f(x)-f(y)|<\varepsilon$。现在任取 $X$ 中距离小于 $\delta$ 的两点：如果两点都在 $C$ 外，那么两函数值均为零；否则至少一点在 $C$ 中，另一点因距离小于1而在 $K$ 中，因此二者均在 $K$，可以应用前述估计。故一致连续性在整个 $X$ 上成立。$\square$

这一证明说明了在非紧空间上使用紧性时应当检查哪些点落入紧集。只说“支集紧，所以函数一致连续”还需要说明支集周围的点也受适当估计控制。

## 178.3 距离下确界构造 Lipschitz 逼近

设 $f:X\to\mathbb R$ 为有界且一致连续函数，取 $M=\sup_x|f(x)|<\infty$。对于实数 $L>0$，定义
$$
g_L(x)=\inf_{y\in X}\bigl(f(y)+L d(x,y)\bigr).
\tag{178.3}
$$
下确界不必在某个 $y$ 处达到，但它为有限实数，因为表达式至少为 $-M$，且选 $y=x$ 时等于 $f(x)\le M$。因此 $-M\le g_L(x)\le f(x)\le M$。

**定理178.3。** 函数 $g_L$ 为 $L$-Lipschitz，且当 $L\to+\infty$ 时在 $X$ 上一致趋于 $f$。

**证明。** 对固定的 $x,x'$ 和所有 $y$，有
$$
f(y)+L d(x,y)\le f(y)+L d(x',y)+L d(x,x').
$$
两边取关于同一个变量 $y$ 的下确界，得 $g_L(x)\le g_L(x')+L d(x,x')$；交换 $x,x'$，即得 Lipschitz 性。

给定 $\varepsilon>0$，一致连续性给 $\delta>0$，使 $d(x,y)<\delta$ 时 $f(y)\ge f(x)-\varepsilon$。若距离小于 $\delta$，则 (178.3) 的表达式也至少为 $f(x)-\varepsilon$。若距离不小于 $\delta$ 且 $L\delta\ge2M$，则
$$
f(y)+L d(x,y)\ge-M+L\delta\ge M\ge f(x).
$$
所以对所有 $y$，该表达式至少为 $f(x)-\varepsilon$。取下确界即得 $f(x)-\varepsilon\le g_L(x)\le f(x)$，并且 $\delta$、$L$ 的选择均不依赖 $x$，一致收敛成立。$\square$

值得注意，此定理本身不要求 $X$ 真度量，甚至不要求完备。真正用到真度量的是在紧集附近构造具有紧支集的 Lipschitz 截断以及保证紧支连续函数一致连续的上述步骤。

## 178.4 紧支 Lipschitz 函数的稠密性

**定理178.4。** 在任意非空真度量空间上，紧支 Lipschitz 实函数集合关于一致范数在 $C_0(X)$ 中稠密。

**证明。** 给定 $f\in C_0(X)$ 及 $\varepsilon>0$，由第130章先取 $h\in C_c(X)$，使 $\|f-h\|_\infty<\varepsilon/2$。若 $h=0$，零函数即满足要求。否则令 $C=\operatorname{supp}h$，由命题178.2，$h$ 有界且一致连续。定理178.3给一个有界 $L$-Lipschitz 函数 $g_L$，使 $\|h-g_L\|_\infty<\varepsilon/2$（可取更小误差参数）。

再用命题178.1构造紧支 Lipschitz 截断 $u:X\to[0,1]$，在 $C$ 上为1。令 $q=ug_L$。由于 $g_L$、$u$ 均有界且 Lipschitz，乘积也 Lipschitz：若 $u$ 的 Lipschitz 常数为 $L_u$，则
$$
|u(x)g_L(x)-u(y)g_L(y)|
\le (L+\|g_L\|_\infty L_u)d(x,y).
$$
并且 $\operatorname{supp}q\subseteq\operatorname{supp}u$，前者闭、后者紧，所以 $q$ 有紧支集。由 $uh=h$（支集上 $u=1$，外部 $h=0$），
$$
\|q-h\|_\infty=\|u(g_L-h)\|_\infty
\le\|g_L-h\|_\infty<\varepsilon/2.
$$
故 $\|q-f\|_\infty<\varepsilon$。这证明了稠密性。$\square$

这个近似过程先通过连续截断保存核心信息，再给函数变化率找到上界，最后恢复紧支集。它只保证任意要求精度下存在某个 Lipschitz 近似，并不意味着原函数一定 Lipschitz，也不承诺一个统一的 Lipschitz 常数适用于所有函数或所有精度。

## 习题

<div data-mb-exercise="ch178-ex01">

**178.1** 对实直线的通常真度量，令 $C=[-1,1]$、$\delta=1$，写出式 (178.2) 的分段形式，求支集并给出 Lipschitz 常数的上界。

</div>

<div data-mb-exercise="ch178-ex02">

**178.2** 证明真度量空间中任意两个非空不交紧集 $C,D$ 之间的距离下确界严格大于0，并构造一个在 $C$ 上为一、在 $D$ 上为零的紧支 Lipschitz 函数。

</div>

<div data-mb-exercise="ch178-ex03">

**178.3** 设 $f$ 是有界的 $L_0$-Lipschitz 实函数，证明当 $L\ge L_0$ 且 $L>0$ 时，(178.3) 得到的 $g_L$ 恰等于 $f$。

</div>

<div data-mb-exercise="ch178-ex04">

**178.4** 取 $X=\mathbb R$，$f(x)=e^{-|x|}$，定义 $u_R(x)=\max(0,\min(1,R+1-|x|))$（$R>0$），证明 $u_R f$ 紧支 Lipschitz，且误差不超过 $e^{-R}$。

</div>

<div data-mb-exercise="ch178-ex05">

**178.5** 在非空一致离散的真度量空间中（不同点距离至少 $\eta>0$），证明每个有界函数都是 Lipschitz，并解释为何每个紧支函数此时便自动为 Lipschitz。

</div>
