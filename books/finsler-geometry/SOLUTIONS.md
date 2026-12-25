# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 记 $v=q-p$。由命题 1.4，在 $b=\tfrac12$ 时，
$$
d_F(p,q)=\|v\|_2+\tfrac12 v_1,
\qquad
d_F(q,p)=\|v\|_2-\tfrac12 v_1.
$$
将两式相加再除以 $2$，得到 $\|v\|_2=4$；将两式相减，得到 $v_1=3-5=-2$。因此 $v_2^2=16-4=12$，全部可能的位移是
$$
v=(-2,2\sqrt3)\qquad\text{或}\qquad v=(-2,-2\sqrt3).
$$
两者的欧氏长度都是 $4$，代入距离公式都给出所需的读数，所以都能实现。

若读数改成 $1$ 和 $5$，同样的计算给出 $\|v\|_2=3$、$v_1=-4$，与 $|v_1|\le\|v\|_2$ 矛盾，故不存在这样的点对。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 由链式法则，$(\gamma\circ\theta)'(t)=\theta'(t)\gamma'(\theta(t))$。由于 $\theta$ 非减，$\theta'(t)\ge0$，所以命题 1.2 的正齐次性给出
$$
F\bigl((\gamma\circ\theta)'(t)\bigr)
=\theta'(t)F(\gamma'(\theta(t))).
$$
这个等式也适用于 $\theta'(t)=0$。令 $H(s)=\int_0^s F(\gamma'(u))\,du$。被积函数连续，由微积分基本定理，右端恰为 $(H\circ\theta)'(t)$。积分得到
$$
L_F(\gamma\circ\theta)=H(\theta(1))-H(\theta(0))
=H(1)-H(0)=L_F(\gamma).
$$
这里没有除以 $\theta'$，因而不要求时钟一直向前走。

反向时有 $\|\bar\gamma'(t)\|_2=\|\gamma'(1-t)\|_2$，换元得到 $L_2(\bar\gamma)=L_2(\gamma)$。命题 1.4 的长度分解说明，两个方向的线性项分别为 $b(q_1-p_1)$ 和 $b(p_1-q_1)$，故
$$
L_F(\bar\gamma)-L_F(\gamma)=-2b(q_1-p_1).
$$
因此反向不一定保长度；它恰在两个端点第一坐标相同的时候保长度。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 若 $p=q$，命题 1.4 给出 $d_F(p,p)=0$ 和 $L_F(\gamma)=L_2(\gamma)$。若 $L_2(\gamma)=0$，则每段内部的连续非负函数 $\|\gamma'\|_2$ 必须恒为零：若某点取正值，连续性会使它在一个小区间上的积分为正。故 $\gamma'$ 在每段内部为零。由微积分基本定理和路径在分割点处的连续性，$\gamma$ 恒等于 $p$。反之，常值路径的长度为零。

若 $p\ne q$，记 $r=\|q-p\|_2$、$u=(q-p)/r$。全部最短路径恰为
$$
\gamma(t)=p+s(t)(q-p),
$$
其中 $s:[0,1]\to[0,1]$ 连续、分段 $C^1$、非减，且 $s(0)=0$、$s(1)=1$。

为证明必要性，设 $\gamma$ 达到 $d_F(p,q)$。由命题 1.4 的长度分解及其证明中的积分恒等式，
$$
0=L_2(\gamma)-r
=\int_0^1\bigl(\|\gamma'(t)\|_2-u\cdot\gamma'(t)\bigr)\,dt.
$$
被积函数非负，且在每段内部连续，故在每段内部恒等于零。对任意这样的 $t$，令 $a(t)=u\cdot\gamma'(t)$，则 $a(t)=\|\gamma'(t)\|_2\ge0$，且
$$
\|\gamma'(t)-a(t)u\|_2^2=\|\gamma'(t)\|_2^2-a(t)^2=0.
$$
所以 $\gamma'=a u$。逐段积分得到 $\gamma(t)=p+s(t)(q-p)$，其中 $s(t)=r^{-1}\int_0^t a(\tau)\,d\tau$。这个 $s$ 连续、分段 $C^1$ 且非减；起终点条件给出 $s(0)=0$、$s(1)=1$，所以值域包含在 $[0,1]$ 中。

为证明充分性，给定这样的 $s$，在每段内部有 $s'\ge0$。用命题 1.2 的正齐次性和逐段积分，
$$
L_F(\gamma)=\int_0^1 s'(t)F(q-p)\,dt
=F(q-p)=d_F(p,q),
$$
最后一步用的是命题 1.4。$s$ 可以在一段时间内保持常值，所以允许停顿；但 $s$ 不能减小，所以不允许折返。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 使用命题 1.9 证明中的 Hessian 公式。取 $v=\pm e_1$，则 $r=1$、$u=\pm e_1$、$F(v)=1\pm b$。对任意 $w=(w_1,w_2)$，公式变成
$$
D^2E(\pm e_1)[w,w]
=(\pm w_1+bw_1)^2+(1\pm b)w_2^2.
$$
因此两处的 Hessian 矩阵分别为
$$
D^2E(e_1)=
\begin{pmatrix}(1+b)^2&0\\0&1+b\end{pmatrix},
\qquad
D^2E(-e_1)=
\begin{pmatrix}(1-b)^2&0\\0&1-b\end{pmatrix}.
$$
当 $b$ 从下方趋于 $1$ 时，第一矩阵趋于 $\begin{pmatrix}4&0\\0&2\end{pmatrix}$，仍为正定；第二矩阵趋于零矩阵。在扣减读数的速度 $-e_1$ 处，两个坐标方向的二阶系数都趋于零。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 由命题 1.4，设 $v=q-p$，两个方向的读数为 $\|v\|_2+bv_1$ 和 $\|v\|_2-bv_1$。所以
$$
A(p,q)=\|v\|_2,\qquad
M(p,q)=\|v\|_2+b|v_1|,\qquad
m(p,q)=\|v\|_2-b|v_1|.
$$
$A$ 是欧氏距离，因而是普通度量。$M$ 显然对称，且 $M(p,q)\ge\|q-p\|_2$，只在 $p=q$ 时为零。对任意 $p,q,r$，由欧氏范数和实数绝对值各自的三角不等式，
$$
\begin{aligned}
M(p,r)
&=\|r-p\|_2+b|r_1-p_1|\\
&\le \|q-p\|_2+\|r-q\|_2
+b\bigl(|q_1-p_1|+|r_1-q_1|\bigr)\\
&=M(p,q)+M(q,r).
\end{aligned}
$$
因此 $M$ 也是普通度量。

$m$ 虽然对称，且由下界 $m(p,q)\ge(1-b)\|q-p\|_2$ 可知它能分开不同的点，却不满足三角不等式。取
$$
p=(0,0),\qquad q=(b,1),\qquad r=(0,2).
$$
有 $m(p,r)=2$，而
$$
m(p,q)+m(q,r)=2\bigl(\sqrt{1+b^2}-b^2\bigr)<2.
$$
最后的不等式来自 $1+b^2>1$，因而 $\sqrt{1+b^2}<1+b^2$。这对每个 $0<b<1$ 都成立，故 $m$ 不是普通度量。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 记 $s_+=\max\{s,0\}$。两个坐标可以独立取值。在 $[-1,2]$ 上，$ax$ 的最大值在 $a\ge0$ 时为 $2a$，在 $a<0$ 时为 $-a$。在 $[-2,1]$ 上，$by$ 的最大值在 $b\ge0$ 时为 $b$，在 $b<0$ 时为 $-2b$。因此
$$
F_K^*(a,b)=2a_++(-a)_++b_++2(-b)_+.
$$
极体由上式不超过 $1$ 给出。在每个闭象限内，它是由原点与该象限的两个轴截点围成的三角形。四个轴截点是
$$
(1/2,0),\qquad (0,1),\qquad (-1,0),\qquad (0,-1/2).
$$
原点在这些截点的凸包中，所以四个小三角形都包含在该凸包内；反过来，由极体的凸性，这个凸包也包含在极体内。四个截点分别是 $a,b,-a,-b$ 在极体上唯一取到最大值的点，故它们正是全部顶点。

对 $v=(x,y)\ne0$，令
$$
t=F_K(v)=\max\{x/2,-x,y,-y/2\}.
$$
这个公式来自 $v\in tK$ 的四个坐标界。对非零 $p=(a,b)$，由命题 2.4，等号成立恰当 $v/t$ 的两个坐标各自把对应项推到上限。具体说，$a>0$ 要求 $x=2t$，$a<0$ 要求 $x=-t$；$b>0$ 要求 $y=t$，$b<0$ 要求 $y=-2t$。系数为零的项不给对应坐标增加约束。若 $v=0$ 或 $p=0$，总取等。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 例 2.5 给出极体条件 $2a\le1$、$b\le1$、$-a-b\le1$。由命题 2.8，只须在这些条件下分别求两个线性读数的最大值。

当 $v=(2,1)$ 时，$p(v)=2a+b\le2$。点 $(1/2,1)$ 满足三个极体条件并给出 $2$，所以 $F_K(2,1)=2$。由于 $2a$ 和 $b$ 各自至多为 $1$，和要达到 $2$ 必须两项都达到 $1$，故读数唯一。

当 $v=A$ 时，$p(v)=2a\le1$。取 $a=1/2$ 后，余下两个条件恰为 $-3/2\le b\le1$。因此 $F_K(A)=1$，所有取等读数构成线段
$$
\{(1/2,b):-3/2\le b\le1\}.
$$
前一个读数要达到上限，必须同时用尽两个约束；后一个读数只要求 $2a=1$，因而整条极体边上的读数都能取等。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 分别对 $p$ 和 $-p$ 应用命题 2.4，得到可用的常数
$$
m=\max\{h_K(p),h_K(-p)\}.
$$
若 $p=0$，最小常数为零，每个 $v$ 都取等。若 $p\ne0$，在 $q=p$ 和 $q=-p$ 中选一个满足 $h_K(q)=m$ 的读数。取 $u\in M_K(q)$。由命题 2.4 的证明，$u$ 在边界上，故 $F_K(u)=1$，且 $|p(u)|=q(u)=m$。因此常数不能再小。

于是 $C(p)=m$。对 $p\ne0$，$v=0$ 总取等；$v\ne0$ 时，取等当且仅当存在 $q\in\{p,-p\}$，使 $h_K(q)=m$ 且 $v/F_K(v)\in M_K(q)$。这是因为 $|p(v)|$ 是 $p(v)$ 与 $-p(v)$ 中较大的一个，达到上界必须在同一个符号下同时达到这两级上界：
$$
q(v)\le F_K(v)h_K(q)\le F_K(v)m.
$$

例 2.7 中，$C(a,b)=\sqrt{a^2+b^2}+|a|/2$。对非零 $p=(a,b)$，记 $e=(a,b)/\sqrt{a^2+b^2}$。若 $a>0$，非零等号向量是 $c+e$ 的正倍数；若 $a<0$，是 $c-e$ 的正倍数；若 $a=0$，两个读数上限相同，两组正倍数都取等。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** $K$ 是闭圆盘与闭区间的乘积在连续映射 $(w,s)\mapsto w+(s,0)$ 下的像，所以紧。对两个这样的和作凸组合，圆盘分量仍在圆盘内，区间分量仍在 $[0,2]$ 内，故 $K$ 凸。取 $s=0$ 可知 $K$ 包含单位圆盘，因此原点在内部。

写 $p=(a,b)$。读数为 $p(w)+as$，两项可以独立最大化。圆盘项的最大值为 $\sqrt{a^2+b^2}$，区间项的最大值为 $2\max\{a,0\}$，故
$$
F_K^*(a,b)=\sqrt{a^2+b^2}+2\max\{a,0\}.
$$
若 $p\ne0$，圆盘项只在 $w=(a,b)/\sqrt{a^2+b^2}$ 时达到上限。区间项在 $a>0$ 时要求 $s=2$，在 $a<0$ 时要求 $s=0$，在 $a=0$ 时允许任意 $s\in[0,2]$。一个和要达到总上限，必须两项同时达到各自的上限，所以这些 $w+(s,0)$ 正是全部接触点。由命题 2.4，非零等号向量是这些点的任意正倍数。特别地，$p(x,y)=y$ 时，接触集是 $\{(s,1):0\le s\le2\}$。若 $v=0$ 或 $p=0$，总取等。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 在第一个矩形上，两个坐标分别取到读数上限，和为 $2|a|+|b|$；在第二个矩形上，同样得到 $|a|+2|b|$。因此
$$
h_E(a,b)=\max\{2|a|+|b|,\ |a|+2|b|\}.
$$
每个 $H$ 中的点都是 $E$ 中点的有限凸组合，其读数是对应读数的加权平均，所以不超过 $h_E(p)$。又因 $E\subset H$，故 $h_H=h_E$。

取 $u=(2,1)$、$w=(1,2)$。两者都属于 $E$，且 $u$ 的横坐标、$w$ 的纵坐标分别达到 $E$ 在对应方向的上限 $2$。因此当 $t<1$ 时，它们都不属于 $tE$，从而 $F_E(u)=F_E(w)=1$。然而 $u+w=(3,3)$：在 $tE$ 的任一个矩形里，至少有一个坐标的绝对值至多为 $t$。所以 $(3,3)\in tE$ 要求 $t\ge3$，而 $t=3$ 确实可行。于是
$$
F_E(u+w)=3>F_E(u)+F_E(w).
$$

$H$ 是两个矩形的八个角点的凸包。它是紧的，因为它是闭有界的凸组合系数集合在线性映射下的像；它也凸，并包含原点的一个邻域。由支撑函数相同及定义 2.3，有 $E^\circ=H^\circ$。命题 2.8 因而给出 $(E^\circ)^\circ=H$，不是 $E$。例如 $(u+w)/2=(3/2,3/2)$ 在 $H$ 中，却不在 $E$ 中。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 去程用 $\ell_+(u,v)=u$，回程用 $\ell_-(u,v)=-2u$。二者都不超过 $F$，并分别在总位移 $(2,0)$ 与 $(-2,0)$ 上取等，最短长度分别为 $2$ 与 $4$。将相应的 $\ell_\pm$ 沿速度积分，得到该方向的最短长度。差值 $F(\dot\gamma)-\ell_\pm(\dot\gamma)$ 非负，且在每个光滑小段内部连续，故积分为零恰在它在每个小段内部恒为零时。直接比较最大值的各项：
$$
F(u,v)=u\ \Longleftrightarrow\ |v|\le3u,\qquad
F(u,v)=-2u\ \Longleftrightarrow\ v=0,\ u\le0.
$$
所以去程的条件是 $|\dot y|\le3\dot x$，回程的条件是 $\dot y=0,\ \dot x\le0$，均在每个光滑小段内部检查。回程只能沿线段单向走，可以停留。

去程有 $\dot x\ge0$，所以 $0\le x\le2$。将不等式 $|\dot y|\le3\dot x$ 从起点积分到该点，再从该点积分到终点，并用两个端点的纵坐标都为零，得到
$$
0\le x\le2,\qquad |y|\le3\min\{x,2-x\}.
$$
反过来，满足这些条件的点可由经此点的折线到达：两段位移 $(x,y)$、$(2-x,-y)$ 都满足 $|v|\le3u$，即使其中一段为零也成立。最后，$\gamma(t)=(2t,t(1-t))$（$0\le t\le1$）是一条光滑去程最短路，因为 $|\dot y|=|1-2t|\le1<3\dot x=6$；它的像是抛物线弧，不是折线。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 记 $d=\sum_i v_i$。若有这样的 $\ell$，由命题 3.2 的次可加性和 $\ell$ 的线性性，
$$
F(d)\le\sum_i F(v_i)=\sum_i\ell(v_i)=\ell(d)\le F(d).
$$
故各步都取等。

反过来，设 $F(d)=\sum_iF(v_i)$。若 $d=0$，则所有 $F(v_i)$ 都为零，所有 $v_i$ 都是零向量，取 $\ell=0$ 即可。若 $d\ne0$，对单位球的边界点 $d/F(d)$ 使用命题 3.7 证明中的支撑结论。这里 $F$ 满足定义 3.1，故其单位球紧、凸且含 $0$ 为内点，正是该结论所需的条件。由 (3.2) 可取 $\ell\le F$ 且 $\ell(d)=F(d)$。于是
$$
\sum_i\bigl(F(v_i)-\ell(v_i)\bigr)=F(d)-\ell(d)=0.
$$
每一项都非负，因此每一项都为零。这就是所需的逐段取等。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 当 $0\le t\le1/2$ 时，正弦项非负，故 $0\le s(t)\le 1/2+1/4$；当 $1/2\le t\le1$ 时，正弦项非正，故 $1/2-1/4\le s(t)\le1$。又 $s$ 连续且 $s(0)=0$、$s(1)=1$，所以它取遍 $[0,1]$，路径的像正是 $[p,q]$。

写 $s'_+=\max\{s',0\}$、$s'_-=\max\{-s',0\}$。由正齐次性，对正速度系数用 $F(d)$，对负速度系数用 $F(-d)$，所以
$$
F(s'd)=s'_+ F(d)+s'_-F(-d).
$$
由微积分基本定理，$\int_0^1(s'_+-s'_-)\,dt=1$，从而
$$
L_F(\gamma)=F(d)+\bigl(F(d)+F(-d)\bigr)N.
$$
因为 $d\ne0$，括号内为正。按命题 3.7，最短等价于 $N=0$。由于 $s'$ 连续，这又等价于 $s'\ge0$ 处处成立。现在 $s'(t)=1+2\pi\alpha\cos(2\pi t)$ 的最小值是 $1-2\pi\alpha$，在 $t=1/2$ 取到。因此恰在 $0\le\alpha\le 1/(2\pi)$ 时最短。超过这个阈值，路线的像没有变，但在中间一段发生了回头。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 由柯西–施瓦茨不等式，
$$
F_x(v)\ge (1-c)\|v\|_2,
$$
所以它只在 $v=0$ 时取零。欧氏范数加上线性项仍是凸的、正齐次的；$\nabla\phi$ 连续保证了联合连续性。因此可以按定义 3.6 积分。

记路径的欧氏长度为 $L_{\mathrm E}(\gamma)$。链式法则在每一个光滑小段上给出 $(\phi\circ\gamma)'=\nabla\phi(\gamma)\cdot\dot\gamma$。逐段积分，内部分点的函数值相消，得到
$$
L(\gamma)=L_{\mathrm E}(\gamma)+\phi(q)-\phi(p).
$$
附加项只取决于有序端点，不影响同一方向上不同路径的长短比较。把命题 3.7 用于严格凸的欧氏范数，得到去程最短长度 $\|q-p\|_2+\phi(q)-\phi(p)$，回程最短长度 $\|q-p\|_2+\phi(p)-\phi(q)$。当两点不同时，两个方向的最短路都沿线段单向走完；当两点重合时，只有常值路径最短。可见尺子随位置改变，并不必然导致去程和回程选择不同的路线。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 由于 $h>0$，新路网上纵坐标为零的点仍只有 $P,Q$。像例 3.8 那样，从首次到达终点往前找到最后一次在起点的时刻。这两个时刻之间不换支。记所选支的水平边高度为 $\eta$，上支为 $1$，下支为 $-h$。

横坐标在 $(0,2)$ 内时，纵坐标固定为 $\eta$；横坐标为 $0$ 或 $2$ 时，它在可导处的导数为零。因此欧氏速度仍等于 $|\dot x|+|\dot y|$，线性项等于 $\eta(1+x)\dot x/4$。横向总变化量至少为 $2$；经过 $x=1$ 时必有 $y=\eta$，故纵向总变化量至少为 $2|\eta|$。用例 3.8 的 $H$ 积分，线性项去程贡献 $\eta$，回程贡献 $-\eta$。两种下界都由依次走完三个直段且不折返的路径达到。因此各支的最短长度为
$$
\begin{array}{c|cc}
 & \text{上支} & \text{下支}\\ \hline
 P\to Q & 5 & 2+h\\
 Q\to P & 3 & 2+3h
\end{array}
$$

去程总走下支，最短长 $2+h$。回程最短长 $\min\{3,2+3h\}$：$h<1/3$ 走下支，$h>1/3$ 走上支；$h=1/3$ 时，两支都长 $3$，任选其一。

临界值也不能把两支混在同一条最短路里走。截出的那一段始终只在一支上，而且已至少长 $3$。若整条路也长 $3$，截去的部分就必须长为零。由 (3.3) 对欧氏速度的下界，那些部分只能是停留，不可能在另一支上走出非零长度。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 速度能量在正半轴为 $2v^2$、在负半轴为 $9v^2/2$。求导得 $\mathcal L(1)=4$、$\mathcal L(-1)=-9$。负动量 $-4$ 只能来自负速度，解 $9v=-4$ 得 $v=-4/9$。对偶规范在此值为 $4/3$，所以 $H(-4)=8/9$。

直接最大化时，$v\ge0$ 的表达式 $-4v-2v^2$ 最大为零，在 $v=0$ 取得。$v\le0$ 时，
$$
-4v-\tfrac92 v^2=\tfrac89-\tfrac92(v+4/9)^2.
$$
它的最大值确为 $8/9$，且唯一在 $v=-4/9$ 取得；这同时核对了共轭能量和逆速度。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 若 $F$ 为偶函数，则 $E=F^2/2$ 也为偶函数，对 $E(-v)=E(v)$ 求导给出 $-D E(-v)=D E(v)$。反之，若 $\mathcal L$ 为奇函数，齐次恒等式给
$$
F(-v)^2=\mathcal L(-v)(-v)=(-\mathcal L(v))(-v)=F(v)^2.
$$
取非负平方根即 $F(-v)=F(v)$。

若 $E$ 在零点有二阶 Taylor 展开，引理 4.2 已给 $E(0)=0$、$D E(0)=0$。记展开中的对称双线性型为 $Q$，则对每个固定 $v$ 及 $t\downarrow0$，
$$
t^2 E(v)=E(tv)=\tfrac12 t^2 Q(v,v)+o(t^2).
$$
除以 $t^2$ 取极限，得 $F(v)^2=Q(v,v)$。这个二次型对每个非零 $v$ 都严格为正，所以 $Q$ 正定。只要二阶展开存在，就不需要额外假设二阶导数在邻域连续。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 量 $F^*(p)$ 是使 $p(v)\le cF(v)$ 对所有 $v$ 成立的最小非负 $c$。事实上，归一化到 $F(v)=1$ 便是取支撑值。把线性项移到左边后，由欧氏对偶范数，不等式等价于 $|p-cb(1,0)|\le c$。对 $c\ge0$ 平方，得到
$$
(1-b^2)c^2+2bp_1 c-(p_1^2+p_2^2)\ge0.
$$
当 $p\ne0$ 时两根异号，最小非负解是正根；$p=0$ 时最小值为零。统一写为
$$
F^*(p)=\frac{\sqrt{p_1^2+(1-b^2)p_2^2}-bp_1}{1-b^2}.
$$
当 $p=(0,1)$，最小 $c=1/\sqrt{1-b^2}$。向量 $p-cb(1,0)=(-cb,1)$ 的欧氏长度恰为 $c$，所以由柯西–施瓦茨取等条件，非零等号向量恰是它的正倍数。归一化为欧氏单位方向就是 $(-b,\sqrt{1-b^2})$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 函数 $t\mapsto t^4$ 的导数严格递增，因此它严格凸。对平面内两个不同的点，至少有一个坐标不同，故 $(x,y)\mapsto x^4+y^4$ 也严格凸。集合 $\{x^4+y^4\le1\}$ 是严格凸的紧凸体，含零点为内点，$F$ 正是它的规范。正齐次和三角不等式也可像引理 4.2 那样直接从凸性得到。非零点处的正值允许平滑取四次方根。

速度能量 $E=\tfrac12\sqrt{x^4+y^4}$ 的梯度为
$$
\mathcal L(x,y)=\frac{(x^3,y^3)}{\sqrt{x^4+y^4}}\qquad ((x,y)\ne(0,0)).
$$
在 $(1,0)$ 处，沿 $x$ 的导数为 $(1,0)$，沿 $y$ 的导数为 $(0,0)$，所以 $D\mathcal L=\operatorname{diag}(1,0)$，不是正定 Hessian。若它有一个可微的局部逆，逆与原映射复合的导数就必须是恒等，而链式法则右边包含秩一的 $D\mathcal L$，不可能满秩。故严格凸不能代替强凸来推出光滑逆。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 在 $(x,y)$，单位切球是半径 $e^{-x}$ 的欧氏圆盘，故 $F_{(x,y)}^*(p)=e^{-x}|p|$。$d\phi=e^x\,dx$，于是其对偶长度恰为 $1$。对任何给定端点的路径，命题 4.7 给出下界 $2-1=1$；沿水平直线从左向右走时，$d\phi(v)=e^x v_x=e^x|v|=F(v)$，故达到 $1$。

若某路径达到下界，则每个光滑小段上的非负量 $e^x(|v|-v_x)$ 的积分为零，它连续，因而恒为零。故 $v_y=0$ 且 $v_x\ge0$，路径必保持 $y=0$ 且 $x$ 不减，可有停顿。反过来，这样的路径逐点取等。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 纤维能量的二阶导数在正速度侧是 $(1+x)^2$、在负速度侧是 $1$，都为正。以 $x(0)=0$、$x'(0)=v>0$ 出发，恒速条件给 $(1+x)x'=v$；由于正速度不会经过零点，符号不会改变。积分得 $x(t)+x(t)^2/2=vt$，取过零的根为 $x(t)=-1+\sqrt{1+2vt}$。若 $v<0$，恒速条件是 $-x'=-v$，故 $x(t)=vt$。对充分小的 $|v|$，这两种解都保持在给定区间内直到 $t=1$。

于是零附近
$$
\exp_0(v)=
\begin{cases}
-1+\sqrt{1+2v},&v>0,\\
v,&v\le0.
\end{cases}
$$
两侧函数值和一阶导数都在零处接合，导数为 $1$。但导数函数的右侧变化率在零处为 $-1$、左侧为 $0$，二阶导数在零处不存在。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 对偶规范为 $y|p|$，所以
$$
H=\tfrac12 y^2(p_x^2+p_y^2),\qquad
p_x=x'/y^2,\quad p_y=y'/y^2.
$$
代入给定曲线，$x'=R\operatorname{sech}^2t$，$y'=-R\operatorname{sech}t\,\tanh t$，得 $p_x=1/R$、$p_y=-\sinh t/R$。两个位置方程正是 $x'=y^2p_x$、$y'=y^2 p_y$。两个动量方程也成立：$p_x'=0=-H_x$，而
$$
p_y'=-\frac{\cosh t}{R}
=-y(p_x^2+p_y^2)=-H_y .
$$
在上式右端的最后一项用的是对基点坐标 $y$ 的偏导。因为 $H=\tfrac12y^2(p_x^2+p_y^2)=1/2$，Legendre 对应给出 $F=1$。恒等式 $\tanh^2t+\operatorname{sech}^2t=1$ 又说明 $(x-a)^2+y^2=R^2$，且 $y>0$。随 $t$ 从 $-\infty$ 变到 $\infty$，$x$ 单调从 $a-R$ 走到 $a+R$，因此轨迹覆盖开上半圆。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 圆周上的分段 $C^1$ 路径可提升成初值为零的实值路径：沿路径用有限个局部角度坐标分段，在相邻分段加上适当的 $2\pi$ 整数倍使之接合；每段导数保持不变。终点是 $\vartheta+2\pi k$，其中 $k\in\mathbb Z$。该条路径的长度为欧氏实线长度加 $b(\vartheta+2\pi k)$，故至少是 $|\vartheta+2\pi k|+b(\vartheta+2\pi k)$，由单向线段达到。对正提升位移，最小值在 $k=0$；对负提升位移，最小值在 $k=-1$。因此
$$
d_F(0,\vartheta)=\min\{(1+b)\vartheta,\ (1-b)(2\pi-\vartheta)\}.
$$
两值相等当且仅当 $\vartheta=\pi(1-b)$，两条反向绕行的圆弧都最短。其余 $k$ 的长度下界严格更大。线性项在每个角度坐标上是 $b\,d\theta$，局部只贡献端点差；但一整圈的积分是 $2\pi b\ne0$，不可能等于某个全局单值势函数一圈前后的差。因此不同绕行数可有不同的附加项。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 对长度泛函使用定理 5.2 中同样的分部积分，只把被积函数换成 $F$。在欧氏单位速度下，$\partial F/\partial v^i=\dot x^i+\beta_i(x)$，而 $\partial F/\partial x^i=\sum_j\partial_i\beta_j(x)\dot x^j$。于是
$$
\ddot x^i+\sum_j\partial_j\beta_i(x)\dot x^j
=\sum_j\partial_i\beta_j(x)\dot x^j,
$$
得到所称方程。右端的矩阵 $B_{ij}=\partial_i\beta_j-\partial_j\beta_i$ 反对称，故沿其解 $d|\dot x|^2/dt=2\dot x^{\mathsf T}B\dot x=0$。从任一点任一欧氏单位速度出发的一阶化系统有唯一局部解，并保持单位速度，因此确实给出所需的长度驻定曲线。

若 $d\beta=0$，则 $B=0$，局部方程是直线方程，反向仍驻定。反之，若每条曲线反向仍驻定，反向保留欧氏单位速度的参数性质；在原曲线上同一个点的加速度不变、速度变号，故原方程与反向方程同时给 $B(x)\dot x=-B(x)\dot x$。因为任一点能以任一单位向量作为初速度，$B$ 对所有单位向量取零，故 $B=0$，也就是 $d\beta=0$。这里是局部驻定性陈述，不涉及路径跨不同绕行数的全局长度比较。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 引理 5.6 给 $dr_q=\mathcal L_q(V_q)/r(q)$。由正齐次性，
$$
dr_q=\mathcal L_q\big(V_q/r(q)\big),\qquad F_q\big(V_q/r(q)\big)=1.
$$
定理 4.4 因而给 $F_q^*(dr_q)=1$，且 $\mathcal L_q^{-1}(dr_q)=V_q/r(q)$。

中心是 $r$ 的局部最小点；若 $r$ 在该点可微，导数须为零。然而对任一固定非零 $v\in T_{x_0}M$，沿 $q(t)=\exp_{x_0}(tv)$ 取 $t\downarrow0$，有
$$
\frac{r(q(t))-r(x_0)}{t}=F_{x_0}(v)>0.
$$
这和沿可微曲线 $q(t)$ 的链式法则矛盾。指数映射在零处可微只说明改变坐标是 $C^1$ 的；$r=F_{x_0}\circ\exp_{x_0}^{-1}$ 中的规范本身在零点没有一阶线性近似。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 由（6.4），三项中势函数的贡献分别是 $\phi(z)-\phi(x)$、$\phi(y)-\phi(z)$、$-\phi(y)+\phi(x)$，其和为零。故多付额与 $F_0$ 下完全相同。对欧氏平面，$\|d\phi\|_\alpha^*=c|\cos x^1|\le c<1$。记 $P=(0,0)$、$Q=(\pi/2,0)$，欧氏距离为 $\pi/2$，势差为 $c$，因此
$$
d_{F_1}(P,Q)=\pi/2+c,\qquad d_{F_1}(Q,P)=\pi/2-c.
$$
在任一方向中，途经点 $z$ 不多付当且仅当 $|z-P|+|Q-z|=|Q-P|$。欧氏三角不等式的取等条件表明，$z$ 必须位于闭线段 $[P,Q]$ 上；位于延长线而不在线段上仍会多付。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 在半径为 $r$ 的点，协向量的欧氏范数为 $|\kappa|\sqrt{x^2+y^2}/(x^2+y^2)=|\kappa|/r<1$，所以 Randers 条件成立。任意点附近可选连续光滑的极角 $\theta$，在此邻域 $\beta=\kappa\,d\theta$，故 $d\beta=0$。但是沿一条圆逆时针走一周，$\int\beta=2\pi\kappa\ne0$；若 $\beta$ 是恰当项，这个积分应为零，所以环域上没有一个全局势函数。

该圆的欧氏长度在两个方向都为 $2\pi r$。逆时针的 $F$ 长度为 $2\pi(r+\kappa)$，顺时针的是 $2\pi(r-\kappa)$，都为正。闭性只说明局部测地弧与欧氏测地弧相同。圆上的足够短的一段及其弦位于环域内的一个小坐标盘里，局部有势，故圆弧和弦的长度差在两种度量下相同。圆弧在欧氏度量中严格长于弦，并且圆弧本身不满足欧氏无参数测地线方程，故它不是局部 $F$ 测地线。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 任取底点 $x$ 和非零 $v\in T_xM$。由定理 5.2，取一小段经过 $x$、在那里速度为 $v$ 的 $F_0$ 测地线 $\gamma$，让 $x$ 对应内部参数。它对 $L_{F_0}$ 驻定。按题意它也是 $F_1$ 测地弧，因长度不依赖于保向参数，它用当前参数对 $L_{F_1}$ 也驻定。于是对每个沿曲线、紧支撑在这段内部的变分场 $V$，式（6.3）给出
$$
\int d\beta_{\gamma(t)}(V(t),\dot\gamma(t))\,dt=0.
$$
在含 $x$ 的坐标段内，这些 $V$ 可取任意坐标方向乘光滑的局部截断函数。若某一分量的 $d\beta(\cdot,\dot\gamma)$ 在某一点不为零，在邻近参数段选同号的非负截断就会使上述积分非零。故这个协向量沿曲线逐点为零，特别有 $d\beta_x(w,v)=0$ 对任意 $w$ 成立。$v$ 任意非零，零向量由双线性性自动包含，故 $d\beta=0$。全程没有用到反向路径是否满足同一个度量的方程。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 对向右的正则曲线，$F$ 长度沿它就是 $(a+b)\,dx$ 的积分；固定端点时小变分保持速度正号，故长度驻定。对向左同理，长度是 $-(a-b)\,dx$ 的积分。两者改用单位速后由定理 5.2 成为相应测地线。具体而言，朝右的函数 $x\mapsto\int_{x_0}^{x}(a+b)\,du$ 严格递增，是时间的正向表达；朝左用严格递减的 $x\mapsto-\int_{x_0}^{x}(a-b)\,du$。求这两个时间函数的像，就得到四个最大时长：

| 初始朝向 | 未来时长 | 过去时长 |
| --- | --- | --- |
| 朝右 | $\displaystyle\int_{x_0}^{r}(a+b)\,du$ | $\displaystyle\int_l^{x_0}(a+b)\,du$ |
| 朝左 | $\displaystyle\int_l^{x_0}(a-b)\,du$ | $\displaystyle\int_{x_0}^{r}(a-b)\,du$ |

若端点时间有限，相应 $x$ 趋向流形所不包含的端点，或发散到无穷，故无法继续延伸。题设的具体例子中，$a+b\ge1$，朝右的两项都是 $+\infty$；$a-b=1/(1+x^2)$，朝左的两项都是 $\pi/2$。因此这个度量既不是正向完备也不是反向完备，虽然向右的那一族测地线在两个方向都可无限延伸。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 记 $u(x)=\sqrt{1+x^2}$、$I_p(U)=\int_1^U t^{-p}\,dt$（$U\ge1$）。因为 $u'(x)=x/u(x)$，直接换元可得
$$
\phi_p(x)=u(x)-1-I_p(u(x))
         =\int_1^{u(x)}(1-t^{-p})\,dt .
$$
因此 $\phi_p\ge0$。点态 $|\phi'_p(x)|<1$，而 $|x|\to\infty$ 时该绝对值趋于 $1$。这既保证 Randers 强凸性，也说明不存在推论 6.5 第一条要求的统一上界 $q<1$。由势函数有下界，所有情形都正向完备。

任取欧氏单位速直线 $\gamma(s)=x_0+\epsilon s$，其中 $\epsilon=1$ 或 $-1$。当 $s\to-\infty$，$u(\gamma(s))=-\epsilon x_0-s+o(1)$，故（6.6）的时间为
$$
\tau(s)=-\epsilon x_0-1-\phi_p(x_0)-I_p(u(\gamma(s)))+o(1).
$$
若 $0<p\le1$，积分 $I_p(U)$ 随 $U\to\infty$ 发散（$p=1$ 是对数），故所有直线都满足 $\tau_-=-\infty$，因此反向完备。若 $p>1$，它趋于 $1/(p-1)$，每条直线对应的过去端都有限；从原点出发时端点为 $-1-1/(p-1)$，向过去可走的最长时长是 $p/(p-1)$。这个族说明，全局范数严格小于 $1$ 的统一界是充分条件，不是双向完备所必要的条件。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 原坐标的黎曼矩阵是 $\operatorname{diag}(4,9)$，所以
$$
K_\alpha^\circ=\{p:p_1^2/4+p_2^2/9\le1\},\qquad
(\|\beta\|_\alpha^*)^2=1/4+1/9=13/36.
$$
$\beta$ 的协向量分量为 $(1,1)$。由（7.4），$K_F^\circ$ 的方程为 $(p_1-1)^2/4+(p_2-1)^2/9\le1$。黎曼密度为 $6\,|dx^1dx^2|$，故 HT 密度为 $6\,|dx^1dx^2|$，BH 密度为 $6(23/36)^{3/2}|dx^1dx^2|$。

在 $y$ 坐标下，切向量分量是 $(2v^1,3v^2)$，故 $\alpha$ 为欧氏范数、$\beta$ 的协向量分量变成 $(1/2,1/3)$。新的余切球是同半径的单位圆盘平移到这个向量，因此 HT 为 $|dy^1dy^2|$；切球椭圆公式给 BH 为 $(23/36)^{3/2}|dy^1dy^2|$。由于 $|dy^1dy^2|=6|dx^1dx^2|$，与原坐标的两式均相同；原余切椭圆的两个半轴也恰好各被协向量变换除以 $2$、$3$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 平移不变度量下，第三章的三角不等式沿路径积分给出 $d_F(x,y)=F(y-x)$（直段取等）。因此正向球是 $d_F(0,y)\le R$，即 $R K$；反向球是 $d_F(y,0)\le R$，即 $-R K$。写 $y=(y^1,y^\perp)$，则（7.5）的证明给出正向球方程
$$
(1-t^2)\left(y^1+\frac{Rt}{1-t^2}\right)^2+|y^\perp|^2
\le \frac{R^2}{1-t^2}.
$$
正向球中心的第一坐标是 $-Rt/(1-t^2)$，反向球则是 $Rt/(1-t^2)$，其余坐标全为零。第一轴半长为 $R/(1-t^2)$，垂直的 $n-1$ 个轴各为 $R/\sqrt{1-t^2}$。两球因反射有相同的欧氏体积 $\omega_n R^n(1-t^2)^{-(n+1)/2}$。HT 密度是欧氏密度，所以在 HT 下仍是这个数；BH 还有因子 $(1-t^2)^{(n+1)/2}$，故在 BH 下两者都为 $\omega_nR^n$。把闭球改成开球也不改体积。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 固定 $x$，令 $\lambda=e^{f(x)}>0$。切球的新单位条件是 $F_x(v)\le\lambda^{-1}$，所以 $\widetilde K=\lambda^{-1}K$。按定向配对定义，支持函数在球按 $\lambda^{-1}$ 缩放后也乘 $\lambda^{-1}$，故 $\widetilde K^\circ=\lambda K^\circ$。切球体积变为原来的 $\lambda^{-n}$ 倍，余切球为 $\lambda^n$ 倍。前一个进入分母、后一个进入分子，故两种密度都乘 $\lambda^n=e^{nf(x)}$。若改用反向度量，则切球为 $-K$，余切单位条件 $p(-v)\le F_x(v)$ 等价于 $-p\in K^\circ$，因而余切球为 $-K^\circ$。反射保 Lebesgue 体积，所以两种密度均不变。这只比较体积，不说逐条同向路径的长度不变。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 这里 $s(x)^2=\tanh^2(x^1)$，且 $(n+1)/2=2$，故 BH 密度的欧氏系数为 $\operatorname{sech}^4(x^1)$；HT 系数为 $1$。另外两个坐标方向的正方形截面面积是 $1$，于是 HT 体积为 $2R$。令 $z=\tanh x^1$，则 $dz=\operatorname{sech}^2(x^1)\,dx^1$，所以 BH 体积为
$$
\int_{-\tanh R}^{\tanh R}(1-z^2)\,dz
=2\tanh R-\tfrac23\tanh^3R .
$$
令 $R\to\infty$，两种总体积分别为 $+\infty$（HT）和 $4/3$（BH），后者不是第七章一维例子的 $2$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 写 $s(x)=\|\beta_x\|_\alpha^*$、$m=(n+1)/2$、$B=\sup_U s(x)$。取充分小的 $|\varepsilon|$，使 $|\varepsilon|B\le1/2$。在 $0\le z\le1/4$ 上，$h(z)=(1-z)^m$ 的二阶导数有界，故
$$
|1-h(z)-m z|\le C_n z^2,\qquad
C_n=\tfrac12\sup_{0\le z\le1/4}|h''(z)|.
$$
由（7.5）代入 $z=\varepsilon^2 s(x)^2$ 后积分，主项为 $m\varepsilon^2\int_U s(x)^2\,d\mu_\alpha(x)$，余项绝对值至多
$C_n\varepsilon^4\int_U s(x)^4\,d\mu_\alpha(x)\le C_n B^4\mu_\alpha(U)\varepsilon^4$。
这给出只依赖于维数、范数上界和黎曼体积的余项常数。二阶系数正当且仅当 $\beta_x\ne0$ 的点集在 $U$ 内具有正的黎曼测度；只在某个零测度子集上非零不足以得到正系数。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 区间的两出口为 $0,1$。当 $x<z$ 时，
$$
d_{\rm F}(x,z)=\log\frac{1-x}{1-z},\qquad
d_{\rm F}(z,x)=\log\frac{z}{x},\qquad
L(x)=\tfrac12\log\frac{x}{1-x}.
$$
Hilbert 距离是 $|L(z)-L(x)|$。对题给的 $x_n$，
$$
0\le d_{\rm F}(x_m,x_n)=\log(x_m/x_n)\le-\log x_n\to0\qquad(m\ge n).
$$
反过来 $d_{\rm F}(x_n,x_m)=\log((m+2)/(n+2))$；固定任一 $n$ 后，$m$ 可任意大，故没有关于整个尾部的一致趋零。又 $L(x_n)=\tfrac12\log(n+1)\to+\infty$，因此这列点在等距的实线坐标下发散，不可能 Hilbert 收敛。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 若 $x\ne z$，沿射线 $x+t(z-x)$ 向前，各坐标和保持 $1$。必须有至少一个坐标减小，否则这些坐标的增量都是非负且和为零，导致 $z=x$。第一次有坐标降到零的时间为
$$
t_+=\min_{i:z_i<x_i}\frac{x_i}{x_i-z_i}.
$$
Funk 比为 $(1-1/t_+)^{-1}$，而 $1-1/t_+=\min_i z_i/x_i$；未减小的坐标比至少为 $1$，不可能争得最小值。由此得到其公式。互换两点时 $\log(z_i/x_i)=-\log(x_i/z_i)$，正反读数相加给振幅的一半。同一点两个公式仍给零。题中三坐标比是 $3/2,1,1/2$，故 $d_{\rm F}(x,z)=\log(3/2)$，反向为 $\log2$，$d_{\rm H}(x,z)=\frac12\log3$。插入中间点 $w$ 后，对数坐标向量满足 $\log(x_i/z_i)=\log(x_i/w_i)+\log(w_i/z_i)$；任意两向量相加的最大值至多为两个最大值之和，最小值至少为两个最小值之和，正好得到所需的振幅三角界。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 对不同的 $x,z$，设 $t_+$ 是以 $x$ 为零、$z$ 为一的射线参数下的前方出口时间。扩大域之后，$t_+$ 不会减小；函数 $-\log(1-1/t_+)$ 在 $t_+>1$ 上严格递减，所以正向 Funk 距离不会增大，且取等号恰在这个出口没有移动时。交换 $x,z$ 后对反向同理。对称平均中两个差都非负，因此若 Hilbert 距离不变，前后出口必须都没有移动，反过来也足够。

在半径 $R$ 的球内，从中心沿径向到欧氏距离 $r$ 处，两个出口在有向直线坐标 $-R,R$，因而 $d_{{\rm H},B_R}(0,z)=\tfrac12\log((R+r)/(R-r))=\operatorname{artanh}(r/R)$；在较大球中替换为 $S$。对 $0<r<R<S$，$r/S<r/R$，而 $\operatorname{artanh}$ 严格递增，所以新距离严格较小。若 $r=0$，两距离同为零。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** $P_s$ 的分母在闭区间中为正，且它固定两端点、严格递增，故为区间自同胚。这里 $L(t)=\tfrac12\log((1+t)/(1-t))$。因
$$
\frac{1+P_s(t)}{1-P_s(t)}
=\frac{(1+s)(1+t)}{(1-s)(1-t)},
$$
有 $L(P_s(t))=L(t)+\operatorname{artanh}s$。在这个坐标它就是刚性平移，因而是 Hilbert 等距。正向读数 $d_{\rm F}(0,t)=-\log(1-t)$。而 $P_s(0)=s<P_s(t)$，继续用右端出口 $1$ 得
$$
d_{\rm F}(P_s(0),P_s(t))
=\log\frac{1-s}{1-P_s(t)}
=-\log(1-t)+\log(1+st).
$$
$t>0$ 时仅 $s=0$ 才与原读数相同。仅取一个出口保留了 $\log(1+st)$，它被反向 Funk 比中的相反项抵消，才使对称平均不变。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 若 Hilbert 三角取等号，正、反 Funk 三角都必须取等号。对 $x\to z$，选右侧单位法向 $u=(1,0)$，它实现 (8.2)。在用这个方向分解经过 $w$ 的对数比时，两段的上界也都须实现，否则相加就严格小于两段 Funk 距离之和。因此 $u$ 也在 $x\to w$ 的出口处支撑，出口必须在右侧。这条射线写作 $(-1/2,0)+t(1/2,s)$，到右侧时 $t=3$、高度为 $3s$，所以 $|s|\le1/3$ 是必要条件。

若 $|s|\le1/3$，同一射线确可到右侧且不先遇上下边；$w\to z$ 在右侧的高度为 $-s$，也不超界。反向的 $z\to w$ 与 $w\to x$ 到左侧时的高度分别为 $3s$、$-s$。因此两个方向各有一张共同的支撑面，对数比相消给两个 Funk 三角的等号，Hilbert 三角也取等号。端点 $s=\pm1/3$ 允许射线先到角点；该角点仍在所选侧面上，不破坏支撑公式。答案为闭区间 $[-1/3,1/3]$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 置 $Q_x=1-r^2$。由 (9.2)，径向单位向量的平方范数为 $1/Q_x+r^2/Q_x^2=1/Q_x^2$，故范数是 $1/(1-r^2)$。与 $e_1$ 垂直的单位向量使第二项为零，范数为 $1/\sqrt{1-r^2}$。Funk 无穷小读数是正向出口参数的倒数：沿 $e_1$ 的距离到出口为 $1-r$，沿 $-e_1$ 为 $1+r$，所以两个读数分别为 $1/(1-r)$ 与 $1/(1+r)$，算术平均为 $1/(1-r^2)$，和 Klein 径向范数一致。当 $r=3/5$，正、反 Funk 读数为 $5/2,5/8$，平均为 $25/16$，而 Klein 的单位切向范数是 $5/4$。不同方向的欧氏单位尺在同一点被放大不同次数。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 由原点径向距离公式，欧氏半径分别为 $\tanh S,\tanh T$，因此 $x\cdot z=\tanh S\tanh T\cos\theta$，$\sqrt{Q_x}=1/\cosh S$，$\sqrt{Q_z}=1/\cosh T$。代入 (9.4) 得
$$
\cosh d_{\rm H}(x,z)=\cosh S\cosh T-\sinh S\sinh T\cos\theta.
$$
题给两径向垂直，$S=\operatorname{artanh}(3/5)=\log2$，$T=\operatorname{artanh}(4/5)=\log3$。两个双曲余弦分别为 $5/4,5/3$，相乘得 $25/12$；用 (9.4) 直接算，分子为 $1$，分母为 $12/25$，一致。于是两点之间的距离是 $\operatorname{arcosh}(25/12)=\log((25+\sqrt{481})/12)$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 写 $x=x_\parallel u+x_\perp$。在 (9.5) 变换后，把空间分量除以新的时间分量，$\Psi$ 带来的共同因子 $Q_x^{-1/2}$ 消去，得到
$$
x_\parallel'=\frac{x_\parallel-r}{1-rx_\parallel},\qquad
x_\perp'=\frac{\sqrt{1-r^2}\,x_\perp}{1-rx_\parallel}.
$$
分母总正，因为 $|r|,|x_\parallel|<1$。当 $x=ru$ 时两分量都为零。把 $r$ 换成 $-r$ 即给逆，来自 (9.5) 中 $s\mapsto-s$，也可以将两个分式直接复合核对。展开平方可验
$$
1-|x'|^2=\frac{(1-r^2)(1-|x|^2)}{(1-rx_\parallel)^2}>0.
$$
故式子确实在单位球内给出变换，不会把内点送到球外。变换的有理形式展示了球内换基点的射影结构。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 假设 $a,b>0$，取线性坐标 $y=(x_1/a,x_2/b)$，把椭圆送到单位圆。命题 8.6 保持 Hilbert 距离，所以椭圆中的张量是 (9.2) 的拉回。面积密度将单位圆密度代入 $y(x)$ 并乘 Jacobian $1/(ab)$，即
$$
\mathrm dA_g=\frac{(1-x_1^2/a^2-x_2^2/b^2)^{-3/2}}{ab}\,\mathrm dx_1\,\mathrm dx_2.
$$
Hilbert 球对应 $|y|<\tanh T$，在 $x$ 坐标的半轴为 $a\tanh T,b\tanh T$，所以欧氏面积 $\pi ab\,\tanh^2 T$。对黎曼面积，应在上述密度下积分，坐标缩放的 $ab$ 与密度中的 $1/(ab)$ 消去，仍得到 $2\pi(\cosh T-1)$。等距映射变换的是坐标，不改黎曼面积；欧氏面积则用的是另一份密度。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 两个径向距离都是 $t$，用练习 9.2 的公式，记 $D_t=d_{\rm H}(x_t,z_t)$，则
$$
\cosh D_t=\cosh^2t-\sinh^2t\cos\theta=1+2\sinh^2t\,\sin^2(\theta/2).
$$
若 $0<\theta\le\pi$，令 $s=\sin(\theta/2)>0$，右边渐近于 $\tfrac12s^2 e^{2t}$，尤其 $D_t\to\infty$。由 $e^{D_t}=\cosh D_t+\sqrt{\cosh^2D_t-1}$，得 $e^{D_t}/e^{2t}\to s^2$，所以 $D_t=2t+2\log s+o(1)$。所问量就是 $t-D_t/2$，极限为 $-\log s$。若 $\theta=\pi$，两条在同一截线上反向，恰有 $D_t=2t$，读数恒零；若 $\theta=0$，两射线重合，$D_t=0$，读数等于 $t$ 而趋于无穷。后一情形不会满足前面要求 $s>0$ 的渐近式。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** $E$ 与 $x$ 无关，故 $E_x=E_{v x}=0$，式 (10.1) 给 $G=0$，再由 (10.3) 得 $N=0,R_v=0$。测地线有恒定速度，Jacobi 方程为 $\ddot J=0$，所以 $J(t)=u+t w$。若两端均为零，则先后推出 $u=w=0$，故没有共轭点。对固定端点场，(10.6) 为 $I(J,J)=\int g_v(\dot J,\dot J)\,dt$。$g_v$ 正定，若积分为零则 $\dot J$ 处处为零，固定端点又使 $J=0$。所以非零场的二阶变分严格为正。全程未用 $F(v)=F(-v)$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 坐标变换的导数 $dy/dx=y$，故变分场的新坐标为 $J_y=y(c+dt)$。这里 $w/y=a$，所以 $N=-a$，由 $\dot y=ay$ 得
$$
\mathcal D_t J_y
=\frac d{dt}\bigl(y(c+dt)\bigr)-a y(c+dt)=d\,y(t),
\qquad
\mathcal D_t^2 J_y=0 .
$$
若取 $c=1,d=0$，则 $J_y=y$ 且 $\ddot J_y=a^2y\ne0$。所以直接取两次坐标导数会得到与几何上的零相对加速不同的结果。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** $E=h^2 v^2/2$，故 $g=h^2$，$E_{v x}=2hh'v$、$E_x=hh'v^2$。令 $k=h'/h$，由 (10.1) 得 $G=k v^2/2$，继而 $N=k v$。沿测地线 $\dot g=2hh'v=2gN$，正是 (10.5) 在一维中的相容条件。再用 $\dot v=-k v^2$，
$$
2G_x=k'v^2,\qquad
\dot N=k'v^2+k\dot v=(k'-k^2)v^2,\qquad
N^2=k^2v^2.
$$
三项代入 (10.3) 恰好相消，$R_v=0$。这不要求 $h$ 常数；在一维可另选局部弧长坐标 $\xi=\int h\,dx$，度量就写成 $d\xi^2$，零曲率反映的是几何而非原坐标的伸缩。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 在测地线有定义的小时间邻域内，令 $\gamma_s(t)=\gamma((1+sb)t+sa)$。小 $s$ 时缩放因子为正；仿射时间平移和正倍缩放由 (10.1) 的二次齐次性仍给能量参数的测地线。参数求导得到 $J=(a+bt)v$。另一方面，$\mathcal D_t v=0$，故 $\mathcal D_tJ=bv,\ \mathcal D_t^2J=0$；又 $R_vv=0$，直接符合 (10.4)。任意切向 Jacobi 场 $J=\varphi(t)v$ 的方程化为 $\varphi''=0$，因为 $v$ 始终非零。一个非零仿射函数不能在两个不同时间同时为零，故这种场不能单独造成共轭。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 记 $l(x)=\cosh x$。由 Euler–Lagrange 方程，
$$
\ddot x-l l' v_y^2=0,\qquad
\ddot y+2(l'/l)v_x v_y=0,
$$
所以 $2G=(-l l' v_y^2,\,2(l'/l)v_xv_y)^{\mathsf T}$。沿 $x=0,y=t$ 有 $l=1,l'=0,l''=1$，且 $v_x=0,v_y=1$，先检查了 $G=0$，所以该曲线是测地线。对速度求偏导，因 $l'=0$，$N=0$ 沿整段恒成立，故 $\dot N=0$。对位置求偏导时仍要保留 $l''$ 项，得
$$
R_v=2G_x=
\begin{pmatrix}-1&0\\0&0\end{pmatrix}.
$$
故横向系数 $J_x$ 满足 $J_x''-J_x=0$，切向系数 $J_y$ 满足 $J_y''=0$。若在 $0$ 为零，分别是 $\sinh t$ 与 $t$ 的倍数。两者在 $t>0$ 均不为零，所以两端同时为零的场只能是零场，没有共轭点。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 上一章已知 $R_vv=0$，所以在 $\mathbb Rv$ 上为零；自伴性还给 $g_v(R_vU,v)=0$，所以 $R_v$ 把 $v^\perp$ 映到自身。对任意 $U\in v^\perp$，分母简为 $F(v)^2g_v(U,U)$，因此 $g_v(R_vU,U)=\kappa F(v)^2g_v(U,U)$。将这份二次型在法空间上极化，再用 $g_v$ 非退化，得法空间上 $R_v=\kappa F(v)^2 I$。所以全空间迹为 $(n-1)\kappa F(v)^2$，并不是 $(n-1)\kappa$，除非已把速度归一。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 沿固定 $v$ 从 $x$ 移到 $x+sv$，向 $-v$ 走到原来出口的时参由 $t_-(x,v)=t_+(x,-v)$ 变为 $t_-+s$。故 $F_-(x+sv,v)=1/(t_-+s)$，给 $D_xF_-[v]=-F_-^2$，以及 $P_-=-F_-/2$。再用 $D_xP_-[v]=F_-^2/2$，得
$$
K_-=\frac{F_-^2/4-F_-^2/2}{F_-^2}=-1/4.
$$
这里改变的是整个度量（由 $\alpha+\beta$ 变成 $\alpha-\beta$）；后者仍与 Klein 共享不参数化直线路径。在原来的 $F_{\rm F}$ 下，$G_{\rm F}(x,v)=F_{\rm F}(x,v)v/2$。把原解倒放会改变速度的符号而不改变原加速度，但 $-2G_{\rm F}(x,-v)=F_{\rm F}(x,-v)v$ 与原加速度 $-F_{\rm F}(x,v)v$ 反向。因此不能保留原时间参数就号称仍是原度量的测地线。比较 $F_-$ 与 $F_{\rm F}$ 的方程，才是描述这次倒放的正确方式。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 向前沿 $u$ 到球面还要走 $1-s$，向后沿 $-u$ 还要走 $1+s$。Hilbert 范数是两份 Funk 范数的平均，故
$$
F_{\rm H}(s u,u)=\frac12\left(\frac1{1-s}+\frac1{1+s}\right)=\frac1{1-s^2}.
$$
对位置沿固定 $u$ 求导等同对 $s$ 求导，所以 $P=F'_{\rm H}/(2F_{\rm H})=s/(1-s^2)$，且 $D_xP[v]=(1+s^2)/(1-s^2)^2$。其差 $P^2-D_xP[v]=-(1-s^2)^{-2}$，除以 $F_{\rm H}^2$ 得 $-1$。这条径向计算与第九章从双曲面算出的截面曲率相符。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 半径 $a$ 的标准球面的形算子在每一点为 $\pm a^{-1}I$（符号取决于所选单位法向），Gauss 方程给截面曲率 $1/a^2$。由命题 11.1，这也是旗曲率。对单位速度大圆应用定理 11.4：首次共轭距离为 $\pi a$，重数 $n-1$。显式大圆可写为 $\gamma(t)=\cos(t/a)p+a\sin(t/a)u$，其中 $p$ 是出发点、$u$ 是单位切向量。$t=\pi a$ 时 $\gamma=-p$，与起点的对径点相符；不同的法向初速度微扰到这时仍有同一对径终点。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** $\widetilde F=cF$ 给 $\widetilde E=c^2E$、$\widetilde g_v=c^2g_v$。在 (10.1) 中 $g^{-1}$ 缩放 $c^{-2}$，括号内两项各缩放 $c^2$，所以 $G$、进而 $N,R_v$ 与原来相同。旗曲率的分子缩放 $c^2$、分母缩放 $c^4$，故整体缩放 $c^{-2}$。由于同一坐标初速度给同一条有参测地线和同一个线性化，沿该固定线路的共轭点位置完全不变。如果换成按新度量读弧长，同一路段的弧长乘 $c$，所以共轭距离乘 $c$。这与常正曲率时首个距离 $\pi/\sqrt{\kappa}$ 的缩放相符。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 直线 $x\to w$ 的斜率为 $1/3$，到右侧 $x_1=1$ 时高度为 $1/2$；$w\to z$ 的斜率为 $-1$，到右侧时高度为 $-1/2$。所以两个前向出口同在右边，前向 Funk 等号成立。反向 $z\to w$ 若继续到左侧，高度会到 $3/2$，故先从上边出域；$w\to x$ 却在左侧高度 $-1/6$ 处离开。反向没有公共支撑面（两处都在各边内部，支撑边唯一），因此反向 Funk 不等式严格，Hilbert 不等式也严格。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 写 $w=(r,s)$。直线 $xz$ 前后出口分别在右、左两条边的内部，因而可且必须在这两边检查公共支撑。除端点外，若同时满足两边要求，必须有 $-a<r<a$。将 $x\to w$ 和 $w\to z$ 延长到右边，出口的高度分别是 $s(1+a)/(r+a)$ 和 $-s(1-a)/(a-r)$；将 $z\to w$、$w\to x$ 延长到左边，分别是 $s(1+a)/(a-r)$ 和 $-s(1-a)/(a+r)$。四个高度的绝对值都要不超过 $1$，而对应的两个较强限制是
$$
|s|\le \frac{r+a}{1+a},\qquad
|s|\le\frac{a-r}{1+a}.
$$
于是
$$
\mathcal I(x,z)=\{(r,s): -a\le r\le a,\ |s|\le(a-|r|)/(1+a)\}.
$$
端点已包含在式中。若某个不等式取等，相关出口到达角点，仍属于所用支撑边；定理 12.1 的条件没有要求在边的相对内部，所以折线仍最短。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** $x,z$ 的坐标和都为 $3/10$，而 $w$ 的坐标和为 $29/100$，故三点不共线。直线 $xw$ 斜率 $-6/5$，在两轴的截距分别为 $4/15$（横轴）和 $8/25$（纵轴）。$wz$ 的斜率为 $-4/5$，截距分别为 $13/40$ 和 $13/50$。所有截距都在相应单位半径内，所以两直线的截段均在单位圆内，出口就是指定的轴上点。$x\to w,w\to z$ 都从横轴离开，反向两段都从纵轴离开。两张支撑面分别是这两轴，定理 12.1 给三角等号，拼接即为经过 $w$ 的测地线。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 沿 $x_1=x_2$ 的弦段出口是两个相对角点。函数 $x_1+x_2$ 在闭正方形上只在 $(1,1)$ 取最大值，也只在 $(-1,-1)$ 取最小值，所以每个出口都有一张只接触该点的支撑直线。定理 12.1 迫使任何度量区间中的点都共线且在端点之间，因此弧长参数唯一。另一条主对角线使用 $x_1-x_2$ 同理。例 8.4 的端点在水平弦上，其两个出口都是各自边的内点，不具备这项单点支撑条件。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 对 $w=(r,s)\in\mathcal I(x,z)$，前向及反向距离分别可用右边间隙 $1-r$ 和左边间隙 $1+r$ 读出弧长位置：
$$
d_{\rm H}(x,w)
 =\tfrac12\log\frac{(1+a)(1+r)}{(1-a)(1-r)},\qquad
d_{\rm H}(x,z)=\log\frac{1+a}{1-a}.
$$
在第一式等于第二式一半时，$(1+r)/(1-r)=1$，即 $r=0$。由练习 12.2，所有中点恰为 $(0,s)$，其中 $|s|\le a/(1+a)$。对每个这样的点，从 $x$ 走到 $w$ 再到 $z$ 的两段拼接是正文证明的等距路径，两段距离相等，所以它确实是该路径的中点。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 逐项比值为 $(2,1/2,1)$，所以距离是 $\tfrac12(\log 2-\log(1/2))=\log 2$。对数坐标线性中点先逐分量取两点对数的平均；指数化后再归一，得到逐项几何平均的归一化。未归一的坐标为 $(1/(2\sqrt2),1/(2\sqrt2),1/4)$，所以原坐标为
$$
\frac{(\sqrt2,\sqrt2,1)}{2\sqrt2+1}.
$$
从满等距和范数线段知这是两点的一个度量中点，不必是仿射中点。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 单位球是平面与六个半平面之交。球内点如果所有差都严格小于 $2$，就是相对内点；边界上可记最大分量为 $a$、最小为 $c$，有 $a-c=2$，剩下分量 $b$ 在 $[c,a]$ 内。给定最大、最小的位置后，方程 $a-c=2$ 和 $a+b+c=0$ 留一条线段，只有当 $b=c$ 或 $b=a$ 时达到两端。解得 $(a,b,c)=(4/3,-2/3,-2/3)$ 或 $(2/3,2/3,-4/3)$。每组有三个不同排列，合计六个；每个都接触两条不同的边且确为顶点。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 设共同的正数为 $T=e^{u_1}+e^{u_2}=e^{u_3}+e^{u_4}$。将四个指数值同时乘 $2/T$，使第一、第二对的和都是 $2$。令
$$
x=\frac{e^{u_1}-e^{u_2}}{T},\qquad
y=\frac{e^{u_3}-e^{u_4}}{T}.
$$
因每个指数值严格正，有 $|x|,|y|<1$，且 $(1+x,1-x,1+y,1-y)=(2/T)(e^{u_1},e^{u_2},e^{u_3},e^{u_4})$。取对数只与 $u$ 差一个常向量，故像类恰为 $[u]$。两个坐标式也不依赖所选的代表。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 取 $a_i=y_i/x_i>0$，则归一化的分母 $\sum_i a_i x_i=\sum_i y_i=1$，故 $P_a(x)=y$。两个变换复合时，两次归一抵消成一次归一，得到 $P_a\circ P_b=P_{(a_i b_i)_i}$，分量乘法交换。全体权同乘一个正常数必不改变变换；反过来，若 $P_a=P_b$，把它们都作用在重心 $x_i=1/(d+1)$，得到 $a_i/\sum_j a_j=b_i/\sum_j b_j$ 对每个 $i$ 成立，故权向量相差同一个正常数。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 两次取倒数复原原坐标，第一次归一化的公共倍数在第二次归一化时消掉，所以 $R^2=\mathrm{id}$。若 $R(x)=x$，则所有 $x_i^2$ 相等；它们正且和为一，故唯一固定点是全等重心。对复合 $R\circ P_a\circ R$，逐项先得到 $1/x_i$，再得到 $a_i/x_i$，最后取倒数为 $x_i/a_i$，每步的公共尺度均由归一化消掉。故
$$
R\circ P_a\circ R=P_{(1/a_i)_i}.
$$
在零和对数坐标，$R$ 是 $v\mapsto-v$，它把平移 $v\mapsto v+w$ 共轭为 $v\mapsto v-w$，对应的正权恰是原权取倒数。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 平坦联络在标准坐标中原样搬运速度向量，$F$ 不依赖位置，故联络的平行移动保 $F$。定理 14.2 使两类带参数测地线同为 $x(t)=x_0+t v$。$v=(1,1)$ 时 Finsler 速度为 $\sqrt2+\rho$，走一单位坐标时间的长度就是 $\sqrt2+\rho$；用 $-v$ 时长度是 $\sqrt2-\rho$。定理的意思是每条已指定的带参数直线同时满足两种测地方程，不是说两种度量给同一条线分配相同的数值速度，更不要求正反两段的长度一致。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 写正向直线为 $(a+s,0)$，$s\ge0$ 是它的欧氏弧长，$F$ 速度为 $1+\tfrac12\sin(a+s)$。要得到单位速，令
$$
\tau=\int_0^s\left(1+\tfrac12\sin(a+u)\right)\,du
=s+\tfrac12\bigl[\cos a-\cos(a+s)\bigr].
$$
$\tau'(s)\ge1/2$，故可用其光滑逆函数 $s(\tau)$ 改参数，所得 $F$ 速度为一。欧氏单位速的 $F$ 速度不是常数，故不能直接当作能量参数。沿正第二坐标方向时 $v^1=0$，读数为 $F(v)=|v|$；欧氏单位速已经是 $F$ 单位速。因加上的一形式闭，第六章的变分判据保证这两条取正确恒速后的直线都是 $F$ 的能量测地线。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 由于平坦联络无挠，
$$
\widetilde\nabla_XY-\widetilde\nabla_YX-[X,Y]=2c\,X\times Y.
$$
沿曲线 $\gamma$ 的平行向量 $W$ 满足 $\dot W=-c\,\dot\gamma\times W$；右边与 $W$ 正交，所以 $\tfrac d{dt}|W|^2=0$。而 $\widetilde\nabla_{\dot\gamma}\dot\gamma=\ddot\gamma+c\,\dot\gamma\times\dot\gamma=\ddot\gamma$，故两联络的带参数测地线一样，都是匀速仿射直线。这两个联络不同，却都保欧氏范数且给出同一套测地线，说明不能在定理的唯一性里删去「无挠」。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 记 $Y^a_i=\partial y^a/\partial x^i$、$X^j_b=\partial x^j/\partial y^b$。链式法则给
$$
\ddot y^a=Y^a_i\ddot x^i+\frac{\partial^2 y^a}{\partial x^j\partial x^k}\dot x^j\dot x^k
=-\left(Y^a_i\Gamma^i_{jk}-\frac{\partial^2y^a}{\partial x^j\partial x^k}\right)
X^j_bX^k_c\dot y^b\dot y^c.
$$
故括号乘 $X^j_bX^k_c$ 后是新联络的系数 $\widetilde\Gamma^a_{bc}$。它仍只依赖位置，且对 $b,c$ 对称：调换两下标可同时调换旧下标 $j,k$。坐标改变会产生二阶导数项，说明系数不是张量；但产生的项本身仍对速度二次，所以方程有此形式与坐标无关。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 一维联络只有一个系数 $\Gamma(x)$，自动无挠。对正速度，$L=a(x)^2v^2/2$，所以 $D_xL=a^2v^2(a'/a-\Gamma)$；对负速度用 $b$ 替换 $a$ 得 $D_xL=b^2v^2(b'/b-\Gamma)$。平行移动保 $F$ 等价于两式都为零，故需且只需
$$
\Gamma=\frac{a'}a=\frac{b'}b.
$$
连通区间上该条件等价于 $(\log(a/b))'=0$，即比值为常数。它说明同一个沿切线的线性缩放必须同时适用于左右两个方向，不能独立调节二者。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 新单位球是 $\ell(x)^{-1}B_x$。在（15.1）中作 $v=\ell(x)^{-1}u$，分母乘 $\ell(x)^{-d}$，分子中还多两个线性读数的因子 $\ell(x)^{-2}$，故 $g_{\ell F}^*=\ell(x)^{-2}g_F^*$，对偶后得 $g_{\ell F}=\ell(x)^2g_F$。设沿从 $x$ 到 $y$ 的路径，$P$ 已保 $F$。对 $v\ne0$，保 $\ell F$ 等价于 $\ell(y)F_x(v)=\ell(x)F_x(v)$，即 $\ell(y)=\ell(x)$。连通流形的点可由分段光滑路径连起来，所以条件恰是 $\ell$ 为常数。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 令 $\rho_+=1/a$、$\rho_-=1/b$。单位区间是 $(-\rho_-,\rho_+)$，且 $d=1$，所以
$$
g_F^*(dx,dx)=\frac{3}{\rho_++\rho_-}\int_{-\rho_-}^{\rho_+}v^2\,dv
=\rho_+^2-\rho_+\rho_-+\rho_-^2,
\qquad
g_F(\partial_x,\partial_x)=(\rho_+^2-\rho_+\rho_-+\rho_-^2)^{-1}.
$$
反向度量在一维只交换 $\rho_+,\rho_-$，答案不变。一般维数中，它的单位球是 $-B_x$；作换元 $v\mapsto-v$，体积不变，$\alpha(v)\beta(v)$ 也不变，故仍有 $g_{F^{\mathrm{rev}}}=g_F$。因此仅凭平均出来的椭球无法读回这类正反不对称性。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 写速度为 $(x,y)$，把 $\sqrt{x^2+y^2}<1-bx$ 平方并配方，得到
$$
(1-b^2)\left(x+\frac{b}{1-b^2}\right)^2+y^2<\frac1{1-b^2}.
$$
椭圆内确有 $1-bx>0$：当 $b\ge0$，最右端 $x=1/(1+b)$，故 $1-bx\ge1/(1+b)>0$；$b<0$ 时对 $x$ 取反即可。中心为 $(c,0)$，$c=-b/(1-b^2)$，半轴 $A=1/(1-b^2)$、$B=1/\sqrt{1-b^2}$。令 $x=c+A u,\ y=B v$，在欧氏单位盘上均匀平均，$\mathbb E[u^2]=\mathbb E[v^2]=1/4$，$\mathbb E[u]=\mathbb E[v]=\mathbb E[uv]=0$。故 $g_F^*$ 矩阵为
$$
4\begin{pmatrix}c^2+A^2/4&0\\0&B^2/4\end{pmatrix}
=\begin{pmatrix}(1+4b^2)/(1-b^2)^2&0\\0&1/(1-b^2)\end{pmatrix}.
$$
对偶后的矩阵虽然一般不是标准欧氏矩阵，但各项与位置无关，故平坦坐标中的 Levi–Civita 系数仍全为零。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 环面上的全局平行标架由 $\mathbb R^d$ 的常向量场降下，绕任何圈平行移动都把这些向量带回自身，故完整 holonomy 群是平凡群。任何给定的强凸 Minkowski 范数都可复制到各点的同一个平行标架，或者直接从 $\mathbb R^d$ 的平移不变范数降下。平行移动保它，所以是 Berwald 度量。
式（15.1）给出的矩阵与位置无关，却不必为单位矩阵。例如 $F(v)=2|v|$ 时，命题 15.1 给 $g_F=4g_{\mathrm{eucl}}$。带参数测地线是 $x_0+tv$ 在环面中的投影，因为关联联络仍是原平坦联络；速度的方向、坐标值不变，但按 $F$ 或 $g_F$ 测得的常速数值由所选范数决定。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 在每个至少二维的因子中，特殊正交群在任一给定正半径的球面上传递；零向量单独构成一个轨道。独立使用两组旋转，就能将一对速度送到任意具有相同两个模长的一对速度。因此 $F_0$ 只能是 $(|v_1|,|v_2|)$ 的函数。将两个非零向量分别转到其反向不改变这两个模长，故 $F_0(-v)=F_0(v)$。
不过这两组旋转不改变两个模长的**比例**，因而并不在积的整个单位球面上传递。取例 15.4 的 $F_\varepsilon$，它的式子只依赖两模长，且足够小的非零 $\varepsilon$ 保证强凸。对两因子中各取单位向量，平行四边形左边为 $4$，右边为 $4+4\varepsilon$，不相等，所以仍可保持非 Riemann 的可逆范数。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** $\lambda=1-w^2$，在两个水平方向上，根号内都是 $\lambda+w^2=1$。故
$$
F(1,0)=\frac{1-w}{1-w^2}=\frac1{1+w},
\qquad
F(-1,0)=\frac{1+w}{1-w^2}=\frac1{1-w}.
$$
在竖直方向 $h(W,(0,1))=0$，故 $F(0,1)=1/\sqrt{1-w^2}$。逆着水流和顺着水流走同样地面距离的时间比为 $(1+w)/(1-w)$，正好等于式（16.6）的上界。竖直运动时间变长的原因则是必须把一部分自身速度用于抵消横向漂移。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 这里 $|\beta|_a=c$，所以 $\lambda=1-c^2$。由（16.4）得
$$
h=\lambda^2\,\mathrm dx^2+\lambda\,\mathrm dy^2,
\qquad W=-\frac c\lambda\partial_x.
$$
用新度量计算，$|W|_h^2=\lambda^2(c/\lambda)^2=c^2$，且 $W^\flat=-c\lambda\,\mathrm dx$。代回（16.3），$a$ 的 $\mathrm dx^2$ 系数为 $\lambda+c^2=1$，$\mathrm dy^2$ 系数为 $1$，没有交叉项；$-W^\flat/\lambda=c\,\mathrm dx$。这两项正是原数据。注意 $|W|_h=c$，不等于把坐标分量当作欧氏速度时的 $c/\lambda$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 由（16.5），每个所列协向量的欧氏对偶范数都是一，与 $W$ 配对的值分别是 $w,-w,0$。因此三个支持值为 $1+w,1-w,1$。第三个值可由自身速度 $(0,1)$、岸上速度 $(w,1)$ 达到；后者允许横向漂移。相反，$F(0,1)$ 规定地面位移必须严格竖直，需要以自身速度的横分量消掉 $w$。这只留下 $\sqrt{1-w^2}$ 的最大竖向速度，因此单位竖直位移要耗时 $1/\sqrt{1-w^2}$，并不与支持值 $1$ 冲突。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 对任意路径 $(16.7)$ 逐点给 $|\dot\gamma|_h/(1+\omega_0)\le F(\dot\gamma)\le|\dot\gamma|_h/(1-\omega_0)$。积分并在同一批有向路径上取下确界，得
$$
\frac{d_h(p,q)}{1+\omega_0}\le d_F(p,q)\le\frac{d_h(p,q)}{1-\omega_0}.
$$
将 $W$ 换成 $-W$ 就把速度球反射，故新范数满足 $F_{-W}(v)=F_W(-v)$。反转路径的参数交换起点终点并将速度改号，因此 $L_{F_{-W}}(\gamma)=L_{F_W}(\gamma^{\mathrm{rev}})$；取下确界得 $d_{F_{-W}}(p,q)=d_{F_W}(q,p)$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 向右的最大速度为 $1+\kappa x$，向左的最大速率为 $1-\kappa x$，均为正。于是单调行程分别耗时
$$
d_F(0,a)=\int_0^a\frac{\mathrm dx}{1+\kappa x}
=\frac{\log(1+\kappa a)}{\kappa},
\qquad
d_F(a,0)=\int_0^a\frac{\mathrm dx}{1-\kappa x}
=-\frac{\log(1-\kappa a)}{\kappa}.
$$
为了核对全局最短性，向右问题可用 $F(v)\ge v/(1+\kappa x)$，对 $v<0$ 右侧为负，这个下界仍成立。沿任何路径积分，右侧是一个势函数的端点差，正给单调方案的耗时；向左问题同理用 $F(v)\ge-v/(1-\kappa x)$。只要有一段非平凡反向运动，相应不等式严格，故折返不能改善。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 移动图中的终点是 $\Phi_{-T}(0,a)=(-wT,a)$。到达方程给 $w^2T^2+a^2=T^2$，故 $T=a/\sqrt{1-w^2}$。从原点走到移动终点的背景单位速度是 $(-w,a/T)=(-w,\sqrt{1-w^2})$。将岸边坐标复原时加回 $(wt,0)$，所以岸上轨迹为 $x(t)=(0,t\sqrt{1-w^2})$，$0\le t\le T$。向左的背景分量并非偏离目标，而恰好抵消漂移。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 求导有 $\dot x-W_{x(t)}=d\Phi_t(\dot\gamma)$，等距性给其范数为一。又因为 $\Phi_t$ 是等距流，Killing 条件写成
$$
(\mathcal L_W h)(U,V)=h(\nabla_UW,V)+h(U,\nabla_VW)=0.
$$
取 $U=V=\dot\gamma$，得 $h(\nabla_{\dot\gamma}W,\dot\gamma)=0$。黎曼测地线满足 $\nabla_{\dot\gamma}\dot\gamma=0$，故 $\frac{\mathrm d}{\mathrm dt}h(W,\dot\gamma)=h(\nabla_{\dot\gamma}W,\dot\gamma)+h(W,\nabla_{\dot\gamma}\dot\gamma)=0$。这和速度对应都是等距性的后果：一条控制向量被推前后范数不变，背景测地线的切向投影也沿路保持。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 代入 $\theta=\pi$，两方案时间为 $\pi/(1+\Omega)$ 与 $\pi/(1-\Omega)$，较小的是顺流的 $\pi/(1+\Omega)$。反向从 $\pi$ 到 $0$ 时，按沿流方向计算相对经度依旧是 $\pi$，故最短时间仍为 $\pi/(1+\Omega)$，只是现在走另一段顺流半圆。这一相等是对径点与旋转不变性的结果，不代表整个导航距离可逆。

从经度 $0$ 出发时，不唯一的目标经度是 $\pi(1+\Omega)>\pi$，对应的时间为 $\pi$；从 $\pi$ 出发时，同一个相对经度加到起点并模 $2\pi$，目标经度为 $\pi\Omega$。原先两次到经度相差 $\pi$ 的目标，和这种最短路分岔点并不相同。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 对 $-W$，背景流为 $\Phi_{-t}$，从 $p$ 到 $y$ 的到达方程是 $d_h(p,\Phi_T y)=T$。对 $W$，从 $y$ 到 $p$ 的方程是 $d_h(y,\Phi_{-T}p)=T$。等距性与黎曼距离的对称性给
$$
d_h(p,\Phi_T y)=d_h(\Phi_{-T}p,y)=d_h(y,\Phi_{-T}p).
$$
故两方程是同一个方程，唯一的非负根相同。若 $p=y$，这个根均为零，也覆盖了该情形。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 背景流为 $a\mapsto a+wt$ 模 $L$，故到达要求存在整数 $k$ 使 $|a+kL-wt|\le t$。比较最靠近零的非负升起值 $a$ 与负升起值 $a-L$，得
$$
d_F(0,a)=\min\left\{\frac{a}{1+w},\frac{L-a}{1-w}\right\}.
$$
第一项随 $a$ 增大，第二项随 $a$ 减小；两项相等的位置 $a=L(1+w)/2$ 取得最大值 $L/2$。这时移动图中的目标距原点恰为半周，背景中有两条不同的单位速最短半圆弧，分别沿正向与反向。经同一个可逆的移动变换得到两条不同最短导航弧，除此之外绕行更多圈会增加耗时，不会再给最短弧。

</div>

## 第十八章

<div data-mb-solution="ch18-sol01" data-mb-for="ch18-ex01">

**解。** 在 $x$ 坐标中喷流系数 $G=0$，$\partial_x\log\sigma=c$，所以 $S=-cv$。换到 $u$ 坐标，记速度为 $w$，置 $A(u)=\cosh u>0$，则 $v=A(u)w$、$F=A|w|$、密度系数为 $\sigma_u=e^{c\sinh u}A(u)$。对能量 $A^2w^2/2$ 用 Euler–Lagrange 方程得到 $A^2\dot w+AA'w^2=0$，所以 $G_u=(A'/2A)w^2$。于是
$$
S=\partial_wG_u-w\,\partial_u\log\sigma_u
=\frac{A'}{A}w-\left(c\cosh u+\frac{A'}A\right)w
=-c\cosh u\,w.
$$
这恰等于原来的 $-cv$。坐标改变单独改变了喷流迹和密度导数，合起来不变。

</div>

<div data-mb-solution="ch18-sol02" data-mb-for="ch18-ex02">

**解。** 平直圆坐标中 $G=0$，$S_\mu=-(\log\sigma)'v$。故所求方程等价于 $(\log \sigma)'=-a$。必要条件是把两边在一周积分，得到 $\int_0^{2\pi}a(x)\,dx=0$。若成立，原函数 $A(x)=\int_0^x a(s)\,ds$ 是光滑周期函数；取 $\sigma(x)=C e^{-A(x)}$，$C>0$，就得到一份正周期密度，且符合方程。任何其他解的对数与 $-A(x)$ 只差一个加法常数，所以这些就是全部解。

</div>

<div data-mb-solution="ch18-sol03" data-mb-for="ch18-ex03">

**解。** 对偶单位球只是欧氏对偶单位球平移 $b$，所以 HT 密度系数为一。用第七章在欧氏正交标架得到的 $\det g=(F(v)/|v|)^{n+1}$，
$$
\tau_{\mathrm{HT}}(x,v)=\frac{n+1}{2}\log\bigl(1+b(v)/|v|\bigr).
$$
由于 $b$ 非零，可取 $v$ 使 $b(v)\ne0$，此时畸变非零；换成 $-v$ 还会改变比值。能量与位置无关，Euler–Lagrange 方程使动量守恒，Legendre 可逆遂使速度守恒。上式不依赖位置且速度不变，故其沿测地线导数为零，也就是 $S_{\mathrm{HT}}=0$。

</div>

<div data-mb-solution="ch18-sol04" data-mb-for="ch18-ex04">

**解。** 能量为 $e^{2\psi}|v|^2/2$。把 Euler–Lagrange 方程两边除以 $e^{2\psi}$，得
$$
\dot v+2(\nabla\psi\cdot v)v=|v|^2\nabla\psi,\qquad
G=(\nabla\psi\cdot v)v-\tfrac12|v|^2\nabla\psi .
$$
第一个项的竖直散度是 $(n+1)\nabla\psi\cdot v$，第二项的是 $-\nabla\psi\cdot v$，故相对常系数 Lebesgue 密度 $S=n\,d\psi_x(v)$。乘密度因子 $e^{n\psi}$，按命题 18.4 应减 $d(n\psi)_x(v)$，于是正好消去。另可核对 $g=e^{2\psi}I$，所得密度 $e^{n\psi}|dx|$ 恰是它的黎曼体积。

</div>

<div data-mb-solution="ch18-sol05" data-mb-for="ch18-ex05">

**解。** 写 $a_+=1+b(x)$、$a_-=1-b(x)$。对每一条速度半轴，能量形如 $a_\pm(x)^2v^2/2$，所以 $\sqrt{\det g}=a_\pm(x)$，$\tau=\log(a_\pm/\sigma)$ 在该半轴上不依赖速度大小。非零初速度在短时间内保持同号，因而
$$
S_\mu(x,v)=
\begin{cases}
v\bigl(b'/(1+b)-\sigma'/\sigma\bigr),&v>0,\\
v\bigl(-b'/(1-b)-\sigma'/\sigma\bigr),&v<0.
\end{cases}
$$
因此删零纤维上每个点的二阶竖直导数都为零，但是两个纤维分支斜率的差为 $2b'/(1-b^2)$。若 $b'\ne0$，这个差不为零，不能通过减去同一个 $\sigma'/\sigma$ 让两个斜率同时为零。

</div>

## 第十九章

<div data-mb-solution="ch19-sol01" data-mb-for="ch19-ex01">

**解。** 从 $x=r e_1$ 沿 $+e_1$ 走到边界的参数是 $1-r$，沿 $-e_1$ 的参数是 $1+r$，故 $F_{\rm F}(x,e_1)=1/(1-r)$、$F_{\rm F}(x,-e_1)=1/(1+r)$。BH 情形分别乘 $(n+1)/2$，得到 $(n+1)/(2(1-r))$ 和 $(n+1)/(2(1+r))$。由 $\alpha$ 偶而 $\beta$ 奇，$\alpha(x,v)-\beta(x,v)=F_{\rm F}(x,-v)$。所以 HT 依序给 $(n+1)/(2(1+r))$、$(n+1)/(2(1-r))$，正好将前两个值互换。

</div>

<div data-mb-solution="ch19-sol02" data-mb-for="ch19-ex02">

**解。** 加上 $d\psi$ 只给固定端点路径加同一个长度差，所以原来局部有向最短的直线路线不变。对新范数应用直线射影因子公式，
$$
2\widetilde F\,\widetilde P=D_x\widetilde F[v]=D_xF_0[v]+D^2\psi(x)[v,v]
=2F_0P_0+D^2\psi(x)[v,v].
$$
两者的 HT 密度相同，因为余切单位球之间只有平移。命题 19.1 因而让密度导数项在相减时消去：
$$
S_{\mathrm{HT},\widetilde F}-S_{\mathrm{HT},F_0}
=(n+1)(\widetilde P-P_0)
=(n+1)\frac{\tfrac12D^2\psi(x)[v,v]-P_0\,d\psi_x(v)}{\widetilde F(x,v)} .
$$
不必假设 $F_0$ 是欧氏范数；用到的是两把尺在这一张图中都沿直线路线。

</div>

<div data-mb-solution="ch19-sol03" data-mb-for="ch19-ex03">

**解。** 原点的 $d\psi$ 为零，$D^2\psi=c I$，故
$$
S_{\mathrm{HT},\psi}(0,v)=\frac{(n+1)c|v|^2}{2|v|}=\frac{n+1}{2}c|v| .
$$
这对非零 $v$ 与 $-v$ 取同一个非零值。更换正密度只会从这两个值中分别减去 $d\phi_0(v)$ 与 $d\phi_0(-v)=-d\phi_0(v)$，因此两值之和保持 $(n+1)c|v|\ne0$。不可能两者同时变成零。

</div>

<div data-mb-solution="ch19-sol04" data-mb-for="ch19-ex04">

**解。** 令 $u=x/r$。BH 密度系数为一，所以相对一般径向密度，有 $S_\mu(x,u)=(n+1)/(2(1-r))-(\log\sigma)'(r)$。令它为零并积分，得到全部径向解 $\sigma(r)=C(1-r)^{-(n+1)/2}$，$C>0$；它在 $0<r<1$ 光滑。反向速度 $-u$ 把密度导数变号，但 BH 的项变成 $(n+1)/(2(1+r))$，因此
$$
S_\mu(x,-u)=\frac{n+1}{2(1+r)}+\frac{n+1}{2(1-r)}
=\frac{n+1}{1-r^2}>0 .
$$
只指定一个方向的消除还做得到，两个方向则被不变的偶部阻止。

</div>

<div data-mb-solution="ch19-sol05" data-mb-for="ch19-ex05">

**解。** 两个相反方向的 $S_\mu$ 都非负，所以它们的偶部非负；该偶部和 HT 密度计算出的相同。用局部欧氏坐标和定理 19.3 证明里的正系数公式，得到 $D^2\psi(x)[v,v]\ge0$ 对所有 $v$ 成立，故 Hessian 半正定，$\Delta\psi\ge0$。在平坦环面上用平坦体积积分，周期边界项抵消（也可直接用散度定理），所以 $\int \Delta\psi=0$。非负连续函数积分为零即恒为零；半正定 Hessian 的迹为零迫使 Hessian 恒为零。于是提升的周期函数是仿射函数，而它的线性部分在全秩周期格上必须为零，所以 $\psi$ 是常数。常数函数确也满足要求，取平坦体积密度即可。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

若 $y\ge x$，沿任意路径 $F_z(\dot z)\ge\dot z$，因此长度至少为 $y-x$，单调上行达到它。若 $y<x$，使用 $F_z(\dot z)\ge-\dot z/z$，单调下行取等，故距离为 $\log(x/y)$。所以从 $x$ 出发的闭球为

$$
 [xe^{-R},x+R].
$$

它在 $(0,\infty)$ 中紧，由正向 Hopf–Rinow 得正向完备。反向闭球是 $(0,\infty)\cap[x-R,xe^R]$；当 $R\ge x$ 时趋近端点 $0$ 的点列没有在此流形中收敛的子列，所以反向不完备。也可直接看到反度量朝零的长度有限。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

将全局下界沿任意路径积分得 $d(p,q)\ge a|p-q|$，即使反转两端也是如此。故正向 Cauchy 序列也是欧氏 Cauchy 序列：对任意两个大下标，按较小到较大使用条件即可控制对称的欧氏距离。其欧氏极限属于 $\mathbb R^n$，也就是流形拓扑的极限。由定理得正向完备；反度量的同一全局下界给反向完备。局部上界保证欧氏拓扑和有向距离拓扑一致，无需在整个非紧流形上统一。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

第一段长 $h(1+\beta)$，第二段长 $h$，总计 $h(2+\beta)$。从 $-he_1$ 到 $he_2$ 的直线位移是 $h(e_1+e_2)$，长度为 $h(\sqrt2+\beta)$。故后者少 $h(2-\sqrt2)>0$。两条路径的 $\beta v_1$ 项积分都是 $\beta$ 乘相同的横向净位移，因此差值只来自欧氏长度。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

若从参数 $s$ 到 $t$ 的子段并未达到 $d(\gamma(s),\gamma(t))$，由下确界定义可选一条严格更短的同向路径代替这一段，把起终点保持不变。整体长度严格下降，与原路径最短冲突。若翻转此子段，积分中的速度会变为相反向量，长度不必相同，竞争路径也属于另一个有向端点问题。因此这个代替论证只保证原有方向。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

若固定中心 $p$ 的所有闭球紧，则 $\overline B^+(q,R)\subseteq\overline B^+(p,d(p,q)+R)$ 由三角不等式成立。前者在流形拓扑中闭，因此是后者的紧闭子集。只有一个小球紧远远不够：例如欧氏度量的开区间 $(0,1)$ 中，中心 $1/2$ 半径 $1/4$ 的闭球紧，但单位速测地线可以在有限时间到达不属于流形的端点。

</div>

<div data-mb-solution="ch20-ex06-answer" data-mb-for="ch20-ex06">

取任一从 $p$ 到 $q$ 的分段光滑曲线 $c$。令 $a(t)=\langle p,c(t)\rangle/r^2$。由于 $\dot c(t)$ 垂直于 $c(t)$，$p$ 在该点切空间上的投影为 $p-a(t)c(t)$，其长度为 $r\sqrt{1-a(t)^2}$。因此

$$
|a'(t)|\le \frac{\sqrt{1-a(t)^2}}{r}|\dot c(t)|.
$$

在 $|a|<1$ 处，$\theta(t)=\arccos a(t)$ 满足 $|\theta'(t)|\le |\dot c(t)|/r$。要跨过 $a=\pm1$，先把 $a$ 截到 $[-1+\epsilon,1-\epsilon]$ 再取反余弦。截断角是绝对连续的，截平处导数为零，其余处满足同一上界。积分后令 $\epsilon\downarrow0$，便有 $\operatorname{Length}(c)\ge r\arccos(\langle p,q\rangle/r^2)$。连接两点的短大圆弧以这个角度扫过相同半径，达到下界。对跖点可用任一经过它们的半大圆，距离为 $\pi r=\pi/\sqrt\kappa$，其中 $\kappa=r^{-2}$。

</div>

<div data-mb-solution="ch20-ex07-answer" data-mb-for="ch20-ex07">

$H$ 是圆球面的开子流形，所以每面旗的曲率仍为 $r^{-2}$。从北极出发的子午线 $c(t)=r\cos(t/r)e_{n+1}+r\sin(t/r)e_1$ 是单位速大圆，直到 $t=\pi r/2$ 都可从内部趋近赤道，在该时刻的极限点不属于 $H$。所以这条曲线在 $H$ 中没有穿过该时刻的延长，且任取沿曲线趋向这个时刻的点列，都没有在 $H$ 中收敛的子列。于是 $H$ 不正向完备，也不紧。

在一维，$v$ 张成全切空间，故 $R_vv=0$ 便给 $\operatorname{Ric}(v)=0$。欧氏实直线是测地完备的，对任何 $\kappa>0$ 都形式上满足 $0\ge (n-1)\kappa=0$，却有无限直径。此时没有法向量可用于试探，(20.2) 的两端都为零。

</div>

<div data-mb-solution="ch20-ex08-answer" data-mb-for="ch20-ex08">

置 $L=\pi/\sqrt\kappa$ 后，(20.2) 中的最后一项为零。把 $\sum_i I_\gamma(W_i,W_i)$ 用它前面的积分表达式代入，再消去常数下界的贡献，得到

$$
\int_0^L \bigl[\operatorname{Ric}(v(t))-(n-1)\kappa\bigr]\sin^2(\pi t/L)\,dt=0.
$$

方括号中的量连续且非负，正弦平方在内部为正，所以方括号在内部恒为零，也由连续性在端点为零。若每面旗曲率至少为 $\kappa$，则 $R_v|_{v^\perp}-\kappa I$ 关于 $g_v$ 自伴且半正定。其迹恰是上述方括号，所有非负特征值之和为零，故 $R_v|_{v^\perp}=\kappa I$。

</div>

<div data-mb-solution="ch20-ex09-answer" data-mb-for="ch20-ex09">

任意非单位的 $m$ 次单位根乘法没有非零不动向量，故有限群的作用自由。它保 Hermitian 内积，从而保圆球面的黎曼度量。商 $M=S_r^3/C_m$ 是紧的连通黎曼流形且其度量局部与球面相同，故每面旗曲率是 $r^{-2}$，正向闭球都紧，由正向 Hopf–Rinow 得完备。$S^3$ 单连通，所以这是万有覆盖，$\pi_1(M)\cong C_m$。

若 $p,q\in S^3_r$，从 $[p]$ 到 $[q]$ 的曲线在 $p$ 处提升后结束于某个 $\zeta q$，得到距离下界。把原球面从 $p$ 到每个 $\zeta q$ 的最短大圆弧投影到商空间，就得到相同的距离上界。于是

$$
d([p],[q])=\min_{\zeta^m=1}d_{S_r^3}(p,\zeta q)
=r\arccos\!\left(\max_{\zeta^m=1}\frac{\operatorname{Re}\langle p,\zeta q\rangle_{\mathbb C^2}}{r^2}\right).
$$

单位根之和为零，所以这些实内积之和为零，最大的一个至少为零。这给出所有商距离的上界 $\pi r/2$。若取 $p=(r,0),\ q=(0,r)$，各实内积全为零，故距离达到该值。于是 $\operatorname{diam} M=\pi r/2$，而固定半径 $r$ 时基本群的阶 $m$ 可任意大。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

当 $y>p$ 时 $d(p,y)=2(y-p)$，因为单调向右达到由 $F(v)\ge2v$ 给出的下界。所以 $dr_y=2\,dy$，而起点微分为 $dl_p=-2\,dp$。切空间的单位球是区间 $[-1,1/2]$，故对协向量 $2$ 的线性函数，其最大值为 $1$，对协向量 $-2$ 则为 $2$。于是 $F^*(dr_y)=1,F^*(-dr_y)=2$，而正确的起点方程为 $F^*(-dl_p)=1$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

前章距离公式给 $l(p)=q-p$ 当 $p<q$，以及 $l(p)=\log(p/q)$ 当 $p>q$。所以 $dl_p$ 的坐标系数分别为 $-1$ 和 $1/p$。基点 $p$ 的切单位球是 $[-p,1]$，对协向量系数 $1$ 取最大值是在 $v=1$ 上给一，对系数 $-1/p$ 则是在 $v=-p$ 上给一。恰好这两个系数分别是上述两个 $dl_p$ 的负值。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

单位圆球面上从北极沿大圆走到南极的距离为 $\pi$。将沿同一大圆的时间写作 $\pi+s$，对 $|s|$ 很小，连到北极的较短大圆弧长度为 $\min(\pi+s,\pi-s)=\pi-|s|$。这个沿光滑曲线的复合函数在 $s=0$ 的左、右导数分别为 $1,-1$，故原距离函数在南极不可微。这里到南极的最短段可以沿不同经线，终点速度不唯一。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

取 $u(x)=\min(x,2-x)$。它在 $[0,2]$ 连续非负，$u(0)=0$，除 $x=1$ 外的导数为 $1$ 或 $-1$，所以几乎处处满足 $|u'|=1$。但从 $0$ 出发的距离是 $x$，例如 $u(3/2)=1/2$ 而距离为 $3/2$。所以只要求起点为零、非负和几乎处处 eikonal 方程，不能给出距离函数的唯一性；还需适当的全局选择或额外条件。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

由对偶范数定义与正齐次性，对任意有向速度 $v$ 都有 $du_x(v)\le F_x(v)$。沿从 $p$ 到 $q$ 的任一分段光滑路径积分，有 $u(q)-u(p)\le L_F(\gamma)$；再取下确界给 $d(p,q)$。交换端点得到 $u(p)-u(q)\le d(q,p)$，所以

$$
 -d(q,p)\le u(q)-u(p)\le d(p,q).
$$

这并未在同一个 $d(p,q)$ 上给出绝对值界：交换端点时，所用路径的方向改变了。

</div>

## 第二十二章

[返回第二十二章](22_cut_time_and_maxwell_points.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 对非零端点差 $q-p$，取一个在该向量处达到范数的支撑协向量 $\ell$，其余向量满足 $\ell(v)\le F(v)$。于是任意连接曲线的长度至少为 $\int\ell(\dot\gamma)\,dt=\ell(q-p)=F(q-p)$；直段正好取到此值。这一论证固定的是位移 $q-p$，不需要把它和 $p-q$ 的范数相等。课中的测地线方程对这种常系数范数也直接给常速直线：能量动量守恒，强凸 Legendre 映射在非零速度上单射，速度遂为常数。取 $q=p+t\xi$，便有 $d(p,q)=F(t\xi)=t$ 对所有 $t\ge0$ 成立。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 从原点到商空间给定点的最短距离，是到该点的全部平面提升中最短的欧氏距离。沿原测地线的平面提升是 $(tu_1,tu_2)$；长度平方的最小化，在两个坐标上分开选择周期整数。原提升在每个坐标都位于最近的区间，当且仅当 $|tu_i|\le L_i/2$ 对两坐标成立。所以
$$
\tau(u)=\min\left\{\frac{L_1}{2|u_1|},\frac{L_2}{2|u_2|}\right\},
$$
其中零分量的对应项按无穷大处理。若两条半周期界在同一时刻满足，两个坐标各有两个最近的提升值，组合成四个不同的平面端点；四条连接直段都等长，投影后仍有不同的起始速度，故正好四条最短段。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 单位速大圆从北极走 $\pi R$ 到南极，之前的大圆短弧都最短；再往前，沿同一大圆反方向的弧会更短。所以割时为 $\pi R$，割点是南极；从北极出发的所有大圆方向都能用相同长度到达它。把北极视为三维空间的向量 $p$，写
$$
\exp_p(v)=\cos(|v|/R)p+R\sin(|v|/R)\frac{v}{|v|}.
$$
在 $|v|=\pi R$ 的切向量圆周上，$\exp_p$ 恒为 $-p$，所以指数微分消去这条圆周的非零切向量，不可逆。多条最短段和共轭在这个例子里同时出现。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 两端点之差是 $\varepsilon(u+v)$。由 $\langle u,v\rangle=\cos\alpha$，直弦长度为 $\varepsilon\sqrt{2+2\cos\alpha}=2\varepsilon\cos(\alpha/2)$。因此省出的距离是 $2\varepsilon(1-\cos(\alpha/2))>0$。在掉头的极端 $\alpha=\pi$，端点重合而直弦长度为零，公式仍成立。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 固定任意 $t>\tau(\xi)$，有 $d(p,\gamma_\xi(t))<t$。测地流连续使 $\gamma_{\xi_j}(t)\to\gamma_\xi(t)$，而距离连续，所以对充分大的 $j$ 仍有 $d(p,\gamma_{\xi_j}(t))<t$。若割时不小于 $t$，初始区间结论会使时刻 $t$ 仍最短，矛盾。因此最终 $\tau(\xi_j)<t$，从而 $\limsup_j\tau(\xi_j)\le t$。让 $t$ 从右趋于 $\tau(\xi)$ 即得所需的不等式；它只控制上极限。

</div>

## 第二十三章

[返回第二十三章](23_finite_distance_branches_and_randers_cylinder.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 有 $b_1-b_2=2x-y^2$，所以相等曲线是 $x=y^2/2$。左侧 $b_1<b_2$，右侧 $b_2<b_1$。原点的两支微分分别为 $dx,-dx$；沿 $w=(w_x,w_y)$ 的右导数是 $\min\{w_x,-w_x\}=-|w_x|$，也能直接把 $x=t w_x,y=t w_y$ 代入再令 $t\downarrow0$ 得到。它在方向上不是线性的，故原点不可微。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 此时 (23.4) 给 $x_{\rm cut}\equiv a=L/2$，两个最近提升的水平位移是 $a,-a$，到达长度均为 $\sqrt{a^2+z^2}$。在取 $a$ 为经度代表的局部坐标中，左侧取第一支 $\sqrt{x^2+z^2}$，右侧取第二支 $\sqrt{(x-L)^2+z^2}$。故两侧导数分别为 $a/\sqrt{a^2+z^2}$ 和 $-a/\sqrt{a^2+z^2}$，一个正一个负，不可微。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 有 $a=1$、$D=\sqrt{1+(9/4)/(3/4)}=2$，故 $x_{\rm cut}\equiv1-(1/2)2=0\pmod2$。中点 $m=-1$，相邻两个提升位移是 $m-a=-2$、$m+a=0$。由 (23.2)，相应长度为 $\sqrt{4+9/4}-1=3/2$ 与 $3/2$，因为前者有一个负的线性项，才会和另一条欧氏距离较短的路径打平。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 把曲线倒过来走，对应的反度量为 $F^{\rm rev}(u,v)=F(-u,-v)=\sqrt{u^2+v^2}-\beta u$。因此在 (23.4) 中改用 $-\beta$ 得反向割迹 $x_{\rm rev}(z)\equiv a+\beta D$。由于 $2a=L$，这也就是 $-x_{\rm cut}(z)\pmod L$。在 $z=0$ 处两者经度相差 $2a\beta=L\beta$；当 $0<|\beta|<1$ 时差不是 $L$ 的整数倍，所以正反向割点并不重合。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 取连续代表 $x_c(z)=a-\beta\sqrt{a^2+z^2/(1-\beta^2)}$。这是 $z$ 的偶函数，$x_c'(0)=0$，且 $x_c''(0)=-\beta/[a(1-\beta^2)]$。若 $\beta\ne0$，首项偏移为二次；若 $\beta=0$，整支恒定。另一方面在 $z=0$ 附近的经度区间 $0<x<L$ 内，距离等于 $\min\{(1+\beta)x,(1-\beta)(L-x)\}$。当 $x\to x_c(0)$ 从左侧来，斜率是 $1+\beta$；从右侧来，斜率是 $\beta-1$。前一对计算量的是割迹位置随高度怎样变，后一对计算固定高度横穿割迹时距离怎样变；割迹本身光滑与距离跨割迹不可微可以同时成立。

</div>

## 第二十四章

[返回第二十四章](24_terminal_barriers_and_distance_differentiability.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 有 $|a|=|q|-\varepsilon$、$|q-a|=\varepsilon$，所以 $B_a(q)=|q|$，三角不等式给 $B_a(x)\ge|x|$。它在 $q$ 的梯度为 $(q-a)/|q-a|=q/|q|$。对任意 $x\ne a$，设 $e=(x-a)/|x-a|$，Hessian 为 $(I-e e^{\mathsf T})/|x-a|$，算子范数不超过 $1/|x-a|$。若 $|x-q|\le\varepsilon/2$，则 $|x-a|\ge\varepsilon/2$，故一致的上界是 $2/\varepsilon$。在二维及以上，$q$ 处垂直于 $e$ 的二阶导为 $1/\varepsilon$；不能任意把末段缩短并期待二阶常数不变。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 选在中点 $q$ 取得最小值的下标 $i$。由 $f(q)=f_i(q)$ 且 $f(q\pm h)\le f_i(q\pm h)$，
$$
f(q+h)+f(q-h)-2f(q)
\le f_i(q+h)+f_i(q-h)-2f_i(q)
\le C|h|^2 .
$$
最后一步在沿 $h$ 的线段上积分二阶导数即可。半凹不要求处处可微，例如两支 $x$ 与 $-x$ 的 Hessian 都是零，它们的最小值 $-|x|$ 在原点有折角。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** (24.3) 分别给 $\min_{\alpha}\alpha(h)+o(|h|)$ 与 $\min_{\alpha}\alpha(-h)+o(|h|)$。后一个最小值等于 $-\max_\alpha\alpha(h)$，因此
$$
r(y+h)+r(y-h)-2r(y)
=-\bigl(\max_{\alpha\in\mathcal P(y)}\alpha(h)-
         \min_{\alpha\in\mathcal P(y)}\alpha(h)\bigr)+o(|h|).
$$
括号是同一位移方向上的动量读数跨度，非负。若在固定方向确有跨度，中心二阶差就已经有严格负的一阶项；这与只控制其上界的半凹估计相容。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 指数坐标中 $|h|$ 就是南极到附近点的短大圆距离。该点到北极的球心角与到南极的球心角之和为 $\pi$，所以 $r(h)=\pi R-|h|$。北极到南极的最短半大圆涵盖南极的所有单位终端速度，欧氏化的切度量将它们的动量识别为所有单位协向量。对给定 $h$，最小读数为 $-|h|$，由与 $h$ 反向的单位协向量取到。因此定理中的展开在本例无余项，也显示有无穷多最短段时仍可使用动量公式。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 假设存在微分 $\lambda$。对位移 $tw$ 用动量 $\alpha_2$ 对应的上支撑，除以 $t>0$ 后取极限，得 $\lambda(w)\le\alpha_2(w)$。对位移 $-tw$ 用动量 $\alpha_1$ 对应的上支撑，得到 $-\lambda(w)\le-\alpha_1(w)$，即 $\lambda(w)\ge\alpha_1(w)$。这与 $\alpha_1(w)>\alpha_2(w)$ 矛盾。额外的最短段只会提供更多上支撑，不会解除这两个不等式的冲突。

</div>

## 第二十五章

[返回第二十五章](25_supergradients_and_viscosity_eikonal.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** 在 $z=0$ 的正向割点，两条最短段分别沿水平正、负方向到达，终端动量为 $(1+\beta)\,dx$ 和 $(\beta-1)\,dx$。故 $D^*r$ 由这两个端点组成，$D^+r=\{\lambda\,dx:\beta-1\le\lambda\le1+\beta\}$。对偶范数只测水平分量：若 $F(u,v)\le1$，因 $\sqrt{u^2+v^2}\ge|u|$，则 $-1/(1-\beta)\le u\le1/(1+\beta)$，且取 $v=0$ 可达到两个端点。于是
$$
F^*(\lambda\,dx)=\max\{\lambda/(1+\beta),-\lambda/(1-\beta)\}.
$$
在所给上微分区间内，两项均不超过 $1$，所以任意上测试都过次解条件；两端点仍各自读出单位动量。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 四个最近提升为 $(\pm L/2,\pm L/2)$，对应终端动量为 $(\pm1/\sqrt2,\pm1/\sqrt2)$，正负可独立选。凸包是方形 $[-1/\sqrt2,1/\sqrt2]^2$。四条路线都有单位终端速度，除此之外没有最短提升，所以可达梯度只含这四个顶点。中心 $(0,0)$ 是四个动量的平均，属于上微分，却不是可达梯度。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 记三份光滑上支撑为 $B_1,B_2,B_3$，都在所问终点贴住 $r$。取 $\phi=(B_1+B_2+B_3)/3$，其值仍不小于 $r$ 且在终点等于 $r$。梯度是三条已知动量的等权平均，即零。零协向量的对偶范数是零，而单位速最短段的动量对偶范数必为 $1$，所以这个梯度不能来自任意一条这样的到达路，不取决于是否还有其他最短路线。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 对 $u=1+|x|$，常函数 $1$ 从下面接触原点，导数为零，不满足超解所需的 $|\phi'(0)|\ge1$，故不是黏性解。对 $v=1-|x|$，从上面接触的导数 $\lambda$ 由右侧不等式得 $\lambda\ge-1$，由左侧不等式得 $\lambda\le1$，所以均满足次解条件。从下面接触会使右侧要求 $\lambda\le-1$、左侧要求 $\lambda\ge1$，无可能，因此超解条件在原点自动满足。离开原点两函数都光滑且满足方程，所以 $v$ 是该小区间的黏性解，而 $u$ 不是。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 对 $x>0$，朝 $0$ 的位移为负，按 $-v$ 计费得到 $\ell(x)=x$；对 $x<0$，位移为正，按 $2v$ 计费得到 $\ell(x)=-2x$。单位速度区间为 $[-1,1/2]$，故 $F^*(\lambda)=\max\{-\lambda,\lambda/2\}$。当 $x>0$ 时，$F^*(-\ell')=F^*(-1)=1$，但 $F^*(\ell')=F^*(1)=1/2$；当 $x<0$ 时，$F^*(-\ell')=F^*(2)=1$，但 $F^*(\ell')=F^*(-2)=2$。负号正是固定终点时需要的。

</div>

## 第二十六章　平面范数的余弦反演与正的方向权

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

令 $\phi(\theta)=\sqrt{a^2\cos^2\theta+b^2\sin^2\theta}$。在旋转基 $u_\theta,u_\theta^\perp$ 中，能量 Hessian 仍有行列式 $a^2b^2$；由（26.2）其行列式也是 $\phi^3(\phi+\phi'')$，因为矩阵为
$$
\begin{pmatrix}\phi^2&\phi\phi'\\
\phi\phi'&(\phi')^2+\phi(\phi+\phi'')
\end{pmatrix}.
$$
移过直角后，$\cos^2(\alpha-\pi/2)=\sin^2\alpha$，所以
$$
w(\alpha)=\frac{a^2b^2}{4(a^2\sin^2\alpha+b^2\cos^2\alpha)^{3/2}}.
$$
当 $a=b$ 时它恒为 $a/4$，积分恢复 $a|v|$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

计算得 $\phi+\phi''=1-(4m^2-1)c\cos(2m\theta)$，最小为 $1-(4m^2-1)|c|$。引理 26.1 给严格条件 $|c|<1/(4m^2-1)$。当取等时，（26.3）的权重连续非负且平均为 $1/4$，所以积分确为范数，$\phi$ 本身也处处正；但有若干角度使 Hessian 退化。当 $|c|$ 更大时，$\phi+\phi''$ 某处为负，沿该角度的横向切线，$F$ 的二阶导数为负，因此连凸性也没有。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

在恒等式（26.4）中代入 $w(\alpha)=\cos(2m\alpha)$ 并使用 $\cos(2m(\theta+\pi/2))=(-1)^m\cos(2m\theta)$。于是
$$
C(\cos(2m\cdot))(\theta)=\frac{4(-1)^m}{1-4m^2}\cos(2m\theta).
$$
正弦的移位乘子相同，所以把右侧余弦换成正弦即得第二式；两式的唯一性来自 $q''+q=0$ 没有非零 $\pi$ 周期解。常数的全周积分给 $C1=4$。若 $w(\alpha+\pi)=-w(\alpha)$，两对向部分逐项抵消，说明不限制对称性便有不可见的核。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

余弦变换恒等式给 $\phi+\phi''=4\cos^2\theta=2+2\cos 2\theta$，所以 $\phi=2-\tfrac23\cos 2\theta$。最小读数为 $4/3$，故非零量的读数严格正。恰在 $\theta=\pi/2$ 模 $\pi$，$\phi+\phi''=0$ 且 $\phi'=0$，于是（26.2）的横向 $b$ 项完全失去正性。$w$ 在一个开角区间为正，保证了三角不等式和非退化；显式角函数又给非零速度处光滑，二者都不要求能量 Hessian 处处正定。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

余切球由三个线段 $[-(1,0),(1,0)]$、$[-(0,1),(0,1)]$ 与 $[-(1,1),(1,1)]$ 相加。它是八组端点和的凸包：这些和除两次出现的原点外依次给
$$
(2,2),(0,2),(-2,0),(-2,-2),(0,-2),(2,0).
$$
原点是相反点的中点；其余六点依次围成严格转折的多边形，均为顶点。在 $v=(1,0)$ 处沿第二坐标方向求一侧导数：$F(1,s)=2+s+|s|$ 对 $|s|<1$ 成立，左右导数分别为零、二，故在该非零点不可微。

</div>

## 第二十七章　正的直线权与平面射影尺的反向刻画

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

在 $x=(r,0)$，加权因子为 $(1+\lambda r^2\cos^2\alpha)/4$。径向速度 $e_1$ 的积分用 $\int_0^{2\pi}|\cos\alpha|^3d\alpha=4\int_0^{\pi/2}\cos^3\alpha\,d\alpha=8/3$，得到 $1+2\lambda r^2/3$。切向速度 $e_2$ 的二次项用 $\int_0^{2\pi}|\sin\alpha|\cos^2\alpha\,d\alpha=4/3$，得到 $1+\lambda r^2/3$。从原点沿径向直段积分，由命题 27.1 得
$$
d_\rho(0,(r,0))=\int_0^r(1+2\lambda s^2/3)\,ds=r+2\lambda r^3/9.
$$

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

拆成常权 $1/4$ 与非负权 $\lambda t^2/4$。两部分的路径长度可分开相加。常权部分是欧氏长度，折线比直段长 $2\sqrt{a^2+h^2}-2a$。对于非负权部分，虽然允许在 $t=0$ 处为零，命题 27.1 的总变差下界并不需要严格正性；直段仍在每个方向达到那个下界，故折线在这一部分不可能更短。两部分相加即得所需；下界在 $h\ne0$ 时严格正。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

取 $A_j=\partial_{x_j}A$，则
$$
F_{x_1v_2}-F_{x_2v_1}=(A_1v_2-A_2v_1)/|v|.
$$
若射影平直，这对每个非零速度都为零。分别取 $v=e_1,e_2$，得 $A_2=A_1=0$；沿域内任意直段积分即知 $A$ 为常数。反面是欧氏尺的常数倍。在给定点速度，$A_1=2,A_2=0,v_2=1$，整个差恰为二，因此不是直段测地的尺度。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

对 $\theta$ 微分两次，二阶谐波乘 $-4$，所以
$$
w(x,\alpha)=\tfrac14\bigl[1+3\kappa(x_1+x_1\cos2\alpha+x_2\sin2\alpha)\bigr]
=\tfrac14\bigl[1+6\kappa\cos\alpha\,(u_\alpha\cdot x)\bigr].
$$
因此 $\rho(\alpha,t)=\tfrac14(1+6\kappa t\cos\alpha)$，它满足 $(\alpha,t)$ 换成 $(\alpha+\pi,-t)$ 时不变。圆盘内 $|t|<1$，故严格正；反演也保证原角函数确是一把强凸尺。由直段最短及 $x\mapsto\phi_x(\theta)$ 为仿射函数，沿直段的平均读数等于中点读数，故
$$
d_\rho(x,y)=L\bigl[1+\kappa(3m_1+m_1\cos2\theta+m_2\sin2\theta)\bigr].
$$
若两点重合，则直接取距离零，无需挑一个方向。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

任一路径的路长等于其欧氏长度加 $b$ 乘第一坐标的端点差，后一项与路线无关。欧氏长度由直段最小化，故这把尺也一样；$|b|<1$ 确保读数正（强凸也见第一章的 Randers 例子）。两程分别为 $1+b$、$1-b$，不等。而（27.2）的截距内积分取绝对值，交换两端距离完全不变。故这种非可逆射影尺不在正的无向直线权模型之内。

</div>

## 第二十八章　用超平面测长，为什么同一面要数两次

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

各对 $\pm e_j$ 的投影绝对值都是 $|v_j|$，故 $F_\nu(v)=\sum_j a_j|v_j|$，端点距离为 $\sum_j a_j|y_j-x_j|$。如果所有 $a_j>0$，非零向量至少一项非零，因而是范数。若 $a_j=0$，非零的 $e_j$ 读数为零，不再是范数。恰有一个权重为零时，两端距离为零当且仅当 $y-x$ 沿这根零权坐标轴。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

记 $J(u)=-u$。对任意无向超平面 Borel 集 $E$，由 $H(-u,s)=H(u,-s)$ 可得
$$
\int\!\!\int \mathbf 1_E(H(u,s))\,ds\,d(J_*\nu)(u)
=\int\!\!\int \mathbf 1_E(H(u,-s))\,ds\,d\nu(u).
$$
右边将 $s$ 换成 $-s$ 后，就是原推前对 $E$ 的测度，因此平均不改变它。在 $e_1$ 单独放单位质量时，各平行平面的截距已经用 $s\in\mathbb R$ 走完一次；平均后是两支各半的量，两支之和仍为一。由此分隔直段的权是 $|v_1|$，再除以二会少算一半。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

在 $0<s<1$，$t=\pm\sqrt{s}$ 都在参数区间内部，且导数 $2t\ne0$，带重数为二；在 $1<s<4$ 只剩 $+\sqrt{s}$，带重数为一；在 $s>4$ 则为零。负截距无原像，边界和切触截距不影响积分。两法向若采用偶分配则给相同读数，合计权一，故长度为 $2\cdot 1+(4-1)=5$。只计曾经过的面会只读到区间 $[0,4]$ 的长度四，漏掉了折返贡献的一。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

位移是 $(3,4,0)$，欧氏长度为五。由正文的球面积分归一化，$F_{2\sigma_2}$ 是欧氏范数，所以分隔权为五。往返中每个严格分隔两点的超平面都横截两次，其他超平面除端点截距等零测度情况外都不被横截。故带重数为十；把往返整段只按碰到的面去重，才仍是五。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

对每个 $u$，令 $g(t)=\langle\gamma(t),u\rangle$，$P=\int\max(g',0)$、$Q=\int\max(-g',0)$。投影总变差是 $P+Q$，投影端点差的绝对值是 $|P-Q|$，相等当且仅当 $P=0$ 或 $Q=0$。对分段 $C^1$ 函数，导数几乎处处同号，借助每段的微积分基本定理就等价于整个参数区间上的单调性。各方向的差为非负可测函数，方向积分为零当且仅当该差在 $\nu$ 几乎处处为零。对 $\ell^1$ 范数，所检查的方向只有坐标轴；折线 $(0,0)\to(1,0)\to(1,1)$ 的两个坐标都单调，长度二，恰为两端距离。

</div>

## 第二十九章　看对偶球的一个面，判断能不能用正权测长

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

对偶球是盒子 $[-2,2]\times[-1,1]\times[-3,3]$，因为它是三根加权坐标线段的和。朝 $e_1$ 的支撑面是 $\{2\}\times[-1,1]\times[-3,3]$，赤道上保留第二、第三坐标线段，面中心是 $(2,0,0)$。朝 $(0,1,1)$ 等价于其单位化方向，赤道只保留第一坐标线段，面为 $[-2,2]\times\{1\}\times\{3\}$，中心为 $(0,1,3)$。两种中心都来自非赤道质量的带符号向量和。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

令 $u_\pm=(1,\pm1)/\sqrt{2}$，各法向对的总质量取 $1/\sqrt{2}$（两端各半），则
$$
F_\nu(x,y)=\tfrac12\bigl(|x+y|+|x-y|\bigr)=\max(|x|,|y|).
$$
最后一个等式可令 $|x|\ge|y|$，两项 $x\pm y$ 同号或一项为零，和就是 $2|x|$；交换二变量覆盖其余情形。对 $d\ge3$，对偶球是 $\operatorname{conv}\{\pm e_i:1\le i\le d\}$。法向 $(1,1,1,0,\ldots,0)$ 的支撑面恰由 $e_1,e_2,e_3$ 张成，其他顶点的读数小于一；这是非中心对称的三角形，违反（29.4）。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

若 $\nu$ 为总质量 $\pi/2$ 的均匀角测度，则 $F_\nu(e_1)=\tfrac14\int_0^{2\pi}|\cos\theta|\,d\theta=1$，再由旋转不变性得 $F_\nu=\|\,\cdot\,\|_2$，对偶球即单位圆盘。任何弧上点到本弧中点的角距离不大于 $\pi/m$，欧氏距离也不大于 $\pi/m$。偶数 $m$ 保证中点成反向对。对每个单位向量，投影绝对值在移动这些质量时至多改变 $(\pi/m)(\pi/2)=\pi^2/(2m)$；取支撑函数的最大差得到所需 Hausdorff 距离界。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

三个方向可取 $e_1,e_2,(1,1)/\sqrt{2}$，各法向对总权依次为 $1,1,\sqrt{2}$。它们表示的凸体是三条线段之和，故是多胞体；任何其他表示也依命题 29.4 只需考察有限支撑。$F$ 分别在 $x=0$、$y=0$、$x+y=0$ 的非原点处不光滑，因为每点恰有对应的一个绝对值项在变号。有限方向表示在所有投影严格非零的开集内都是局部线性的，所以这三条线各必须是某一个法向的垂直线。没有一种法向对可以给出两条不同的线，因此最少需要三组。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

赤道部分按习题 29.3 的归一化给 $\sqrt{x^2+y^2}$；两极部分给 $|z|$。对偶球为平面单位圆盘加竖直线段 $[-e_3,e_3]$，即实心圆柱。对 $e_3$，赤道测度全部留在 $\nu_0$ 中，两个极点给 $x_{e_3}=e_3$；面是高度一处的整张圆盘。对 $e_1$，两极恰在 $\{u:u_1=0\}$，平面赤道与该条件相交的两点没有连续质量。由圆内反射对称性和 $e_1$ 方向积分为一，$x_{e_1}=e_1$，故面为 $e_1+[-e_3,e_3]$。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** 对实向量 $u,v$，有 $\max(u+v)\le\max u+\max v$、$\min(u+v)\ge\min u+\min v$，故 $\operatorname{osc}(u+v)\le\operatorname{osc}(u)+\operatorname{osc}(v)$。把 $\log x-\log z$ 拆成 $(\log x-\log y)+(\log y-\log z)$，再除以二，得三角不等式。振幅为零当且仅当对数之差是常向量，即 $x=cy$、$c>0$。所以不同射线距离为正，同一射线上的不同向量可能距离为零。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** 两行的原始比值是 $4,1/4$，故 $R(A)=16$，像直径为 $\log4$，最佳系数为 $(4-1)/(4+1)=3/5$。在 $u_1=u_2$ 处，微分的两行分别为 $(4/5,1/5)$ 和 $(1/5,4/5)$。故输出两分量之差是输入两分量之差的 $3/5$，这里微分正好达到上界。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 若最大交比为一，由互换两列会取倒数可知，每个交比都必须为一。这等价于 $a_{ik}/a_{jk}$ 对列 $k$ 恒定，故任意两行成比例；正矩阵非零，秩恰为一。反过来，正的秩一矩阵各行成比例，交比均为一。每个交比的分子与分母都恰包含相同的两行因子和两列因子，称量时它们全部相消，故正的行列缩放保持最大交比。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 取 $q=(1/5,4/5)$，$p=(4/5,1/5)$，比值是 $4,1/4$，且其在 $q$ 下的均值为一。全变差为 $(|3/5|+|-3/5|)/2=3/5$。极端比值之比为 $B=16$，(30.1) 给 $(\sqrt{16}-1)/(\sqrt{16}+1)=3/5$，所以取等。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 连用两个全局收缩式，$d_{\rm H}(BAx,BAy)\le\tau(B)d_{\rm H}(Ax,Ay)\le\tau(B)\tau(A)d_{\rm H}(x,y)$。由于 $\tau(BA)$ 是最佳常数，这就给出所求。对 $A=B=\begin{pmatrix}4&1\\1&4\end{pmatrix}$，有 $BA=\begin{pmatrix}17&8\\8&17\end{pmatrix}$，其交比极值是 $(17/8)^2$，故 $\tau(BA)=(17-8)/(17+8)=9/25=\tau(A)^2$。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** $\|x-y\|_1\le\|x\|_1+\|y\|_1=2$。另一方面，令 $d=d_{\rm H}(x,y)$，比值的最小与最大之间夹着一，最大与最小之比为 $e^{2d}$，故 $e^{-2d}\le x_i/y_i\le e^{2d}$。由 $1-e^{-2d}\le e^{2d}-1$，有 $\|x-y\|_1=\sum_i y_i|x_i/y_i-1|\le e^{2d}-1$。代入 (31.2)，得到
$$
\|T^r x-v\|_1\le \min\{2,\exp(2\tau(A)^r d_{\rm H}(x,v))-1\}.
$$

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** $Ax=(1+3s,4-3s)$，坐标和为五，故 $s_{r+1}=(1+3s_r)/5$。不动坐标为 $1/2$，所以 $s_r-1/2=(3/5)^r(s_0-1/2)$。沿 $(1,1)$ 与 $(1,-1)$ 的特征值分别为五与三，谱比恰为 $3/5$，同最佳射影收缩率一致。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 特征方程为 $\zeta^2-\zeta-1=0$，正根 $\phi=(1+\sqrt5)/2$ 给正方向 $(\phi,1)$；另一根为 $(1-\sqrt5)/2=-1/\phi$，所以谱比为 $\phi^{-2}=(3-\sqrt5)/2$。矩阵平方的最大交比是二，故两步系数为 $(\sqrt2-1)/(\sqrt2+1)=(\sqrt2-1)^2$，平方根为 $\sqrt2-1$。由 $(\sqrt5+2\sqrt2)^2=13+4\sqrt{10}>25$，可知 $\sqrt5+2\sqrt2>5$，亦即 $(3-\sqrt5)/2<\sqrt2-1$。这里射影估计较宽，并非处处等于次主谱比。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 恒等矩阵固定每条正射线，归一不动点不唯一。交换矩阵在开线段上唯一不动点是 $(1/2,1/2)$，但任何不同于它的点 $(s,1-s)$ 都与 $(1-s,s)$ 交替，不会收敛。两个例子的任意正整数次幂都仍有零元，不能使用命题 31.3 的正幂假设。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 若 $A^\mathsf T w=\lambda' w$，则 $w^\mathsf TAv=\lambda w^\mathsf T v=\lambda' w^\mathsf T v$，而 $w^\mathsf T v>0$，所以 $\lambda'=\lambda$。记 $y=D_v^{-1}x$，在 $B=\lambda^{-1}D_v^{-1}AD_v$ 下迭代时，权 $\pi_i=w_i v_i/(w^\mathsf T v)$ 的均值由 $\pi^\mathsf T B=\pi^\mathsf T$ 保持。由 (31.4)，$B^ry$ 的振幅至多 $\tau(A)^r\operatorname{osc}(y)$；各分量因此都趋向它们保持不变的加权均值 $\pi^\mathsf T y=w^\mathsf T x/(w^\mathsf T v)$。最后乘回 $D_v$ 就得题意极限。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 两份非空且不交的名单只能分别为单元集，归一后的偏移都为零。若 $I=\{1\},J=\{2\}$，函数为 $(x_1-x_2)/2$，对应第二重心坐标为一的端点；名单互换时函数为 $(x_2-x_1)/2$，对应第一坐标为一的端点。它们分别来自对数相对坐标朝两端发散。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** 充分大的 $t$ 下最小坐标是零、最大坐标是 $t$。有限低偏移是 $u_1=0,u_2=2$，有限高偏移是 $v_3=3,v_4=0$。所以
$$
h(x)=\tfrac12\bigl(\max(x_1,x_2-2)+\max(-x_3-3,-x_4)\bigr).
$$
两个参数值之差形如 $(0,0,t-s,t-s)$，范数是 $|t-s|/2$，速度是 $1/2$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 两条射线的最高坐标总是第一项，它在 softmax 中指数地压过另外两项，故欧氏极限都是 $(1,0,0)$。第一条射线的最低名单是 $\{2\}$，给 $h_1=(x_2-x_1)/2$；第二条最低名单为 $\{3\}$，给 $h_2=(x_3-x_1)/2$。例如取 $x=(0,1,-1)$，第一份为 $1/2$，第二份为 $-1/2$。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 对 $ta$，某个低偏移保持有限当且仅当 $a_i=\min a$，在该条件下它恒为零；高偏移同理对应 $a_j=\max a$ 且恒为零。所以只会出现两组偏移全零的视界函数。反过来，给两非空不交名单，令 $a_i=0$ 在 $I$ 上、$a_j=1$ 在 $J$ 上，其余取 $1/2$，便实现零偏移数据。当 $m\ge3$ 可以让一份名单有两个坐标并带不同偏移，依正文它仍来自某条仿射射线，却不能来自从原点出发的直线射线。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 四个读数取负号成为 $u_i+v_j$ 的两行 $(0,3),(2,5)$。取每行最小值得 $u=(0,2)$，取每列最小值得 $v=(0,3)$。对应函数为 $\tfrac12(\max(x_1,x_2-2)+\max(-x_3,-x_4-3))$。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 两份差为 $u-u'=(-1,2)$ 与 $v-v'=(3,-1)$，所以 $H(\xi,\eta)=(2+3)/2=5/2$。反向差为 $(1,-2)$ 与 $(-3,1)$，故 $H(\eta,\xi)=(1+1)/2=1$。相加得 $\delta=7/2$，也等于 $(3+4)/2$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 删第一项留下 $I'=\{2\}$，新偏移为零，从 $\xi$ 走向这一份图所需代价为 $3/2$。删第二项留下 $I'=\{1\}$，代价为零。两个方向相反时，第一份图要求重新找回已删的坐标，包含条件不成立，代价都是无穷。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** $I,J$ 都是单元集时有 $3\cdot2=6$ 种，偏移唯一，各是点。若一份有两项，另一份只能是剩余的单元集，选它有三种，再选哪份名单单元有两种，所以另有六条直线。对本题固定名单，对称距离是
$$
\tfrac12|(u_1-u'_1)-(u_2-u'_2)|=|s-s'|,
$$
因为高偏移块只有一个编号。给任意 $s$，取 $u_1=\max(2s,0)$、$u_2=\max(-2s,0)$ 就实现它，故坐标覆盖整条实线。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 在 $h(x-a)$ 中，低偏移先变为 $u_i+a_i$，高偏移先变为 $v_j-a_j$。分别减去各自块内的最小值，就是减掉 $h(-a)$ 后的归一数据；有限名单不变。对相同名单的两份函数作相同操作，差值只会在每块上加一个共同常量，故幅度及 (33.3) 不变。名单不同时距离本来无穷，平移后仍无穷。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 若右边至少一项无穷，不等式自动成立。否则三份函数的低名单依次嵌套 $I''\subset I'\subset I$，高名单也一样。于 $i\in I''$ 有 $u_i-u''_i=(u_i-u'_i)+(u'_i-u''_i)$；分别以 $I'$ 和 $I''$ 上的最大值控制两项，高偏移同理，代入 (33.2) 即得三角不等式。但有向代价可能不对称、可能为无穷，甚至一向为零而两张图不同（练习 33.2），所以不是通常的度量。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 对每个单位法向，$F(J\nu)=1$，故 $\varphi=1$，Wulff 体为欧氏单位圆盘。$\kappa_\varphi=1/(h+h'')$ 是欧氏曲率。半径 $R$ 的圆有 $h=R$，所以 $\dot A=R\int f\,d\theta$、$\dot P=\int f\,d\theta$，即 $\dot P=\dot A/R$，与圆上常曲率 $1/R$ 一致。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** $\varphi+\varphi''=1-3\varepsilon\cos2\theta>0$，这是 Wulff 体的曲率半径。面积为
$$
\tfrac12\int(1+\varepsilon\cos2\theta)(1-3\varepsilon\cos2\theta)\,d\theta
=\pi-\tfrac32\pi\varepsilon^2.
$$
对 $h=\lambda\varphi$，曲率半径乘 $\lambda$，故 $\kappa_\varphi=1/\lambda$ 处处相同。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 逆时针减顺时针的权差为 $\varphi(\theta)-\varphi(\theta+\pi)=2\varepsilon\cos3\theta$。曲率半径是 $1-8t\cos3\theta$，故周长之差为
$$
2\varepsilon\int_0^{2\pi}\cos3\theta(1-8t\cos3\theta)\,d\theta
=-16\pi\varepsilon t.
$$
常线性速度代价在法向上只产生一次谐波，与任何曲率半径配对都为零；这里是不被这种平移解释的三次谐波。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 在半径 $R$ 的圆上，$\kappa_\varphi=(1-3\varepsilon\cos2\theta)/R$ 不恒定，已可判定不是驻点。显式取 $f=\varepsilon\cos2\theta$，面积导数为零，而周长导数为 $\varepsilon\int\cos2\theta(1-3\varepsilon\cos2\theta)\,d\theta=-3\pi\varepsilon^2<0$。可用文中的整体缩放把面积精确固定，不改变这项导数。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 面积为二次型，所以
$$
A(h+tf)=A(h)+t\int f(h+h'')\,d\theta+t^2 A(f)
       =A(h)+t^2A(f),
$$
其中 $A(f)=\tfrac12\int(f^2-f'^2)$ 只是二次型值，不必是某个凸体面积。缩放因子 $[1+t^2A(f)/A(h)]^{-1/2}=1-t^2 A(f)/(2A(h))+O(t^4)$。因一阶项确为零，初始法向速度不被改动。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 此时 $A_W=\pi$、$\lambda=h_0$、$q=0$；去掉常数和一次平移后剩 $g_-$。用三角函数正交性，$E(g_-,g_-)=\frac\pi2\sum_{k\ge2}(k^2-1)(c_k^2+d_k^2)$，所以
$$
P^2-4\pi A=2\pi^2\sum_{k\ge2}(k^2-1)(c_k^2+d_k^2).
$$
常数缩放与一次平移都不贡献亏量；真正改变形状的最低频率 $k=2$ 已有正权。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 指定频率在 $\varphi$ 中缺失，故 $\mathcal B(\cos k\theta,\varphi)=0$。于是 $\lambda=1$，且 $g=t\cos k\theta$。它的能量为 $\pi(k^2-1)t^2/2$，均值为零，因此 $\Delta=2\pi A_W(k^2-1)t^2$。这不是仅有二阶主项；在该支撑函数族内公式恰为二次。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** 取 $g_-^*=\varphi_-$ 及 $g_0^*=E(\varphi_-,\varphi_-)/(\pi\varphi_0)$，令 $g^*=g_0^*+g_-^*$。则 $\mathcal B(g^*,\varphi)=0$，而 (35.2) 的 Cauchy–Schwarz 取等。用 $h_t=\varphi+t g^*$，取足够小的非零 $t$ 时，$h_t+h_t''>0$，它确是光滑正曲率凸体的支撑函数。由于配对为零，$\lambda=1$，归一后的偏差为 $t g^*$，故 (35.3) 下界取等。这也核对了该能量控制常数在这样的支撑变形中不能普遍提高。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 由积分平均，$|g_0|\le(2\pi)^{-1/2}\|g\|_2$。再将 $\|g\|_\infty\le |g_0|+\sqrt{2\pi}\|g'\|_2$ 的两项用 Cauchy–Schwarz 合并，得到
$$
\|g\|_\infty\le
\sqrt{\left(2\pi+\frac1{2\pi}\right)
\left(\tfrac{10}3+2q^2\right)
\frac{\Delta}{4A_W(1-q^2)}}.
$$
支撑函数逐向相差至多 $r$ 时，$K$ 包含于对方加半径 $r$ 的圆盘，且对方同样包含于 $K$ 加该圆盘；这是 Hausdorff 距离不超过 $r$。取上式的 $r$ 即得结论。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** $\pi$ 周期的 $\varphi$ 只含偶频，故 $\cos3\theta$ 不与它配对；一次项也不配对。于是 $\lambda=2$，配平体为 $2W$ 平移 $(a,b)$，剩下 $g=t\cos3\theta$。由练习 35.2 的同一计算，$\Delta=16\pi A_Wt^2$，两体支撑距离恰为 $|t|$。可见长度亏量的平方根与支撑距离在这个族上同阶。

</div>


## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 两个正向坐标商为 $1/4,2$，故 $M(x/y)=2$；反向为 $4,1/2$，$M(y/x)=4$。所以 $d_T=\log4,\ d_H=\tfrac12\log8$。平衡两对数等价于 $2/c=4c$，唯一正解 $c_{\rm opt}=1/\sqrt2$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 同射线两点 $rx,sx$ 的距离为 $|\log(r/s)|$；正齐次使它们送到 $rF(x),sF(x)$，仍取相同距离。Hilbert 把这一方向的伸缩识别成同一点，射线内的距离本就为零，因此它的严格收缩只需比较不同射线。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 设 $e^{-r}X\le Y\le e^r X$，其中 $r=d_T(X,Y)\ge0$。$C\ge0$ 给 $e^{-r}C\le C\le e^r C$，逐边相加便得 $e^{-r}(X+C)\le Y+C\le e^r(X+C)$，所以不扩大距离。关键是相加的矩阵自己在闭锥里；不能对任意对称 $C$ 作同样推断。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** $W=\begin{pmatrix}3/2&1/\sqrt2\\1/\sqrt2&2\end{pmatrix}$，迹 $7/2$、行列式 $5/2$，故特征值为 $1,5/2$，距为 $\log(5/2)$。取逆是等距，故逆矩阵对的距离也相同；不必逐项求逆再做一次特征值计算。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 将 $e^{-r}x\le y\le e^r x$ 送入 $F$，由保序和 $\alpha$ 次齐次得到 $e^{-\alpha r}F(x)\le F(y)\le e^{\alpha r}F(x)$，所以距离至多乘 $\alpha$。若 $\alpha=0$，对任一对内点两像的距离都为零，$F$ 在锥内部必为常值。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** $W=\operatorname{diag}(4,1/9)$，故 $\gamma(t)=\operatorname{diag}(4^t,9^{1-t})$，总长度为 $\max(\log4,\log9)=\log9$。中点是 $\operatorname{diag}(2,3)$。特征值四严格介于 $1/9$ 与九之间，故标准中点不是唯一中点。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** $r=\log2$，第一坐标的两界恰在二相遇，所以 $Z_{11}=2$。半正定矩阵 $2I-Z$ 的第一对角元为零，故消去第一坐标向量，迫使 $Z_{12}=Z_{21}=0$。第二坐标两组约束都是 $1/2\le Z_{22}\le2$，所以全部中点正是 $\operatorname{diag}(2,z)$，$z$ 在这个闭区间。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** $D=\log4$、$r=\log2$。第一坐标由 $e^{-r}W$ 的下界、$e^rI$ 的上界夹成二；第二坐标由 $e^{-r}I$ 的下界、$e^rW$ 的上界夹成 $1/2$。在第一坐标对半正定差矩阵 $2I-Z$ 取等即可使非对角项为零，所以唯一中点是 $\operatorname{diag}(2,1/2)$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 该线段速度是
$$
\max\left(\frac3{1+3t},\frac{3/4}{1-3t/4}\right).
$$
两项在 $t=1/2$ 相等，之前第一项大，之后第二项大。两段积分各得 $\log(5/2)$，总长 $2\log(5/2)=\log(25/4)$，严格超过最短长 $\log4$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 极端谱条件成立时，任一匀速测地线的半程点必须等于标准中点。在标准曲线上任选不同的 $s,t$，两点比矩阵的特征值是原特征值的 $(t-s)$ 次幂，仍满足对应区间的极端谱条件（必要时交换端点）。反复在半区间应用中点唯一性，所有二进有理参数处的点都确定，再由连续性得到整条测地线。若有不同中点，将到该中点的两条标准测地段拼起来，总长度正等于端点距离。按统一速度参数化后，任意子段也必须最短，否则可以替换它缩短整条路线，所以得到另一条匀速测地线。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 反范数为 $\ell^1$；这里 $|[x,y]|=5$，$N_{\mathrm a}(y)=3$，故最小距离为 $5/3$。取 $t=-1/3$ 时向量为 $(5/3,5/3)$，两坐标的最大绝对值正好为 $5/3$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** $\ell^4$ 范数在非零点处的梯度方向是 $(x_1^3,x_2^3)$。在 $x$ 处与 $y$ 的内积为 $8-8=0$，故 $x\perp_N y$；在 $y$ 处梯度方向 $(512,-1)$ 与 $x$ 的内积为 $510\ne0$，故反向不正交。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 新单位球是 $\lambda^{-1}K$，而面积泛函另乘 $b$，所以 $N'_{\mathrm a}=(b/\lambda)N_{\mathrm a}$。若 $N_{\mathrm a}=cN$，代入 $N=N'/\lambda$，得 $N'_{\mathrm a}=(bc/\lambda^2)N'$。因此对任意固定的径向缩放，都可相应选择面积尺度使比例变为一。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 按 $A=\operatorname{diag}(2,3)$，反范数为 $N/6$。例如取 $x=(1,1)$、$y=(9,-4)$，在 $N$ 的内积下 $4\cdot9+9\cdot(-4)=0$，因此双向垂直；而欧氏内积为 $9-4=5$，不为零。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 沿 $y$ 平移 $x$ 后第二坐标仍为一，故不可能使 $\ell^\infty$ 长度小于一；把 $y$ 沿 $x$ 平移 $-1/2$，得到 $(1/2,-1/2)$，使原长度一变成 $1/2$。在 $\ell^1$ 中，$\|y+t x\|_1=|1+t|+|t|\ge1$，所以 $y\perp_{\ell^1} x$，与 $\ell^\infty$ 正交的反向箭头一致。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** 同号给 $N(1,1)=2^{1/4}$，异号给 $N(-1,1)=2^{3/4}$，乘积为二，等于 $|[(1,1),(-1,1)]|$。因该范数已自反极，(38.2) 的右侧就是两长度的乘积，故这对矢量确实双向 Birkhoff 正交。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** 第一象限方格的正极是 $u+v\le1$ 的三角形；在第二象限放进去后，得到 $N(x,y)=\max(|x|,|y|,|x-y|)$。正文从第一象限三角形出发，额外限制在同号象限，给 $|x+y|$。两六边形由反转一个坐标轴互换。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** 对 $u,v\ge0$，线性函数 $ux+vy$ 的最大值在 $(1,s)$ 或 $(s,1)$ 取得，因为这两点逐坐标支配剩余顶点。因此约束是 $u+sv\le1$、$su+v\le1$，另有 $u,v\ge0$。当 $s\downarrow0$，约束趋于单位方格；$s\uparrow1$ 时，两者合成 $u+v\le1$ 的三角形。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 用 $e_1,e_2$，平行四边形恒等式右侧应为 $2N(e_1)^2+2N(e_2)^2=4$。实际左侧为 $2^{2/p}+2^{2/p'}$；两项乘积是 $2^2=4$，且 $p\ne2$ 时不同，所以算术–几何平均不等式使其严格大于四。于是该范数不来自任何内积，同时 $K=K_{\mathrm a}$ 仍保证正交对称。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 中心椭圆可写作 $x^{\mathsf T}Ax=1$，$A$ 对称正定。令 $x=(\cos\theta,\sin\theta)$，左边是常数与 $\cos2\theta,\sin2\theta$ 的线性组合；在一个开区间恒为一，三项系数必须使它在整圆恒为一，从而 $A=I$。正文单位球含这样的圆弧，但在扰动区非圆，故不是椭圆；内积范数进一步作任意线性坐标变换时单位球仍是椭圆，并不能把这个反例变成内积范数。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** 收缩是奇次数导子，但 $d\alpha$ 为偶数次形式，因此 $\iota_Y(d\alpha)^n$ 的 $n$ 个求和项符号一致，都为 $\alpha\wedge(d\alpha)^{n-1}$。径向场 $Y$ 在单位余切球上满足 $Y(F^*)=F^*=1$，正向指向外部，故其收缩辛定向体积所得的边界形式具有正确正向。底边界那一面只能有 $n-1$ 个独立底方向，$\alpha$ 含一个底微分而每个 $d\alpha$ 含一个底微分，合计 $n$ 个，故其限制必为零。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** 对固定 $\xi$，函数 $p_r\mapsto H(\xi,p_r)$ 严格凸，交区间里有内部点使其小于 $1/2$，故左端导数严格负、右端严格正。Hamilton 方程法向底速度为 $\dot r=H_{p_r}$，右端入口、左端出口。由于 $r=0$ 的切向微分 $dr=0$，入口截面上 $\alpha=\sum_{i<n}\xi_i dx'^i$；通量为 $|(d\alpha)^{n-1}|=(n-1)!|d\xi\,dx'|$。收缩 Reeb 场得到的整个 Jacobian 已被此形式记录，不需再乘一个所选辅助欧氏速度因子。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** 此时 $\operatorname{Vol}_{HT}(M)=\omega_nR^n$，边界 HT 体积为 $n\omega_nR^{n-1}$。代入得 $\bar\tau=(\omega_n/\omega_{n-1})R$。$n=2$ 用 $\omega_2=\pi,\omega_1=2$ 得 $\pi R/2$；$n=3$ 用 $\omega_3=4\pi/3,\omega_2=\pi$ 得 $4R/3$。注意所平均的是归一化入口通量而非均匀选择一对边界端点。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** 常值范数下从 $x$ 到 $y$ 的直线长为 $|y-x|+b\cdot(y-x)$，反向为 $|y-x|-b\cdot(y-x)$，若点积非零则二者不同。由 (7.4)，余切球只是欧氏余切球平移，故内部 HT 体积不变；边界诱导范数也只是加上 $b$ 向切空间的限制一形式，边界 HT 体积同样不变。于是 (40.7) 给与原欧氏域相同的平均穿越时间。另外严格凸有界域使从内部穿过的直线有限横截进入、离开，适用 Santaló 假设。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 流盒只覆盖所有可从严格入口在首次出口之前到达的内点状态集合 $U\subset S^*M$，所以左端应为 $\int_U g\,d\lambda$。若其补集具有正测度 $a=\lambda(S^*M\setminus U)>0$，取 $g=1$ 得 $\int_{\Gamma_-}\tau\,d\eta=n!\omega_n\operatorname{Vol}_{HT}(M)-a$，不能再用整体体积直接替代。若另有论证证明 $a=0$，原等式才可恢复。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** 外微分为 $-\sum_{i,j}D_{x^ix^j}dx^j\wedge dx^i-\sum_{i,j}D_{x^iy^j}dy^j\wedge dx^i$，第一项的对称系数配反对称楔积，成对相消。若 $x=x(u),y=y(v)$，混合矩阵变为 $(D_ux)^{\mathsf T}D_{xy}(D_vy)$，因为两坐标变换分别只依赖自己的变量。其行列式绝对值乘 $|\det D_ux\det D_vy|$，恰与积分密度的换元一致，故 (41.3) 不依赖坐标。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** 在 $\delta\in(0,2\pi)$ 上，先求 $\partial_\varphi D=R\cos(\delta/2)$，再求 $\partial_\theta\partial_\varphi D=R\sin(\delta/2)/2$。乘原距离得 $R^2\sin^2(\delta/2)$。其关于 $\delta$ 在 $0$ 到 $2\pi$ 的积分为 $\pi R^2$，关于 $\theta$ 再乘 $2\pi$，最终除以 $2\pi$ 得面积 $\pi R^2$。无向弦只计一次且原积分对称，就会少掉一半，得到 $\pi R^2/2$。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** 任意 $x,y$ 之间的曲线 $F'$ 长度等于原长度加 $f(y)-f(x)$，对所有曲线取最小，边界距离同样加这一势差。边界 $f$ 常值时势差为零。故 (41.4) 给相同 HT 体积，也可由余切球按 $df$ 平移独立得出。比如欧氏半径 $R$ 圆盘取 $f(x)=\epsilon(R^2-|x|^2)$，其中 $0<2|\epsilon|R<1$，则 $F'(v)=|v|+df_x(v)$ 为光滑强凸 Randers 度量，边界 $f=0$，最短的无参数轨迹仍为直线，穿越端点参数依然光滑且唯一（切向入口协向量只平移 $df|_{T\partial M}$，此处为零）；故满足简单性条件。但是内部 $df=-2\epsilon x\cdot dx$ 在非中心处不为零，度量并不逐点相同。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 常数放缩下每条曲线长度乘 $c$，所以 $D'=cD$、$D'_{xy}=cD_{xy}$。在 (41.4) 中距离因子乘 $c$，混合行列式乘 $c^{n-1}$，故体积总倍率 $c^n$。另一方面 $F'^*=F^*/c$，单位余切球为原球经协向量乘 $c$，每个 $n$ 维纤维体积乘 $c^n$，和上述结果完全一致。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** 对入口切向变化 $w$，有 $D\mathcal S(w)=D\phi_\tau(w)+R(\mathcal S(\zeta))\,d\tau(w)$。应用 $\phi_\tau^*\alpha=\alpha$、$\alpha(R)=1$，给 $\mathcal S^*\alpha_+(w)=\alpha_-(w)+d\tau(w)$，取外微分即保 $d\alpha$ 与其 $(n-1)$ 次楔积的正密度。入、出射通量推到底点的密度相同（各自都来自相同的边界对偶球），于是 $\int[f(y)-f(x)]d\eta=0$。势差的混合 Hessian 为零，所以新距离在 (41.4) 中通量密度与旧距离相同；其距离项之差积分为零，所得整体体积不变。这一证明只用有向流的通量不变性，没有用反向弦的距离相等。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** 中心 $s=(5-1)/2=2$，平移后余切区间 $[-3,3]$，极区间 $[-1/3,1/3]$ 长 $2/3$。单位一维球体积二，所以最优 BH 密度 $2/(2/3)=3$，HT 密度 $6/2=3$。原点不移动时极区间为 $[-1,1/5]$，长 $6/5$，BH 密度 $2/(6/5)=5/3$，HT 仍为三。最优平移只改变切球体积读数。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** $H_0(u)=1$，球面上 $\int u\,dS=0$ 由反向对称性得零梯度。矩阵 $\int uu^T dS$ 由旋转对称等于单位矩阵的标量倍；其迹是 $\operatorname{Area}S^{d-1}=d\kappa_d$，故矩阵等于 $\kappa_d I$。式 (42.2) 给 $D^2\Phi(0)=(d+1)\kappa_d I$，严格正定。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** 以 $c$ 为中心的反射保持椭球，依 (42.4) 唯一极小点必须在反射下固定，故是 $c$。平移后的 $P-c$ 为中心在零的椭球，可以写为某个可逆线性映射 $A$ 的 Euclidean 单位球像。其极体为 $A^{-T}$ 的单位球像；两体积分别是 $\kappa_d|\det A|$、$\kappa_d/|\det A|$，故 BH 与 HT 密度均为 $|\det A|$。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** 令指定边的外单位法向为 $u_0$，则 $\eta_j=h_P(u_0)-s_j\cdot u_0$ 为点到支撑直线的正距离，趋向零。若 $P$ 在半径 $R$ 的球中，则在 $|u-u_0|\le\eta_j/(2R)$ 的短圆弧上，$H_{s_j}(u)\le2\eta_j$。圆弧长至少 $c\eta_j$，由 (42.1) 的 $d=2$ 版本给 $\Phi(s_j)\ge c'\eta_j^{-1}\to\infty$。这一论证不需识别哪条极边增长，而直接控制体积积分。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** $\mu_{\rm BH}=\kappa_d/\Phi(s)$，内部临界点满足 $\nabla\Phi=0$，由 (42.3) 知极切球重心零。$\Phi$ 严格凸且存在唯一极小，故该点是唯一全局 BH 最大值。对偶球与极球在共同线性变换时体积分别乘 $|\det A|$、$|\det A|^{-1}$，体积积不变，所以 (42.6) 的比值不变。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**解 43.1。** 写 $(1/2,1/2)=\lambda_1(2,0)+\lambda_2(0,1)$，得 $\lambda_1=1/4,\lambda_2=1/2,\lambda_0=1/4$，积 $1/32$。$|\det B|=2$，原面积一，极体面积 $1/(2\cdot2/32)=8$，面积积也是八。由于三系数并非均为 $1/3$，不是最优平移；最优积为 $27/4=6.75$。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**解 43.2。** 乘积 $1/36$，体积积 $36/(2!)^2=9$，BH/HT 比为 $\pi^2/9$。换成等重心坐标后积 $1/27$，体积积 $27/4<9$，密度比变成 $4\pi^2/27>\pi^2/9$。HT 值在平移前后相同，所以比值增大完全来自 BH 密度提高。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**解 43.3。** 可逆线性映射 $A$ 使原体积乘 $|\det A|=c$，且由 Santaló 点的仿射等变性，新最优中心为 $As(P)$。因此新极体为 $A^{-T}(P-s(P))^\circ$，其体积乘 $|\det A^{-T}|=1/c$。这不要求 $A$ 等比例，因为体积只看行列式而非各奇异值分别的大小。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**解 43.4。** $d=4$ 时最小积 $5^5/(4!)^2=3125/576$，$\kappa_4=\pi^2/2$，所以最优比值 $(\pi^4/4)\cdot576/3125=144\pi^4/3125>1$（例如 $\pi>3$ 已给 $144\cdot81/3125>1$）。由于单纯形不是椭球，这里为严格不等号，符合中心化后的上界。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**解 43.5。** 单位圆盘平移仍保持面积 $\pi$，所以 HT 密度始终一。原中心处极体还是单位圆盘，BH 密度一，比值一。当内部平移趋向边界，由上一章极体面积发散，BH 密度 $\pi/\Phi(s)$ 趋零，故比值趋零而不是至少一。因此 (43.7) 只保证在 Santaló 中心处的比较，不能推广到任意平移位置。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1 解。** 立方体含单位球，$h_K(e_i)=1$，所以 $e_i$ 为接触方向。$\sum_{i=1}^d e_ie_i^T=I_d$ 且 $\sum c_i=d$，定理 44.3 给 $J(K)=B$。立方体的每个顶点 $\varepsilon\in\{-1,1\}^d$ 的长度为 $\sqrt d$，故外包含界在这些顶点达到等号；内接球在每个 $\pm e_i$ 与立方体相切。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2 解。** $K$ 本身就是内接椭球，任何其他内接椭球都因体积单调性不超过 $|K|$，故最大椭球是 $K$（唯一性也可直接用命题 44.1 和定理 44.3）。线性变换 $T^{-1}$ 将它化为 $B$，每个单位向量均是接触方向；例如可用坐标单位向量的分解。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3 解。** 三个方向分别是 $(1,0),(-1/2,\sqrt3/2),(-1/2,-\sqrt3/2)$。交叉项相消，而对角和分别为 $1+1/4+1/4=3/2$、$0+3/4+3/4=3/2$。即 $\sum_j u_ju_j^T=(3/2)I_2$，因此取同权 $c_j=2/3$ 得 $\sum c_ju_ju_j^T=I_2,\ \sum c_j=2$。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4 解。** 接触支持条件给 $|u_i\cdot z|+|T^Tu_i|\le1$；结合接触分解，$\operatorname{tr}(TT^T)=\sum_i c_i|T^Tu_i|^2\le d$。又同样体积意味着 $(\det T)^2=1$，AM–GM 给 $\operatorname{tr}(TT^T)\ge d$，等号强制所有特征值为一，故 $TT^T=I$。于是 $|T^Tu_i|=1$，从支持条件得到每个 $u_i\cdot z=0$。由 $|z|^2=\sum_i c_i(u_i\cdot z)^2$，必有 $z=0$。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5 解。** 若 $E\subset LK$ 是任意椭球，则 $L^{-1}E\subset K$ 是椭球，从最大性 $|L^{-1}E|\le |J(K)|$ 得 $|E|\le|\det L|\,|J(K)|=|LJ(K)|$。而 $LJ(K)\subset LK$，故最大性与唯一性给 $J(LK)=LJ(K)$。若群元素 $L$ 满足 $LK=K$，则 $LJ(K)=J(K)$；以 John 椭球为单位球的内积范数也被此群保存。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1 解。** $Q_d^\circ=\{\xi:\sum_i|\xi_i|\le1\}$，由 $\sum_i|\xi_i|\le\sqrt d|\xi|_2$，它含 $d^{-1/2}B$。将其放大 $\sqrt d$ 后，任取符号向量方向 $u_\varepsilon=\varepsilon/\sqrt d$，其支撑函数值为 $\sqrt d\|u_\varepsilon\|_\infty=1$，故均是接触方向。取每权 $d/2^d$，得 $\sum_\varepsilon(d/2^d)u_\varepsilon u_\varepsilon^T=I_d$，由充分性知放大后的 John 球为 $B$。所以 $J(Q_d^\circ)=d^{-1/2}B$；取极得 $L(Q_d)=\sqrt d B$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2 解。** 设中心椭球 $E=TB$，则 $E^\circ=T^{-T}B$，体积分别为 $|\det T|\kappa_d$ 与 $|\det T|^{-1}\kappa_d$，乘积 $\kappa_d^2$。这里的椭球按本章定义以零为中心。若 $K=E$，则自身是内接体积最大、外接体积最小者，故 $J(K)=L(K)=K$。在 (45.4) 中直接用 $T$ 可以令 $a=1$，而定义要求 $a\ge1$，所以距离为一。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3 解。** 切球为平面正方形，$J(K)$ 是欧氏单位圆，$|x|_J=\sqrt{x_1^2+x_2^2}$。下界的等号 $F(x)=|x|_J$ 恰在某坐标为零时成立；上界等号 $|x|_J=\sqrt2F(x)$ 恰在 $|x_1|=|x_2|$ 时成立。极体是面积为 $2$ 的菱形，$\kappa_2=\pi$，故 $\rho_{\rm BH}=\pi/4$、$\rho_{\rm HT}=2/\pi$、$\rho_J=1$。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4 解。** $d_F\le d_J\le\sqrt d\,d_F$ 使任一距离中到某点趋零等价于另一距离中趋零。因此拓扑相同；同样将两侧比较用于任意两项，Cauchy 性相互等价，且极限在两距离中一致，故完备性等价。最短曲线不由双 Lipschitz 比较决定：例如平面 $F=\max(|x_1|,|x_2|)$ 从 $(0,0)$ 到 $(1,0)$ 的路径 $t\mapsto(t,\min(t,1-t))$ 具有 $F$ 长度一（两段斜率为 $\pm1$），而 John 欧氏长度为 $\sqrt2$，大于直线欧氏距离一。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5 解。** 设坐标变换导数为 $T$，则新坐标中切球为 $TK_x$，John 椭球为 $TJ_x$，因为唯一最大性在线性变换下等变。新坐标的切体体积乘 $|\det T|$，极体按 $T^{-T}$ 变换，体积乘 $|\det T|^{-1}$。因此三个密度系数 $\kappa_d/|K_x|,\ |K_x^\circ|/\kappa_d,\ \kappa_d/|J_x|$ 均乘 $|\det T|^{-1}$；新坐标的基准体积元乘 $|\det T|$，所以密度本身良定义而且逐点比较与坐标无关。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1 解。** 一维椭球正是非退化闭区间，最大长度的内接区间只能为 $K$ 本身，中心 $(a+b)/2$，半径 $(b-a)/2$。归一化为 $[-1,1]$ 后，接触向量 $u_1=1,u_2=-1$，取权 $c_1=c_2=1/2$。则 $c_1u_1^2+c_2u_2^2=1$、$c_1u_1+c_2u_2=0$，恰给两条分解。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2 解。** 矩阵分解 $\sum c_i u_iu_i^{\mathsf T}=I_d$ 迫使 $u_i$ 张成 $\mathbb R^d$，所以至少 $d$ 个不同向量。若恰有 $d$ 个，它们必线性独立；但第二条分解以全为正且非零的系数给出线性依赖，矛盾。因此至少 $d+1$ 个。正单纯形恰有 $d+1$ 个给定接触方向，权重均为 $d/(d+1)$，满足两条分解，所以达到最少数。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3 解。** 若 $R=|x|=d$，外包含证明中的非负项和为

$$
\sum_i c_i(1-s_i)(s_i+R)=dR-R^2=0,\qquad s_i=x\cdot u_i.
$$

每个因子非负且 $c_i>0$，所以每项为零，迫使 $s_i=1$ 或 $s_i=-R=-d$。这只是对给定极点和选定接触分解所需的条件，本题不由此直接推出凸体必须是单纯形。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4 解。** 三向量之和为零，外积矩阵之和为 $\frac32 I_2$，取每个权 $2/3$ 即满足分解。三顶点是 $-2u_i$，即 $(-2,0),(1,-\sqrt3),(1,\sqrt3)$，它们各在两个其他接触支撑直线上且自己的内积为负二，故是对应三个交点。所有顶点到原点距离二，因此 $B\subset K\subset2B$，外界在顶点取等。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5 解。** 由接触支撑不等式与向量平衡，$\operatorname{tr}T\le d$。同体积给 $\det T=1$，AM–GM 又给 $\operatorname{tr}T/d\ge(\det T)^{1/d}=1$，故等号成立，所有特征值为一，因此 $T=I_d$。于是各接触条件成为 $c\cdot u_i\le0$，正权加权和为零强制每项零；接触向量张成全空间，因此 $c=0$。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1 解。** 中心零时，两侧长度分别一与三，最大反向比为三，故 $s(K,0)=3$。中心一时平移区间为 $[-2,2]$，完全对称，所以 $s(K,1)=1$。当 $c\downarrow-1$，两侧长度为 $c+1$ 与 $3-c$，后者趋四而前者趋零，故其比值及不对称度趋于无穷。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2 解。** 最小重心坐标 $1/6$，由 (47.4) 得 $s(K,c)=6-1=5$。三角形的最小不对称度为二，在三个重心坐标全为 $1/3$ 的重心处唯一取得。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3 解。** 支撑函数为 $F(v)=|v|+c\cdot v$，而 John 中心正是 $c$，故 $\widetilde F(v)=|v|$，最大反向比为一。若令 $v$ 为单位向量，原比值为 $(1-c\cdot v)/(1+c\cdot v)$，随 $c\cdot v$ 严格递减，最大值在 $c\cdot v=-|c|$ 取得，等于 $(1+|c|)/(1-|c|)$（$c=0$ 时也给一）。当 $|c|$ 趋于一，该比值无界，因此原范数不自动受维数因子控制。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4 解。** 对有序端点由 (47.8) 得 $d_g(x,y)\le d_F(x,y)-\psi(y)+\psi(x)\le d\,d_g(x,y)$。交换 $x,y$ 后得到另一条同类不等式，两个势差恰抵消，且 Riemann 距离关于端点对称。相加便得 $2d_g(x,y)\le d_F(x,y)+d_F(y,x)\le2d\,d_g(x,y)$。这依赖中心形式正合；若其积分依路径类别变化，则这一端点相消证明不适用。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5 解。** John 余切椭球归一化为单位圆盘，则中心化余切球夹于半径一和二的圆盘之间，面积介于 $\pi$ 和 $4\pi$。其极体切球夹于半径 $1/2$ 和一的圆盘之间，面积介于 $\pi/4$ 和 $\pi$。HT 是余切面积除以 $\pi$，故在一至四之间且余切平移不改变它；调整后的 BH 为 $\pi$ 除以切球面积，也在一至四之间。但原余切球的中心未必为零，极体面积在平移时不保持，例如原点靠近单位余切球边界会使极体面积发散、原 BH 趋零，所以不能直接用此式控制原 BH。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1 解。** 记长度 $\ell=b-a$，则差体 $D=[-\ell,\ell]$，交叠长度 $g(x)=(\ell-|x|)_+$，差体积比 $2\ell/\ell=2$。定理下界 $2^1=2$、上界 $\binom21=2$，均恰取等；任一区间本身就是一维单纯形，也是关于其中点对称的凸体。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2 解。** 标准三角形面积 $1/2$，由上界单纯形等号其差体面积为 $\binom42/2=3$，差体除二面积按比例平方变成 $3/4$。故算术对称化后 HT 密度比为 $(3/4)/(1/2)=3/2$，正是 $R_2$。整体平移余切三角形不改变其体积或差体，因此选重心为零并不影响比值。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3 解。** $P=1/4+1/8=3/8$，$N=1/2$，故 $\rho_D(x)=\max(P,N)=1/2$。由标准单纯形交叠公式，交叠体积比为 $(1-\rho_D(x))^3=(1/2)^3=1/8$。原三维单纯形体积为 $1/6$，交叠体积为 $1/48$。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4 解。** 切球 $B=[-1/b,1/a]$，余切球 $K=[-b,a]$。算术对称范数为 $(a+b)|v|/2$，其余切球长仍是 $a+b$，切球变为 $[-2/(a+b),2/(a+b)]$，长为 $4/(a+b)$。取 $\kappa_1=2$，HT 原密度与新密度均为 $(a+b)/2$，比值一；BH 原密度为 $2ab/(a+b)$，新密度 $(a+b)/2$，故比值 $(a+b)^2/(4ab)\ge1$，恰在 $a=b$ 取等。任一余切区间关于某点对称但它未必关于零点对称，所以前者总取等而后者只在原范数可逆时取等。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5 解。** 两个点相隔半圈的坐标弧长为一。原有序距离可各自沿便宜方向走，均为一，故平均一。算术对称的长度代价为 $(1+3)/2=2$，其最短路径弧长一，距离二。因此 (48.9) 严格。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1 解。** 差体除二为 $[-(1/a+1/b)/2,(1/a+1/b)/2]$，故 $F_{\rm m}(v)=2ab|v|/(a+b)$，恰为方向正反代价的调和平均，(49.2) 第一式取等。切球长度不变，所以 BH 密度比为一；新余切球长度 $4ab/(a+b)$，原长 $a+b$，故 HT 密度比为 $4ab/(a+b)^2\le1$，仅 $a=b$ 时取等。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2 解。** $A_2(3)=4^2(1+1/9)/2^3=20/9$，$R_2=\binom42/4=3/2$。于是 BH 算术比值在 $[1,20/9]$，HT 算术比值在 $[1,3/2]$；BH 切球比值在 $[2/3,1]$、HT 切球比值在 $[9/20,1]$。各比值均以原范数的对应密度作为分母。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3 解。** $\tau=3/5$、$1-\tau^2=16/25$。算术对称是 $F_{\rm a}(v)=\sqrt{v_1^2+v_2^2}$。切球对称为
$F_{\rm m}(v)=\sqrt{(16/25)^2v_1^2+(16/25)v_2^2}$。
由 (49.9)，$(1-\tau^2)^{3/2}=(4/5)^3=64/125$。原 $(\sigma_{\rm BH},\sigma_{\rm HT})=(64/125,1)$，切球对称为 $(64/125,64/125)$，算术对称为 $(1,1)$。两种范数及两种密度没有被简单互换。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4 解。** 三者 BH 密度相同，特别 $\sigma_{\rm BH}(F_{\rm a})=\sigma_{\rm BH}(F)$，上一章的严格凸性等号判据已迫使原范数可逆。若仅切球对称化保持 BH，则由定理 49.2 只知原切球关于某点中央对称，中心不必在零点。例如 $\beta\ne0$ 的 Randers 切球是偏移椭球，BH 保持但范数不对称；所以只有切球一侧的等号不足以推出可逆性。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5 解。** 将 $\Lambda=2$ 代入 (49.10)，得
$(2/3)F\le F_{\rm m}\le(4/3)F$，
$(3/4)F\le F_{\rm a}\le(3/2)F$。对所有连接 $x$ 至 $y$ 的路径积分后取下确界，得
$(2/3)d_F(x,y)\le d_{F_{\rm m}}(x,y)\le(4/3)d_F(x,y)$，以及
$(3/4)d_F(x,y)\le d_{F_{\rm a}}(x,y)\le(3/2)d_F(x,y)$。此外两可逆距离满足 $d_{F_{\rm m}}\le d_{F_{\rm a}}$。这些比较对任意有序端点均成立，尽管原 $d_F$ 一般不对称。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1 解。** $1-e^{-R}=1/2$，所以由 (50.3) 欧氏面积缩小为原来的 $1/4$，即 $10/4=5/2$。BH 密度为 $\pi/10$，乘以上述面积得 $\pi/4$，正与 (50.4) 相符，且均与内点选择无关。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2 解。** $r^2=1/4$，中心 $x/(1-r^2)=(2/3,0)$，平行 $x$ 半轴为 $4/3$，垂直半轴为 $2/\sqrt3$。极体面积为 $\pi(4/3)(2/\sqrt3)=8\pi/(3\sqrt3)$，HT 密度为 $8/(3\sqrt3)$。也可核对 (50.7) 为 $(3/4)^{-3/2}$。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3 解。** 二维积分为 $2\pi\int_0^{1-e^{-R}}t(1-t^2)^{-3/2}dt=2\pi((2e^{-R}-e^{-2R})^{-1/2}-1)$。故当 $R\to\infty$，首项 $\sqrt2\pi e^{R/2}$，指数 $1/2$，与一般式 (50.8) 的 $d=2$ 一致。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4 解。** 切球 $(-x,1-x)$ 的极区间为 $[-1/x,1/(1-x)]$，长度 $1/(x(1-x))$，除以 $\kappa_1=2$ 得密度 $1/(2x(1-x))$。令 $\varepsilon=e^{-R}$，正向球为 $(\varepsilon/2,1-\varepsilon/2)$。用原函数 $\tfrac12\log(x/(1-x))$，两端相减得 $\log((2-\varepsilon)/\varepsilon)=R+\log(2-e^{-R})$，核对 (50.9)。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5 解。** 若 $d_F(0,z)<R-d_F(o,0)$，由 $d_F(o,z)\le d_F(o,0)+d_F(0,z)$ 得第一包含。若 $d_F(o,z)<R$，由 $d_F(0,z)\le d_F(0,o)+d_F(o,z)$ 得第二包含。对体积取对数再除以 $R$，半径偏移是常数，与 $R$ 的比值趋零，因此已知中心指数极限时两侧均趋同一指数。若原体积含首项 $Ce^{aR}$，常数半径偏移可能将 $C$ 乘以固定因子 $e^{a\,\text{偏移}}$，所以该夹逼不一定确定新系数。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1 解。** $d=1$，$\kappa_1=2$，领先系数 $(d+1)/(d!\kappa_d)=2/2=1$，故 $V_{\rm HT,F}(R)=R+O(1)$。上一章在中心处算得 $R+\log(2-e^{-R})$，恰为 $R+\log2+o(1)$。二者线性首项一致。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2 解。** $\alpha_j=1/3$，在最大坐标区域 $\lambda_i\ge1/3$，当 $R>0$ 时其自身下界 $e^{-R}/3$ 自动满足。其它两个 $t_j$ 上限为 $R+\log3+\log\lambda_i$，在 $R$ 与 $R+\log3$ 之间。因此区域包含 $[0,R)^2$，包含于 $[0,R+\log3]^2$；各区域的领先体积为 $R^2/(2\pi)$，共三个，故领先系数 $3/(2\pi)$。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3 解。** 按边界次序，$K^\circ$ 的六顶点可取 $(1/2,0),(0,1/2),(-1/2,1/2),(-1/2,0),(0,-1/2),(1/2,-1/2)$。相邻顶点的二维行列式皆为 $1/4$，面积为 $\tfrac12(6/4)=3/4$。式 (51.10) 给 $\binom42/(2^2\cdot2!)=6/8=3/4$，吻合。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4 解。** $|K|=4\cdot8=32$，$|K^\circ|=\binom63/(8\cdot6)=5/12$。$\kappa_3=4\pi/3$，故两球体积之比 BH/HT 为 $\kappa_3^2/(|K||K^\circ|)=(16\pi^2/9)/(40/3)=2\pi^2/15$。Hilbert HT 体积领先系数与 Funk HT 正向球之比为 $\binom63=20$，来自 (51.11) 与 (51.5)。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5 解。** 当 $i=0$，$t_j=-u_j$；当 $i>0$，$t_0=u_i,t_j=u_i-u_j$（$j\ne0,i$），逆变换为 $u_i=t_0,u_j=t_0-t_j$。矩阵与其逆均有整数条目，所以行列式是可逆整数单位，即 $\pm1$。因此 $u$ 中 Funk HT 密度为 $1/(2\pi)$，Hilbert HT 密度为 $(3/4)/\pi=3/(4\pi)$，比值 $3/2=\binom42/2^2$。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1 解。** $G^{-1}=\operatorname{diag}(1/4,1)$，所以 $H(\xi)=\sqrt{\xi_1^2/4+\xi_2^2}$，$A_2(\xi)=(\xi_1/4,\xi_2)$。因此 $\Delta_{F,2}u=u_{x_1x_1}/4+u_{x_2x_2}$。给定二次函数的二阶偏导为 $2,6$，算子值为 $1/2+6=13/2$。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2 解。** 欧氏 $H(\xi)=|\xi|=\sqrt5$，$A_4(\xi)=|\xi|^2\xi=5(1,2)=(5,10)$。配对 $\xi(A_4(\xi))=5+20=25=H(\xi)^4$，切向范数 $F(A_4(\xi))=\sqrt{25+100}=5\sqrt5=H(\xi)^3$，两个公式均成立。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3 解。** 若 $u,v$ 同为极小点且同迹，$(u+v)/2$ 亦同迹。严格凸性给 $\Phi_p((du+dv)/2)\le(\Phi_p(du)+\Phi_p(dv))/2$，且在 $du\ne dv$ 处严格。如果该集合正测度，积分严格降低，矛盾。故 $d(u-v)=0$ 几乎处处，且 $u-v\in W_0^{1,p}$，由 Poincaré 得 $u=v$。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4 解。** 此处 $A_4(du)=|du|^2du$。由于 $du=(x_1,0)$，$\Delta_{F,4}u=\partial_{x_1}(x_1^3)=3x_1^2$；$v$ 的微分为常量，算子值零。然而 $d(u+v)=(x_1+1,0)$，所以 $\Delta_{F,4}(u+v)=3(x_1+1)^2$，通常与 $3x_1^2$ 不同，如原点处分别为三和零。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5 解。** 仿射函数的微分恒为 $\xi$，故通量 $A_p(\xi)$ 为固定向量。对光滑紧支撑测试 $\eta$，$\int d\eta(A_p(\xi))dx=0$（每个偏导的积分为零），由密度与 Hölder 可延伸至所有 $W_0^{1,p}$ 测试，所以仿射函数是给定迹的弱 $p$-调和函数；定理 52.1 的唯一性推出其是唯一延拓。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1 解。** 半径积分 $I(1,2)=\int_1^2r^{-2}dr=1/2$。故 $g_{1,2}(r)=2(1-1/r)$，$u(x)=2(1-F(x)^{-1})$，容量 $3\omega_F(1/2)^{-1}=6\omega_F$。边界半径一和二上的值分别为零和一。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2 解。** 临界指数 $p=n=2$ 时 $I(1,e^2)=\log(e^2)=2$，所以 Lebesgue 容量为 $2\omega_F/2=\omega_F$。BH 测度乘 $\pi/\omega_F$，BH 容量恰为 $\pi$，不依赖椭球的轴长比，事实上对所有满足假设的范数球形状均成立。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3 解。** 指数 $(n-1)/(p-1)=3/2$，故 $I(1,4)=2(1-1/2)=1$，容量为 $4\omega_F I^{-2}=4\omega_F$。新积分 $I(3,12)=2(1/\sqrt3-1/\sqrt{12})=1/\sqrt3$，新容量 $4\omega_F(\sqrt3)^2=12\omega_F$，正好是原来的 $3^{4-3}=3$ 倍。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4 解。** $g'(r)=1/r^2>0$，当 $p=2$ 时 $b(r)=g'(r)$，故 $c=r^{n-1}b(r)=1$。通量向量为 $X=x/F(x)^3$，由 (53.15) 得 $\operatorname{div}X=3\omega_F\delta_0$，是正号；$g(r)$ 本身为负不表示其径向导数为负。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5 解。** $\alpha<0$，故 $b^\alpha\to0$，(53.7) 给 $\lim g_{a,b}(r)=(r^\alpha-a^\alpha)/(-a^\alpha)=1-(r/a)^\alpha$。极限导数 $-\alpha a^{-\alpha}r^{\alpha-1}$，其中 $\alpha-1=-(n-1)/(p-1)$，于是常通量 $c=(-\alpha)^{p-1}a^{-\alpha(p-1)}=(-\alpha)^{p-1}a^{n-p}$。乘 $n\omega_F$ 正是 (53.13) 的容量极限。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**54.1 解。** 凸球满足 $2W+tW=(2+t)W$，所以体积为 $\omega_F(2+t)^3=\omega_F(8+12t+6t^2+t^3)$。取右导数得 $P_H(E)=12\omega_F$。而 $3\omega_F^{1/3}|2W|^{2/3}=3\omega_F^{1/3}(8\omega_F)^{2/3}=12\omega_F$，恰好取等。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**54.2 解。** 变换 $C=\operatorname{diag}(2,3)$ 将椭圆单位球送到 Euclidean 单位圆，面积变换因子为 $6$。故 $\omega_F=\pi/6$，尖锐常数为 $2\sqrt{\pi/6}$。由椭圆球本身取等可知不能再提高此常数。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**54.3 解。** 映射 $x\mapsto ax$ 的切向面积变换为 $a^{n-1}$，且外单位法向不变，因此 $P_H(aE)=a^{n-1}P_H(E)$。另一方面 $|aE|=a^n|E|$，故右侧体积的 $(n-1)/n$ 次幂也乘 $a^{n-1}$，说明该不等式在尺度变换下保持不变。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**54.4 解。** 沿外单位法向离边界距离 $s$ 的点 $x=y+s\nu_E(y)$，属于加厚域意味着可取 $w\in W$ 使 $\delta(x-tw)\le0$。在 $s=O(t)$ 的管状邻域内 Taylor 展开得 $\delta(x-tw)=s-t\nu_E(y)\cdot w+O(t^2)$，一致余项来自距离函数的有界二阶导数与球的有界性。寻找最远可达 $s$ 就要最大化内积 $\nu_E(y)\cdot w$，其最大值是支撑函数 $H(\nu_E(y))$。第一阶外加厚高度由对偶范数决定，而不是对法向向量直接取原范数。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**54.5 解。** 凹性给 $g(t)\le g(0)+g'(0+)t$。题设等号结合体积导数给 $g'(0+)=\omega_F^{1/n}$，而 Brunn–Minkowski 给相反方向的 $g(t)\ge g(0)+\omega_F^{1/n}t$。二者相同，故 $g(t)$ 必为仿射函数。任取正 $t$，凸体 $E,tW$ 在 Brunn–Minkowski 中取等；因两者都有正体积，其等号条件给出同位似形状，即 $E$ 为 $W$ 经正比例缩放与平移所得。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**55.1 解。** 写 $\mu_t=dS/|\nabla u|$，则 $\mu_t(\{u=t\})=-m'(t)>0$。Hölder 给 $\int H(du)d\mu_t\le(\int H(du)^pd\mu_t)^{1/p}(-m')^{1-1/p}$。左侧即 $P_H(E_t)$，取 $p$ 次幂后移项，得到 $\int H(du)^pd\mu_t\ge P_H(E_t)^p/(-m')^{p-1}$；再用 Wulff 等周下界即可。分母来自对常数函数一取共轭指数范数的因子。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**55.2 解。** $p=1$ 时 $q=3/2$，一次不等式常数为 $1/(3\cdot2^{1/3})$。$p=2$ 时 $p^*=6$，普通三维单位球体积为 $4\pi/3$，所以相对于 Euclidean 最佳常数的乘数是 $(\omega_3/\omega_F)^{1/3}=(2\pi/3)^{1/3}$。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**55.3 解。** 径向剖面在宽度为 $\epsilon$ 的外壳中的导数为 $-1/\epsilon$，可逆范数的径向微分恒等式给梯度对偶范数恰为 $1/\epsilon$。故总能量为 $\omega_F((1+\epsilon)^n-1)/\epsilon\to n\omega_F$。函数几乎处处趋于 $1_W$，且一致有界、支撑统一有界，因而 $L^{n/(n-1)}$ 范数趋于 $\omega_F^{(n-1)/n}$。二者之比趋向 $1/(n\omega_F^{1/n})$，与上界相同。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**55.4 解。** $p'=2$，由 Gamma 函数半整数值，$B(3/2,3/2)=\pi/8$、$B(5/2,1/2)=3\pi/8$。代入得 $U=3\pi\omega_F/16$，$V=9\pi\omega_F/16=3U$。故尖锐常数 $U^{1/6}/V^{1/2}=U^{-1/3}/\sqrt{3}=(3\pi\omega_F/16)^{-1/3}/\sqrt{3}$。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**55.5 解。** 定义 $u(x)=v(G^{1/2}x)$，置 $z=G^{1/2}x$，则 $dx=(\det G)^{-1/2}dz$ 与 $du=G^{1/2}dv$，因此 $H(du)=|\nabla v|$。两范数分别为 $(\det G)^{-1/(2p^*)}\|v\|_{p^*}$、$(\det G)^{-1/(2p)}\|\nabla v\|_p$。取比得到因子 $(\det G)^{(1/p-1/p^*)/2}=(\det G)^{1/(2n)}=(\omega_n/\omega_F)^{1/n}$。变换可逆，最佳常数也精确按该比例变换。

</div>
