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
