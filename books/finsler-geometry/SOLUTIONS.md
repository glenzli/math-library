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
