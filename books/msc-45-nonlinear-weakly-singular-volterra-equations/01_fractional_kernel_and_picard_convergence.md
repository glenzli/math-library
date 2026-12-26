# 第一章　弱奇异核怎样累积 Picard 迭代

假设一项读数取决于过去的输入，而且离当前时刻越近，权重越大。若权重是 $(t-s)^{\alpha-1}$，其中 $0<\alpha<1$，它在 $s=t$ 的位置发散，但短区间上的总权重仍然有限。把同一种反馈再作用一次，两个奇异因子会在一个有序三角形中相乘。将中间时刻积掉之后，新核的阶数恰好相加。这样，即使一步代入的范数很大，多步以后仍能得到收敛的误差级数。

## 1.1 一次积分的弱奇异与两次积分的合并

固定 $T>0$，对 $\beta>0$、$g\in C([0,T];\mathbb R)$ 定义

$$
(I^\beta g)(t)=\frac1{\Gamma(\beta)}\int_0^t(t-s)^{\beta-1}g(s)\,ds ,
\qquad \Gamma(\beta)=\int_0^\infty x^{\beta-1}e^{-x}\,dx.
$$

在 $t=0$ 取积分为零。令 $s=tr$ 后，这个积分等于 $t^\beta/\Gamma(\beta)$ 乘 $\int_0^1(1-r)^{\beta-1}g(tr)\,dr$。$g$ 有界且一致连续，所以该表达式随 $t$ 连续。核非负，故 $I^\beta$ 保序，而且

$$
(I^\beta 1)(t)=\frac{t^\beta}{\Gamma(\beta+1)},\qquad
\|I^\beta\|_{C\to C}=\frac{T^\beta}{\Gamma(\beta+1)}.
$$

范数上界由 $|g|\le\|g\|_\infty$ 得到，常函数 $1$ 在 $t=T$ 取到上界。这里 $\Gamma(\beta+1)=\beta\Gamma(\beta)$ 来自分部积分。写 $I^0$ 为恒等算子。

**命题 1.1（阶数相加）。** 对 $\beta,\gamma>0$，有 $I^\beta I^\gamma=I^{\beta+\gamma}$。此外对 $b\ge0$，

$$
I^\beta(t^b)=\frac{\Gamma(b+1)}{\Gamma(b+\beta+1)}\,t^{b+\beta}.
$$

**证明。** 在 $I^\beta I^\gamma g$ 的二重积分中，令 $r$ 为最早的积分变量。固定 $0\le r<t$ 时，对中间变量作 $s=r+(t-r)y$，有

$$
\int_r^t(t-s)^{\beta-1}(s-r)^{\gamma-1}\,ds
=(t-r)^{\beta+\gamma-1}\mathrm B(\gamma,\beta).
$$

外部输入为 Euler Beta 积分 $\mathrm B(\gamma,\beta)=\Gamma(\gamma)\Gamma(\beta)/\Gamma(\gamma+\beta)$。使用该公式及 $|g|\le\|g\|_\infty$，在 $r$ 上再积分可知二重积分绝对可积。因此 Fubini 换序合法。将所得内积分带回，Gamma 因子消去后正是 $I^{\beta+\gamma}g$。对幂函数直接令 $s=ty$，得到 $\Gamma(\beta)^{-1}t^{b+\beta}\mathrm B(b+1,\beta)$，这就是第二式。$\square$

## 1.2 一步可以很大，多步仍形成可求和的界

令 $0<\alpha<1$。给定 $L\ge0$，记

$$
a_n(T)=\frac{L^n T^{n\alpha}}{\Gamma(n\alpha+1)}\quad(n\ge1),\qquad a_0(T)=1,\qquad
A(T)=\sum_{n=0}^\infty a_n(T).
$$

这里没有对 $T$ 加小尺度条件。为证明级数有限，取整数 $m$ 使 $m\alpha\ge1$。由命题 1.1，$(L I^\alpha)^m=L^m I^{m\alpha}$。此算子的核在 $0\le s<t\le T$ 上有统一上界

$$
M=\frac{L^m T^{m\alpha-1}}{\Gamma(m\alpha)}.
$$

反复积分 $k$ 次，以 $\|g\|_\infty$ 为首项上界逐步积分 $t^j/j!$，得到 $\|(L^m I^{m\alpha})^k\|_{C\to C}\le(MT)^k/k!$。把 $n$ 写成 $mk+r$，$0\le r<m$，并将剩下的 $r$ 次因子保留，得到

$$
a_{mk+r}(T)=\|(L I^\alpha)^{mk+r}\|_{C\to C}
\le a_r(T)\frac{(MT)^k}{k!}.
$$

对这个不等式求和可知 $A(T)\le e^{MT}\sum_{r=0}^{m-1}a_r(T)<\infty$，且尾和可直接控制。特别地，$a_n(T)\to0$。

## 1.3 非线性代入与扰动估计

设 $f\in C([0,T];\mathbb R)$，$F:[0,T]\times\mathbb R\to\mathbb R$ 连续，且 $|F(t,x)-F(t,y)|\le L|x-y|$ 对所有 $t,x,y$ 成立。求

$$
u=f+I^\alpha(F(\cdot,u(\cdot))). \tag{1.1}
$$

**定理 1.2（有限时间上的 Picard 收敛）。** 在上述假设下，(1.1) 有唯一连续解。令 $u_0=f$、$u_{n+1}=f+I^\alpha F(\cdot,u_n)$，则

$$
\|u-u_N\|_\infty\le\|u_1-u_0\|_\infty\sum_{n=N}^{\infty}a_n(T)
\qquad(N\ge0).
$$

对同一个 $F$，若将右端改为 $\widetilde f$，解的距离至多为 $A(T)\|f-\widetilde f\|_\infty$。

**证明。** 连续性给出每步迭代，且由于核非负，

$$
|u_{n+2}-u_{n+1}|\le L I^\alpha |u_{n+1}-u_n|.
$$

从首项 $D=\|u_1-u_0\|_\infty$ 出发迭代此界，有 $|u_{n+1}-u_n|\le D (L I^\alpha)^n1$。因此迭代列在一致范数下为 Cauchy，后续差值求和给所述误差。由于代入映射关于一致范数 Lipschitz，其极限满足方程。若 $u,v$ 是两个解，则 $d=|u-v|$ 满足 $d\le L I^\alpha d$。重复 $n$ 次并取范数，得 $\|d\|_\infty\le a_n(T)\|d\|_\infty$，令 $n\to\infty$ 得 $d=0$。

对于不同的右端，$d=|u-\widetilde u|$ 满足 $d\le C+L I^\alpha d$，其中 $C=\|f-\widetilde f\|_\infty$ 是常数。迭代 $n$ 次给

$$
d\le C\sum_{j=0}^{n-1}(L I^\alpha)^j1+(L I^\alpha)^n d .
$$

取上确界并令 $n\to\infty$，后一项由 $a_n(T)\|d\|_\infty$ 控制而趋于零，便得到扰动估计。这个论证也适用于满足同一不等式的任意非负连续 $d$。$\square$

例如 $F(t,x)=x$、$f=1$、$\alpha=1/2$ 时，$u_N(t)=\sum_{j=0}^N t^{j/2}/\Gamma(1+j/2)$。当 $T$ 很大，一步积分可能使差值增大，但按照偶数和奇数指标分组，分母增长已足以保证一致收敛。

## 习题

<div data-mb-exercise="weakly-singular-01-01">

**1.1** 计算 $I^{1/2}1$ 及 $I^{1/2}I^{1/2}1$。用 Beta 积分直接代入一次，核对后一结果。

</div>

<div data-mb-exercise="weakly-singular-01-02">

**1.2** 对 $u=1+\lambda I^{1/2}u$（$\lambda\in\mathbb R$），从 $u_0=1$ 算到 $u_3$。再把精确解的剩余级数按奇偶分组，给出含普通指数函数的显式误差界。

</div>

<div data-mb-exercise="weakly-singular-01-03">

**1.3** 对 $u=f+I^\alpha(\sin u+h)$，其中 $f,h$ 连续，若把 $(f,h)$ 改为 $(\widetilde f,\widetilde h)$，给出两个解在 $[0,T]$ 上的距离估计。

</div>

<div data-mb-exercise="weakly-singular-01-04">

**1.4** 设 $F(t,x)$ 对 $x$ 非降，且对所有 $t\in[0,T]$ 有 $f(t)\ge0$、$F(t,0)\ge0$。在定理 1.2 的其余假设下，证明从 $u_0=f$ 开始的迭代逐点非降，且解为非负函数。

</div>

<div data-mb-exercise="weakly-singular-01-05">

**1.5** 给定连续候选 $v$，定义残差 $r=v-f-I^\alpha F(\cdot,v)$。证明 $\|u-v\|_\infty\le A(T)\|r\|_\infty$，并说明为什么界能用于尚未满足方程的候选。

</div>
