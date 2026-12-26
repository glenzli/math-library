# 习题解答

## 完备性

<div data-mb-solution="triangular-flow-horizontal-fixed-set-answer" data-mb-for="triangular-flow-horizontal-fixed-set">

**1.1** $w$ 不变，而 $\frac{d}{dt}(z+w)=w(z+w)$，故
$$
\Phi_t(z,w)=\big(e^{tw}(z+w)-w,\ w\big).
$$
公式在 $w=0$ 时原样成立，得到 $z$ 不变。若 $w\ne0$，$e^{tw}$ 并非恒定，故要让 $z$ 在所有时间不变，必须且只须 $z=-w$。全体固定点是两条复直线 $\{w=0\}\cup\{z=-w\}$。

</div>

<div data-mb-solution="triangular-flow-translation-explicit-answer" data-mb-for="triangular-flow-translation-explicit">

**1.2** 底坐标为 $w+t$，而 $\frac d{dt}(z(t)+1)=(w+t)(z(t)+1)$，所以
$$
\Phi_t(z,w)=\big(e^{wt+t^2/2}(z+1)-1,\ w+t\big).
$$
先走 $t$ 再走 $s$ 时两个指数相加，等于 $wt+t^2/2+(w+t)s+s^2/2=w(t+s)+(t+s)^2/2$；底坐标也加 $t+s$。这直接给出群律。

</div>

<div data-mb-solution="triangular-flow-base-pole-answer" data-mb-for="triangular-flow-base-pole">

**1.3** 对 $w_0\ne0$，局部可对 $1/w(t)$ 求导，得到 $1/w(t)=1/w_0-t$，故 $w(t)=w_0/(1-tw_0)$。若存在整时间解 $W(t)$，则 $(1-tw_0)W(t)=w_0$ 在零时刻附近成立，整函数恒等定理使其对所有 $t$ 成立；取 $t=1/w_0$ 即矛盾。因此不依赖纤维方程，就有初值不能一直求解。初值 $w_0=0$ 的底解确实恒为零，但完备性要求每个初值都可走任意复时间。

</div>

<div data-mb-solution="triangular-flow-two-sections-fixed-answer" data-mb-for="triangular-flow-two-sections-fixed">

**1.4** 每个时间变换是双全纯的，底坐标固定使其在任一纤维上限制成复平面的双全纯自同构。引理 1.1 给出仿射式 $z\mapsto Az+B$。固定 $0$ 得 $B=0$，固定 $1$ 得 $A=1$。所有 $w$、所有时间都如此，故全体变换都是恒等。

</div>

<div data-mb-solution="triangular-flow-first-return-average-answer" data-mb-for="triangular-flow-first-return-average">

**1.5** 底坐标在 $T=2\pi i$ 回到 $w$。写 $b(w)=\sum_{j\ge0}b_j w^j$；由于 $s$ 沿从 $0$ 到 $T$ 的直线走，$|e^s w|=|w|$，Taylor 级数一致绝对收敛，可以逐项积分。对 $j\ge1$，
$$
\int_0^T e^{js}\,ds=\frac{e^{jT}-1}{j}=0.
$$
只剩常项的积分 $T b_0$，故回归为 $(z,w)\mapsto(z+2\pi i b(0),w)$。这个公式也涵盖 $w=0$。

</div>

## 正规形与回归

<div data-mb-solution="triangular-normal-translation-first-integral-answer" data-mb-for="triangular-normal-translation-first-integral">

**2.1** 可取 $A(w)=w^2$；于是 $B'(w)=e^{-w^2}e^{w^2}=1$，取 $B(w)=w$。正规化为 $u=e^{-w^2}z-w$、$z=e^{w^2}(u+w)$，得到 $\dot u=0,\dot w=1$。任意不变整函数因而形如 $F(z,w)=f(e^{-w^2}z-w)$，其中 $f$ 任意整。由 $F(u,0)=f(u)$ 可见这个表示唯一。

</div>

<div data-mb-solution="triangular-normal-scaled-removable-term-answer" data-mb-for="triangular-normal-scaled-removable-term">

**2.2** 这里 $c=1,\alpha=2$，$A'(w)=(2+w-2)/w=1$，故取 $A(w)=w$，得到 $\beta(w)=w^3$。虽然次数 $2$ 共振，它的系数为零；次数 $3$ 可用 $B(w)=w^3/(3-2)=w^3$ 消去。于是 $u=e^{-w}z-w^3$，正规形为 $\dot u=2u,\dot w=w$。在 $t=2\pi i$ 时两个指数都等于一，回归在新坐标与旧坐标中都是恒等。

</div>

<div data-mb-solution="triangular-normal-resonance-return-answer" data-mb-for="triangular-normal-resonance-return">

**2.3** $c=2,\alpha=4$，可取 $A=0$，共振次数为 $2$。常值与三次项可去，$B(w)=1/(0-4)+w^3/(6-4)=-1/4+w^3/2$。令 $u=z-B(w)$ 得 $\dot u=4u+3w^2,\dot w=2w$，所以 $\gamma=3$。取 $T=\pi i$，由推论 2.3 得回归 $(u,w)\mapsto(u+3\pi i w^2,w)$。底坐标不变，换回 $z=u+B(w)$ 得同样的偏移。

</div>

<div data-mb-solution="triangular-normal-incommensurable-periods-answer" data-mb-for="triangular-normal-incommensurable-periods">

**2.4** 若两个坐标都非零，必须同时有 $t\in2\pi i\mathbb Z$ 和 $\sqrt2 t\in2\pi i\mathbb Z$。$\sqrt2$ 无理，故只有 $t=0$。若 $u=0,w\ne0$，只要求 $e^t=1$，时间集合为 $2\pi i\mathbb Z$；若 $w=0,u\ne0$，时间集合为 $(2\pi i/\sqrt2)\mathbb Z$；若 $u=w=0$，所有复时间都固定该点。

</div>

<div data-mb-solution="triangular-normal-weighted-invariants-answer" data-mb-for="triangular-normal-weighted-invariants">

**2.5** 若整函数 $F$ 对流不变，沿时间在零点求导，得
$$
0=VF=c(nu\partial_u+w\partial_w)F+\gamma w^n\partial_u F.
$$
令 $F_k$ 是 Taylor 级数中权 $k=np+q$ 的部分。因 $n\ge1$，每个权只有有限多的非负整数对 $(p,q)$。$w^n\partial_u$ 保权，且每次作用都使 $u$ 的次数降低一；于是它在该权空间上给出幂零算子 $N$。对 $F_k$ 的方程是 $(ck I+\gamma N)F_k=0$。当 $k>0$，$ck\ne0$，逆可由有限的几何级数写出，因此 $F_k=0$。当 $k=0$，只有 $p=q=0$ 的常数项。所以 $F$ 在原点附近为常数；沿任何通过原点的复直线使用一元恒等定理，它在整个 $\mathbb C^2$ 上取同一常数。常函数显然都不变。

</div>
