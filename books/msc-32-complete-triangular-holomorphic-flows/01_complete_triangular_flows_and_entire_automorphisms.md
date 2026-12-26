# 第一章　整个复时间都能走，向量场必须长什么样

先固定底坐标 $w$，只让上面的 $z$ 沿一条复直线运动。方程 $\dot z=z^2$ 对每个初值都有局部解，但非零初值会让解在某个有限复时刻发散。改成 $\dot z=h(w)z+k(w)$ 后，无论 $h,k$ 在 $w$ 上怎样变化，对每根固定纤维都只要解一个仿射方程，所有复时间都有意义。若 $w$ 本身也随时间变化，需要追踪从一根纤维到另一根纤维的映射。只要能正着走任意久并完全倒回，它就不能在纤维内折叠或漏点。

## 为什么一条复直线只允许仿射自同构

**引理 1.1（整个复平面的全纯自同构）。** 若 $F:\mathbb C\to\mathbb C$ 为双全纯映射，则 $F(z)=Az+B$，其中 $A,B\in\mathbb C$、$A\ne0$。

**证明。** 对闭圆盘 $K$，其在 $F$ 下的原像是连续逆映射 $F^{-1}$ 对 $K$ 的像，因此紧。于是 $|F(z)|\to\infty$ 当 $|z|\to\infty$。在 $0<|\zeta|$ 足够小时取 $G(\zeta)=1/F(1/\zeta)$；它趋于零，故可全纯延拓到 $G(0)=0$，且不是零函数。令 $m\ge1$ 为零点阶数，写 $G(\zeta)=\zeta^m H(\zeta)$，其中 $H(0)\ne0$。在小圆盘内 $|H|$ 有正下界，所以 $|F(z)|=O(|z|^m)$ 当 $|z|\to\infty$。对原点用任意大的圆作 Cauchy 系数估计，所有高于 $m$ 阶的系数为零，故 $F$ 为多项式。因 $(F^{-1})'(F(z))F'(z)=1$，其导数没有零点。次数至少二的多项式，其导数有根，故这里只能是一次。$\square$

## 完备流在底和纤维上都可逆

在 $\mathbb C^2$ 的坐标 $(z,w)$ 上研究三角全纯向量场
$$
V=P(z,w)\partial_z+Q(w)\partial_w,
$$
其中 $P$ 与 $Q$ 都是整函数。$\partial_z,\partial_w$ 指复坐标向量，随流的方程是 $\dot z=P(z,w)$、$\dot w=Q(w)$，点表示对复时间 $t$ 求导。若存在联合全纯的映射 $\Phi:\mathbb C\times\mathbb C^2\to\mathbb C^2$，对所有初值解该方程，且 $\Phi_0=\mathrm{id}$、$\Phi_{s+t}=\Phi_s\circ\Phi_t$，便称 $V$ 完备。于是每个 $\Phi_t$ 都是双全纯自同构，逆为 $\Phi_{-t}$。

**定理 1.2（三角场的完备判据）。** 上述 $V$ 完备，当且仅当存在常数 $c,d$ 与整函数 $a(w),b(w)$ 使
$$
Q(w)=cw+d,\qquad P(z,w)=a(w)z+b(w).
$$

**证明。** 若 $V$ 完备，$\Phi_t$ 的第二坐标只依赖 $w$。确实，两条相同底初值的轨迹，其第二坐标都解 $\dot w=Q(w)$；零时刻的 Taylor 系数由初值及方程递推决定，局部相同；因两解全纯于整个时间平面，恒等定理给出全局相同。记底变换为 $W_t(w)$，流的群律表明 $W_{-t}$ 是它的全纯逆。由引理 1.1，$W_t(w)$ 对 $w$ 仿射；其常项与一次系数可用 $W_t(0)$ 与 $W_t(1)-W_t(0)$ 表出，在 $t$ 中全纯。在 $t=0$ 求导便得 $Q(w)=cw+d$。

同一 $t$ 下，纤维 $\{w=w_0\}$ 送到纤维 $\{w=W_t(w_0)\}$，$\Phi_{-t}$ 在后一纤维上给出逆。因此其第一坐标在固定 $t,w_0$ 后，作为 $z$ 的函数，是一元全纯自同构。再用引理 1.1 得第一坐标为 $A(t,w)z+B(t,w)$，其中 $B$ 在 $z=0$ 取值，$A$ 是 $z=1$ 与 $z=0$ 值之差，所以二者联合全纯。在 $t=0$ 求导给出 $P(z,w)=a(w)z+b(w)$，$a,b$ 为整函数。

反过来，若 $P,Q$ 具有所列形式，定义整函数
$$
\Lambda_c(t)=
\begin{cases}
(e^{ct}-1)/c,&c\ne0,\\
t,&c=0,
\end{cases}
\qquad W(t,w)=e^{ct}w+d\Lambda_c(t).
$$
令
$$
A(t,w)=\int_0^t a(W(s,w))\,ds,\qquad
Z(t,z,w)=e^{A(t,w)}
\left(z+\int_0^t e^{-A(s,w)} b(W(s,w))\,ds\right).
$$
积分可沿从 $0$ 到 $t$ 的直线计算。代入 $s=ut$ 后它们是 $u\in[0,1]$ 上的参数积分，关于复参数的 Riemann 和在各紧集上一致收敛；被积函数在所有参数上全纯，故 $A,Z$ 联合全纯。固定 $w$ 时，这些积分是整函数被积项的原函数。分别求导，得到 $\dot W=cW+d$ 与 $\dot Z=a(W)Z+b(W)$，且初值正确。对固定初值，底方程的解由积分因子唯一，随后纤维线性方程也唯一。把一段解从时间 $t$ 续走时间 $s$ 就得到群律，因此 $\Phi_t=(Z,W)$ 是所需的完备流。$\square$

特别地，就算 $a(w)$ 或 $b(w)$ 在 $w$ 上不是多项式，也不妨碍完备性。限制的是每根纤维上的 $z$ 形状，以及底变量自身的方程。这与一般非三角向量场的完备性是不同的问题。

## 习题

<div data-mb-exercise="triangular-flow-horizontal-fixed-set">

**1.1** 解 $\dot w=0,\ \dot z=wz+w^2$，写出包括 $w=0$ 在内的全纯流，并找出被每个时间变换都固定的点。

</div>

<div data-mb-exercise="triangular-flow-translation-explicit">

**1.2** 解 $\dot w=1,\ \dot z=wz+w$。直接核对流在连续运行 $t$ 与 $s$ 之后与一次运行 $s+t$ 相同。

</div>

<div data-mb-exercise="triangular-flow-base-pole">

**1.3** 若底方程改成 $\dot w=w^2$，证明任意三角场 $P(z,w)\partial_z+w^2\partial_w$ 都不完备。请指出初值 $w=0$ 的特殊性为什么并不改变结论。

</div>

<div data-mb-exercise="triangular-flow-two-sections-fixed">

**1.4** 设三角完备流保持底坐标 $w$ 不变，而且对每个 $w$，每个时间变换都固定纤维上的 $z=0$ 与 $z=1$。证明这个流是恒等流。

</div>

<div data-mb-exercise="triangular-flow-first-return-average">

**1.5** 设 $\dot w=w,\ \dot z=b(w)$，其中 $b$ 复整。求复时间 $2\pi i$ 的回归映射。可沿解 $w(s)=e^s w$ 将 $b$ 的 Taylor 级数逐项积分。

</div>
