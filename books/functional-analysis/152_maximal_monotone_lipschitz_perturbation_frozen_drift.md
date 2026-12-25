# 第一百五十二章 Lipschitz 扰动的非线性半群与冻结漂移逼近

上一章把极大单调演化推广到给定的非自治外力。许多系统中外力依赖当前状态，即 $u'+Au+B(u)\ni0$。如果 $B$ 非单调，直接将 $A+B$ 当作极大单调关系是不正确的。我们利用外力演化的稳定性构造该扰动流，并给出不会把迭代点推出定义域闭包的时间离散方案。

## 152.1 固定点构造

设 $H$ 为实 Hilbert 空间，$A$ 极大单调，$X=\overline{D(A)}$，$B:X\to H$ 为 Lipschitz 映射，常数 $L\ge0$。给定初点 $x\in X$，在完备度量空间 $C([0,T];X)$ 上定义

$$
(\mathcal F_x w)(t)=U_{-B(w(\cdot))}(t)x,
$$

其中 $U$ 为上一章构造的阶梯极限外力流。$B\circ w$ 连续故 Bochner 可积。由外力比较式，对任意 $w,z$，

$$
\|\mathcal F_x w(t)-\mathcal F_x z(t)\|
\le L\int_0^t\|w(s)-z(s)\|ds.
$$

取带指数权的一致距离 $d_\eta(w,z)=\sup_{0\le t\le T}e^{-\eta t}\|w(t)-z(t)\|$，其中 $\eta>L$，则

$$
d_\eta(\mathcal F_xw,\mathcal F_xz)
\le \frac{L}{\eta}d_\eta(w,z).
$$

此距离与有限区间的一致距离等价，空间仍完备。由 Banach 不动点定理，对每个有限 $T$ 有唯一固定点 $u_x$。不同时间区间的固定点限制一致（由上一章外力演化的重启性质以及固定点唯一性），所以定义 $P(t)x=u_x(t)$ 对所有 $t\ge0$ 成立。该轨道满足

$$
u_x=U_{-B(u_x)}(\cdot)x.
$$

这个固定点定义给出广义解，不需要预先证明 $A+B$ 单调，甚至不需假设 $B$ 定义在整个 $H$ 上。

## 152.2 稳定、半群律与图初值强解

**定理。** $P(t)$ 构成 $X$ 上连续非线性半群，并满足

$$
\|P(t)x-P(t)y\|\le e^{Lt}\|x-y\|.
$$

若 $x\in D(A)$，轨道在每个有限时间区间 Lipschitz，且满足 $u'+p+B(u)=0$、$p\in Au$ 几乎处处，并且所有时刻属于 $D(A)$。

**证明。** 外力比较式应用于两个固定点给

$$
\|u_x(t)-u_y(t)\|\le\|x-y\|+L\int_0^t\|u_x(s)-u_y(s)\|ds.
$$

Gronwall 积分不等式给稳定界。利用上一章重启性质，$r\mapsto u_x(s+r)$ 是以 $u_x(s)$ 为初值的同一固定点，所以唯一性给 $P(t+s)x=P(t)P(s)x$。连续轨道及 $P(0)x=x$ 已由固定点定义保证。

现取图初值 $x$，选 $p_0\in Ax$。与无外力轨道 $S_0(h)x$ 作比较：

$$
\|P(h)x-x\|\le \|S_0(h)x-x\|+\int_0^h\|B(P(s)x)\|ds
\le h\big(\|p_0\|+K_T\big)
$$

对 $0\le h\le T$，其中 $K_T=\sup_{0\le s\le T}\|B(P(s)x)\|<\infty$（轨道连续）。再由半群律及稳定性，

$$
\|P(t+h)x-P(t)x\|\le e^{Lt}\|P(h)x-x\|
\le e^{LT}h(\|p_0\|+K_T)
$$

对 $t+h\le T$ 成立，故 $u_x$ Lipschitz。因 Hilbert 空间中 Lipschitz 轨道为 Sobolev 绝对连续函数，外力 $-B(u_x)$ 也是 Lipschitz，属于 $W^{1,1}$。由上一章图初值强解定理，固定点轨道确满足原微分包含且属于 $D(A)$ 于每个时刻。定理得证。

若 $B$ 还满足 $\langle B(x)-B(y),x-y\rangle\ge\alpha\|x-y\|^2$，$\alpha\ge0$，则得到更好的稳定性

$$
\|P(t)x-P(t)y\|\le e^{-\alpha t}\|x-y\|.
$$

先对图初值强解计算距离平方导数，由 $A$ 单调性与 $B$ 的 $\alpha$-强单调性得 $(\|u_x-u_y\|^2)'\le-2\alpha\|u_x-u_y\|^2$。积分得到指数界，再用图初值稠密性及已得 Lipschitz 稳定性推至全部 $X$。特别地，若 $B$ 只是普通单调，扰动流仍为收缩流；若 $B$ 非单调，只能一般地使用 $e^{Lt}$ 界。

## 152.3 保持定义域闭包的冻结漂移

一个显式想法是先作 $x-hB(x)$ 再用 $A$ 的半群传播，但 $x-hB(x)$ 可能不属于 $X$（而半群只在 $X$ 上定义）。因此这里采用另一种可行的冻结漂移步：

$$
F_h(x)=S_{-B(x)}(h)x,\qquad x_{j+1}=F_h(x_j).
$$

这里 $S_b$ 是关系 $A-b$ 的半群，所以 $S_{-B(x)}$ 传播关系 $A+B(x)$ 中冻结的常向量。它对所有 $x\in X$ 有定义、保持在 $X$，且不要求 $B$ 将 $X$ 映回自身。取分段连续轨道

$$
u_h(jh+\tau)=S_{-B(x_j)}(\tau)x_j,\qquad 0\le\tau\le h,
$$

在最后区间如有必要只取到指定终止时刻。此方法将 $B$ 冻结为常值，真实处理每步的自治平移关系；它不是显式 Euler 步，也不声称每次平移半群都能以一次预解求出。

由常外力稳定性，

$$
\|F_h(x)-F_h(y)\|\le\|x-y\|+h\|B(x)-B(y)\|
\le(1+Lh)\|x-y\|.
$$

连续插值在每一段内也有相同形式的稳定性：在网格点用 $1+Lh$，区间内部用 $1+L\tau$。所以对任意两起点 $x,y$，插值轨道在时刻 $t$ 的距离至多 $e^{Lt}\|x-y\|$。

## 152.4 图初值的一阶全局误差

**定理（冻结漂移误差）。** 若 $x_0\in D(A)$，设 $u(t)=P(t)x_0$ 在 $[0,T]$ 的 Lipschitz 常数为 $M_T$。则对上节冻结漂移插值，

$$
\sup_{0\le t\le T}\|u_h(t)-u(t)\|
\le \frac{M_T h}{2}(e^{LT}-1).
$$

$L=0$ 时两条轨道恰一致。

**证明。** 固定 $t_j=jh$，对精确轨道的下一段，重启性质使其外力为 $-B(u(t_j+s))$。对同初值的冻结段则为 $-B(u(t_j))$。上一章外力稳定性给任意 $0\le\tau\le h$ 且 $t_j+\tau\le T$，

$$
\|S_{-B(u(t_j))}(\tau)u(t_j)-u(t_j+\tau)\|
\le L\int_0^\tau\|u(t_j+s)-u(t_j)\|ds
\le\frac{LM_T\tau^2}{2}.
$$

定义网格误差 $e_j=\|x_j-u(t_j)\|$。利用冻结步稳定性及局部误差，

$$
e_{j+1}\le(1+Lh)e_j+\frac{LM_T h^2}{2},\qquad e_0=0.
$$

若 $L>0$，求几何级数得 $e_j\le M_T h((1+Lh)^j-1)/2$。在内部时刻，

$$
\begin{aligned}
\|u_h(t_j+\tau)-u(t_j+\tau)\|
&\le (1+L\tau)e_j+LM_T\tau^2/2\\
&\le\frac{M_T h}{2}\big[(1+L\tau)(1+Lh)^j-1\big]\\
&\le \frac{M_T h}{2}(e^{LT}-1),
\end{aligned}
$$

其中第二步用 $\tau^2\le h\tau$。$L=0$ 时 $B$ 常值，精确流与各冻结段由自治半群律完全一致，结论仍成立。

对于任意 $x_0\in X$，取图初点 $y\to x_0$。利用精确与近似流的统一稳定性，在 $[0,T]$ 上

$$
\sup_t\|u_h(t;x_0)-u(t;x_0)\|
\le 2e^{LT}\|x_0-y\|+\sup_t\|u_h(t;y)-u(t;y)\|.
$$

先固定 $y$ 令 $h\downarrow0$，再令 $y\to x_0$，即得一般初点的一致收敛。最后一步没有统一控制图初值可能很大的速度常数，所以不能从该逼近论证直接得到一般初值的 $O(h)$ 率。

## 习题

<div data-mb-exercise="ch152-ex01">

证明指数加权一致距离与普通一致距离等价，计算固定点算子的收缩因子，并说明为什么有限区间长度不用满足 $LT<1$。

</div>

<div data-mb-exercise="ch152-ex02">

若 $A=0$、$B(x)=-\lambda x$（$\lambda>0$），直接求扰动流，说明 $e^{Lt}$ 稳定界一般不能改进为收缩界。

</div>

<div data-mb-exercise="ch152-ex03">

设 $A=N_C$ 是非空闭凸集的法锥关系。说明普通显式漂移后接 $A$ 半群为什么可能无定义，并证明冻结漂移步仍定义于所有 $x\in C$。

</div>

<div data-mb-exercise="ch152-ex04">

对 $A=0$、$B(x)=\lambda x$（$\lambda>0$），计算冻结漂移网格及精确解；当 $h\to0$、$Nh=T$ 时，验证网格误差的阶数。

</div>

<div data-mb-exercise="ch152-ex05">

若 $A=\partial\phi$、$B$ Lipschitz，且图初值满足 $u' +p+B(u)=0$，写出由凸链式法则得到的精确能量等式；若 $B=\nabla\psi$ 且 $\psi$ 连续可微，说明总能量的耗散关系。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十二章)
