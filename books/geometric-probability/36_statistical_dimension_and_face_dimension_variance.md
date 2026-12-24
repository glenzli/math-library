# 第三十六章　不必真是子空间，也能用高斯投影量出一个平均维数

把标准高斯投到 $k$ 维子空间，平均平方长度是 $k$；投到一般凸锥，落到的面会变，平均平方长度也可不为整数。上一章把投影长度拆成了面维数和卡方半径两层。现在把卡方本身的波动扣掉，就能量出随机落面维数还会抖动多少。

**先修。** [高斯落面与卡方混合](35_gaussian_faces_and_conic_intrinsic_volumes.md)、条件期望、条件方差与高斯积分分部。

## 36.1　统计维数是同一张几何概率表的平均

对闭凸多面锥 $C\subset\mathbb R^d$ 定义

$$
\delta(C)=\mathbb E\|\Pi_CG\|^2,\qquad G\sim N(0,I_d).
$$

给定落面维数 $V_C=k$ 时，投影平方长度 $X=\|\Pi_CG\|^2$ 的条件均值为 $k$、条件方差为 $2k$。所以

$$
\delta(C)=\mathbb E V_C,\qquad
\operatorname{Var}(X)=2\delta(C)+\operatorname{Var}(V_C). \tag{36.1}
$$

对 $k$ 维子空间，统计维数确实等于 $k$；而对一般锥，直角分解给 $\delta(C)+\delta(C^\circ)=d$。同一高斯点落向相反两个锥时，由上一章 $V_C+V_{C^\circ}=d$ 几乎处处，因此两者的落面维数方差完全一样。

## 36.2　高斯 Poincaré 不等式将方差变成投影能量

我们使用 $\operatorname{Var}(f(G))\le\mathbb E\|\nabla f(G)\|^2$，这里仅需 $C^1$、函数及梯度至多多项式增长的情形。一个短证法是取独立的 $G'$，置 $G_t=tG+\sqrt{1-t^2}G'$。先对紧支撑光滑函数求

$$
\frac{d}{dt}\,\mathbb E[f(G)f(G_t)]
=\mathbb E\langle\nabla f(G),\nabla f(G_t)\rangle\qquad(0<t<1).
$$

分别对 $G,G'$ 高斯积分分部时，两项含 $f(G)\Delta f(G_t)$ 的系数为 $t$ 与 $-t$，恰好消去。$G_t$ 的边缘分布不变，故 Cauchy–Schwarz 将右侧压到 $\mathbb E\|\nabla f(G)\|^2$；从 $0$ 积到 $1$ 得所需方差界。先以截断和平滑近似处理一般给定的 $f$，再用高斯分布的各阶矩有限让函数及梯度在 $L^2$ 中通过极限。

对 $f(x)=\|\Pi_Cx\|^2$，前章的投影分解告诉我们

$$
f(x)=\operatorname{dist}(x,C^\circ)^2,\qquad
\nabla f(x)=2\Pi_Cx.
$$

后一个等式也能直接看到：用 $x$ 的最近点作 $x+h$ 的候选，把平方展开给出上界；用 $x+h$ 的最近点反过来作 $x$ 的候选给出下界。两条界的一次项同为 $2\langle x-\Pi_{C^\circ}x,h\rangle$，因为投影是 $1$-Lipschitz，换候选只会再产生 $O(\|h\|^2)$。这个 Lipschitz 性来自对两个投影点各写一条最小化的一阶不等式，合并后得到 $\|\Pi_C x-\Pi_C x'\|^2\le\langle\Pi_C x-\Pi_C x',x-x'\rangle$。所以 $f$ 的增长至多二次，梯度至多线性，满足上述方差界。

由此 $\operatorname{Var}(X)\le4\delta(C)$，从 (36.1) 扣去 $2\delta(C)$ 得 $\operatorname{Var}(V_C)\le2\delta(C)$。对 $C^\circ$ 再做一次，利用互补维数，得

$$
\boxed{\operatorname{Var}(V_C)\le2\min\{\delta(C),\,d-\delta(C)\}.} \tag{36.2}
$$

这是普适界，不声称每只锥都到达上界。它表明很窄或接近全空间的锥，落面维数的波动会受到比单用环境维数更强的限制。

## 36.3　两个算得出偏差的例子

对正象限，$V_C\sim\operatorname{Bin}(d,1/2)$，所以 $\delta(C)=d/2$，$\operatorname{Var}(V_C)=d/4$；(36.2) 在这里只给 $d$。对平面开角 $\theta$ 的楔形，写 $u=\theta/\pi$，概率表依次为 $((1-u)/2,1/2,u/2)$，故

$$
\delta(C)=\tfrac12+u,\qquad \operatorname{Var}(V_C)=\tfrac14+u-u^2.
$$

这个例子还区分两种「维数」：楔形对任意 $0<\theta<\pi$ 都有二维内部，面维数的平均却随开角连续变化。相反，统计维数不能仅凭组合上的面数得到，因为各面还带着不同的角度权。

## 习题

[查看本章题解](SOLUTIONS.md#第三十六章)

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 对平面开角 $\theta$ 的楔形，从概率表计算 $\delta$ 和方差，并判定方差在什么开角最大。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 对正象限，不经面概率表，直接用 $\max(G_i,0)^2$ 的独立性算 $\mathbb EX$ 和 $\operatorname{Var}(X)$，再由 (36.1) 求落面维数方差。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 取 $C=\{x_d\ge0\}\subset\mathbb R^d$。求 $\delta(C)$、$\operatorname{Var}(V_C)$ 及 (36.2) 的上界。标准上界是否取等？

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 对同一空间的两闭凸多面锥，证明 $C\subset D$ 时 $\delta(C)\le\delta(D)$，并证明真包含时不等号严格。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 用 (36.2) 给出 $\mathbb P(|V_C-\delta(C)|\ge s)$ 的上界。若某列锥有 $d\to\infty$ 且 $\delta(C)$ 有统一上界，说明 $V_C/\sqrt d$ 在概率意义下趋于零。

</div>
