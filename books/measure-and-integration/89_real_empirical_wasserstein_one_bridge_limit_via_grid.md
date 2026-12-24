# 第八十九章 实线上经验 Wasserstein-1 距离的 Gaussian 桥极限

第85至88章给出经验分布的 Wasserstein 一致性、不同维数的收敛上界和集中估计。在一维且指标为一时，可以获得更精确的分布结论：将距离乘以样本量平方根，极限不再是简单常数或单一正态变量，而是 Brownian 桥通过总体分布函数产生的绝对值积分。本章用有限维中心极限定理及可控的积分网格误差证明局部结果，无需预先引用整个经验过程的函数空间极限定理。

## 89.1 经验分布函数与积分距离

设 $X_1,X_2,\ldots$ 独立同分布于实概率测度 $\mu$，其分布函数为 $F$。记

$$
\mu_n=\frac1n\sum_{i=1}^n\delta_{X_i},\qquad
F_n(x)=\frac1n\sum_{i=1}^n\mathbf1_{\{X_i\le x\}},\qquad
G_n(x)=\sqrt n(F_n(x)-F(x)).
$$

假定 $\int |x|\mu(dx)<\infty$，于是每个经验测度几乎处处有有限一阶矩。由第45、81章的一维最优单调耦合，

$$
W_1(\mu_n,\mu)=\int_{\mathbb R}|F_n(x)-F(x)|\,dx.
$$

可直接由分位耦合验证此等式：对两个实数 $u,v$，距离 $|u-v|$ 等于 $\int_{\mathbb R}|\mathbf1_{\{u\le x\}}-\mathbf1_{\{v\le x\}}|dx$；在共同均匀变量的分位耦合下，两个指示事件分别是以零为起点、长度为 $F_n(x),F(x)$ 的区间，因此差的概率恰为 $|F_n(x)-F(x)|$，应用 Tonelli 即得。

故欲研究的统计量为 $V_n=\sqrt n W_1(\mu_n,\mu)=\int_{\mathbb R}|G_n(x)|dx$。先对一个有限区间 $[a,b]$ 考虑 $V_n[a,b]=\int_a^b|G_n(x)|dx$。

## 89.2 有限维 Gaussian 极限

设 $B(t)$ 是标准 Brownian 桥，即具有连续样本路径、零均值及协方差

$$
\mathbb E[B(s)B(t)]=\min(s,t)-st,\qquad 0\le s,t\le1
$$

的 Gaussian 过程。例如令 $B(t)=M(t)-tM(1)$，其中 $M$ 为标准 Brownian 运动。记 $G(x)=B(F(x))$。对于任意固定 $x_1,\ldots,x_m$，$G_n(x_j)$ 由独立有界向量的归一化中心和构成。单个观测向量的协方差为

$$
\operatorname{Cov}(\mathbf1_{\{X\le x_i\}},\mathbf1_{\{X\le x_j\}})
=F(\min(x_i,x_j))-F(x_i)F(x_j).
$$

这正是 $(G(x_i),G(x_j))$ 的协方差。由有限维中心极限定理（允许奇异协方差），向量 $(G_n(x_1),\ldots,G_n(x_m))$ 依分布收敛于 $(G(x_1),\ldots,G(x_m))$。在原子位置处也成立，不要求 $F$ 连续。

## 89.3 积分网格误差的统一二阶控制

取分割 $a=x_0<x_1<\cdots<x_m=b$，网格最大宽度 $\delta=\max_j(x_{j+1}-x_j)$。定义左端点阶梯积分

$$
V_n^\delta=\sum_{j=0}^{m-1}(x_{j+1}-x_j)|G_n(x_j)|.
$$

对 $x_j\le x<x_{j+1}$，两经验过程的差是区间事件 $\{x_j<X_i\le x\}$ 的中心归一化和。其方差至多 $F(x)-F(x_j)\le F(x_{j+1})-F(x_j)$。由 $\big||u|-|v|\big|\le|u-v|$ 和 Minkowski 积分不等式，

$$
\begin{aligned}
\|V_n[a,b]-V_n^\delta\|_{L^2}
&\le\sum_j (x_{j+1}-x_j)\sqrt{F(x_{j+1})-F(x_j)}\\
&\le\sqrt{(b-a)\sum_j(x_{j+1}-x_j)(F(x_{j+1})-F(x_j))}\\
&\le\sqrt{(b-a)\delta}.
\end{aligned}
$$

第二个不等式为 Cauchy–Schwarz，最后用分布函数单调性和总增量不超过一。对 $G=B\circ F$ 完全一样，因为当 $s\le t$ 时 $\mathbb E|B(t)-B(s)|^2=(t-s)(1-(t-s))\le t-s$。记 $V[a,b]=\int_a^b|B(F(x))|dx$、$V^\delta$ 为相应阶梯积分，则 $\|V[a,b]-V^\delta\|_2\le\sqrt{(b-a)\delta}$。

这里积分误差界既对样本量一致，又允许总体分布函数跳跃，故可以用极粗的有限维中心极限定理推出积分极限。

## 89.4 有限区间极限及紧支撑情形

对固定网格，由第89.2节和连续映射定理，$V_n^\delta$ 依分布收敛至 $V^\delta$。对任意有界 Lipschitz 测试函数 $\psi:\mathbb R\to\mathbb R$，记 Lipschitz 常数为 $L$，则

$$
\begin{aligned}
|\mathbb E\psi(V_n[a,b])-\mathbb E\psi(V[a,b])|
\le{}&2L\sqrt{(b-a)\delta}
+|\mathbb E\psi(V_n^\delta)-\mathbb E\psi(V^\delta)|.
\end{aligned}
$$

先令 $n\to\infty$，再令 $\delta\to0$，由有界 Lipschitz 测试刻画弱收敛，

$$
\boxed{\int_a^b|\sqrt n(F_n(x)-F(x))|dx
\ \Longrightarrow\ \int_a^b|B(F(x))|dx.}
$$

若 $\mu$ 支撑于 $[a,b]$，那么几乎处处样本均在区间内，区间外分布函数差为零；同样 $F$ 在区间外为零或一，桥在两个端点为零。因此

$$
\sqrt n W_1(\mu_n,\mu)\ \Longrightarrow\ \int_{\mathbb R}|B(F(x))|dx .
$$

例如 $\mu$ 为 $[0,1]$ 上均匀分布，极限为 $\int_0^1|B(t)|dt$。若 $\mu$ 仅在两个点 $u<v$ 上有质量 $p,1-p$，$0<p<1$，极限就是 $(v-u)|B(p)|$，为有显式尺度的半正态变量。这说明即使经验分布本身满足中心极限定理，Wasserstein 距离作为绝对偏差积分，其极限通常不是正态分布。下一章处理非紧支撑的积分尾部及矩极限。

## 习题

<div data-mb-exercise="ch89-ex01">

从分位耦合定义出发，严格证明一维 $W_1$ 等于两个分布函数差的绝对积分，说明为什么允许原子。

</div>
<div data-mb-exercise="ch89-ex02">

对两个点 $u<v$，计算 $G_n(v)-G_n(u)$ 的方差。对 Brownian 桥计算对应的 $G(v)-G(u)$ 方差，并验证两式相同。

</div>
<div data-mb-exercise="ch89-ex03">

设 $[a,b]$ 长度为3，以 $m$ 个等宽子区间分割。给出有限样本和 Gaussian 极限的积分阶梯近似误差 $L^2$ 上界。若要各自不超过 $0.01$，由此上界保证的最小 $m$ 是多少？

</div>
<div data-mb-exercise="ch89-ex04">

设总体为两个点 $0,2$，概率分别为 $1/4,3/4$。用二项分布直接计算缩放 W1 的极限分布，核对 Brownian 桥表达式。

</div>
<div data-mb-exercise="ch89-ex05">

设总体支撑在三个点 $-1,0,2$，概率分别为 $1/3,1/3,1/3$。把桥积分写为两个相关正态变量绝对值的加权和，并给出其协方差矩阵。

</div>

[本章习题解答](SOLUTIONS.md#第八十九章)
