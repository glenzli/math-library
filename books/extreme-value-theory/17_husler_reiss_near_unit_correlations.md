# 第十七章　当相关随样本变高，极端怎样介于独立与同步之间

同一场试验中把两只传感器放得越来越近，样本越多，两个通道的读数也越像。如果它们始终有一个固定的相关系数，上一章告诉我们，极高处的共同超越在边际尺度上会消失；如果两通道始终给同一个数，两个最大值又完全同步。两种结论还留着一大片中间情况：相关系数向一靠拢的速度，是否和最大值门槛的尺度恰能抵消？在这个窗口里，两个最大值既不是独立的，也不是同一个最大值，依赖强度可以从显式的正态尾积分读出来。

## 17.1　两个极端同时让维度和门槛变化

在第 $n$ 行，观察 $n$ 个相互独立的二元标准正态向量 $(X_{nj},Y_{nj})$，$1\le j\le n$；每对的相关系数为 $\rho_n\in(-1,1)$。行与行之间不要求独立。令 $M_{1,n}=\max_j X_{nj}$、$M_{2,n}=\max_j Y_{nj}$。取边际刻度
$$
n\bar\Phi(b_n)=1,\qquad u_n(x)=b_n+\frac{x}{b_n},\qquad n>2.
$$
由[第十六章](16_gaussian_joint_tail_and_residual_dependence.md)的 (16.1)，$b_n\to\infty$、$b_n^2\sim2\log n$、$n\phi(b_n)/b_n\to1$，且 $n\bar\Phi(u_n(x))\to e^{-x}$。最后一式可直接将 $u_n(x)$ 与 $b_n$ 的两个 Mills 等价式相除，密度比趋于 $e^{-x}$。因此边际仍在通常的 Gumbel 刻度上；变化的是两者一起越界的概率。

**定理 17.1（Hüsler–Reiss 的相关窗口）。** 设
$$
b_n^2(1-\rho_n)\longrightarrow 2\lambda^2,\qquad 0\le\lambda\le\infty.
\tag{17.1}
$$
对固定实数 $x,y$，
$$
P(M_{1,n}\le u_n(x),M_{2,n}\le u_n(y))
\longrightarrow H_\lambda(x,y)=\exp[-V_\lambda(x,y)].
$$
当 $0<\lambda<\infty$，
$$
V_\lambda(x,y)
=e^{-x}\Phi\!\left(\lambda+\frac{y-x}{2\lambda}\right)
 +e^{-y}\Phi\!\left(\lambda+\frac{x-y}{2\lambda}\right).
\tag{17.2}
$$
两端用 $V_0(x,y)=e^{-\min(x,y)}$、$V_\infty(x,y)=e^{-x}+e^{-y}$，分别对应完全同步与独立的两个极大值。

**证明。** 写 $r_n=P(X_{n1}>u_n(x)\text{ 或 }Y_{n1}>u_n(y))$。由于行内独立，最大值不越界的概率为 $(1-r_n)^n$，所以只需计算 $nr_n$。将并集拆为 $Y_{n1}>u_n(y)$ 及 $X_{n1}>u_n(x),Y_{n1}\le u_n(y)$ 两件互斥的事，前一项乘 $n$ 趋于 $e^{-y}$。对后一项在 $X_{n1}=b_n+s/b_n$ 处条件化，因条件正态的均值为 $\rho_n X_{n1}$、方差 $1-\rho_n^2$，得
$$
n\int_x^\infty \frac{\phi(b_n+s/b_n)}{b_n}
 \Phi\!\left(
 \frac{b_n^2(1-\rho_n)+y-\rho_n s}{b_n\sqrt{1-\rho_n^2}}
 \right)\,ds.
\tag{17.3}
$$
密度因子乘 $n$ 等于 $[n\phi(b_n)/b_n]\exp[-s-s^2/(2b_n^2)]$，在 $s\ge x$ 可被正常数乘 $e^{-s}$ 支配。当 $0<\lambda<\infty$ 时，$\rho_n\to1$ 且 $b_n\sqrt{1-\rho_n^2}\to2\lambda$，所以 (17.3) 趋于
$$
I=\int_x^\infty e^{-s}\Phi\!\left(\lambda+\frac{y-s}{2\lambda}\right)\,ds.
$$
写 $a(s)=\lambda+(y-s)/(2\lambda)$。对这个积分分部，结合 $\frac{d}{ds}\Phi(a(s))=-\phi(a(s))/(2\lambda)$，得
$$
I=e^{-x}\Phi(a(x))
-\int_x^\infty\frac{e^{-s}}{2\lambda}\phi(a(s))\,ds
=e^{-x}\Phi(a(x))-e^{-y}\Phi(a(x)-2\lambda).
$$
最后一步令 $v=a(s)$，用 $e^{2\lambda v-2\lambda^2}\phi(v)=\phi(v-2\lambda)$。加回 $e^{-y}$ 即 (17.2)。

若 $\lambda=0$，条件参数的分子趋于 $y-s$、分母趋零，除 $s=y$ 外条件概率趋为 $\mathbf1_{\{s<y\}}$，故 $nr_n\to e^{-y}+\int_x^\infty e^{-s}\mathbf1_{\{s<y\}}ds=e^{-\min(x,y)}$。若 $\lambda=\infty$，记 $A_n=b_n^2(1-\rho_n)\to\infty$。条件参数的分子为 $A_n+O(1)$，分母至多 $\sqrt{2A_n}$，故条件概率趋一，$nr_n\to e^{-x}+e^{-y}$。各情形均可用 (17.3) 的同一个支配函数。最后 $nr_n$ 有限，且 $r_n\to0$，由 $n\log(1-r_n)\to-\lim nr_n$ 得最大值极限。

## 17.2　如何读懂窗口的两个端点

由 $b_n^2\sim2\log n$，有限正窗口正是 $(1-\rho_n)\log n\to\lambda^2$。当 $\rho_n$ 固定小于一，或虽趋一但 $1-\rho_n$ 远大于 $1/\log n$，极大值极限独立。若 $1-\rho_n$ 比 $1/\log n$ 小得多，极限同步。原始结果见 [Hüsler 与 Reiss（1989）](https://doi.org/10.1016/0167-7152(89)90106-5)。

**推论 17.2（对角极值系数与极大稳定性）。** 按[第十章](10_bivariate_extremal_coefficients_and_tail_dependence.md)的对角定义，
$$
H_\lambda(x,x)=\exp[-\theta_\lambda e^{-x}],\qquad
\theta_\lambda=2\Phi(\lambda)
$$
（$\Phi(\infty)=1$）。极限律的上尾依赖系数为 $2-\theta_\lambda$。且对任意正整数 $m$，有
$$
H_\lambda(x+\log m,y+\log m)^m=H_\lambda(x,y).
$$

**证明。** 在 (17.2) 令 $y=x$ 得对角式；同步和独立端点也给同样的 $\theta_\lambda$。记边际超越概率为 $1-\exp(-e^{-x})\sim e^{-x}$。用容斥从对角联合分布得到共同超越概率 $1-2\exp(-e^{-x})+\exp(-\theta_\lambda e^{-x})=(2-\theta_\lambda)e^{-x}+O(e^{-2x})$，故比例趋于 $2-\theta_\lambda$。最后同时平移两个参数 $\log m$，两个差 $y-x,x-y$ 不变，而系数 $e^{-x},e^{-y}$ 都除以 $m$，所以指数函数取 $m$ 次幂后恢复原律。端点也满足同样平移关系。

例如 $\lambda=1$ 时，$\theta$ 介于 $1$ 与 $2$，反映两台仪器的有效极端数既未合为一台，也不是两台独立仪器。每个有限的第 $n$ 行仍是 $\rho_n<1$ 的二元正态，所以先固定 $n$ 再把阈值送向无穷，上尾依赖依旧为零。正的极限尾依赖来自相关与门槛**同时**变化，和第十六章固定参数的结论不矛盾。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 取 $\rho_n=1-1/\log n$（只在充分大的 $n$ 使用）。求 $\lambda$、对角极值系数、极限律的上尾依赖系数。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 依次取 $1-\rho_n=(\log n)^{-2}$、$1-\rho_n=(\log n)^{-1/2}$ 及 $\rho_n=1/3$，分别判定极大值的极限是同步还是独立。为何一个趋于一的相关系数仍可能给独立极限？

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 取 $\lambda=1,x=0,y=2$，求 $V_\lambda(x,y)$ 和极限概率；解释为什么两个正态分布函数的参数不同。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 若希望同一门槛下两坐标最大值都不越界的极限概率为 $\alpha\in(0,1)$，在 $u_n(x)$ 刻度上求 $x$，比较 $\lambda=0$ 与 $\lambda=\infty$ 所需的偏移量。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 设 $0<\lambda<\infty$，对同一行单对读数，求 $P(Y_{n1}>u_n(x)\mid X_{n1}>u_n(x))$ 的极限。这个值与固定行先令阈值趋于无穷的答案相同吗？

</div>
