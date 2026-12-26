# 第一章　哪些频率决定周期方程能否求解

设输入是一段重复出现的波形。每次读数都把整个周期内的值加权平均，而权只由时刻之间的差决定。移动这段波形的起点，平均规则仍然相同，因此可以试着分别追踪每个三角波分量。对某个频率而言，反馈可能把它完整地送回来。这时方程右端在这个频率上能取什么值，以及解本身还可留下多少自由度，都可从一个系数读出。

## 1.1 每个三角指数只读一个核系数

在圆周 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ 上取归一化测度 $d\mu(t)=dt/(2\pi)$。对 $k\in L^1(\mathbb T;\mathbb C)$ 与 $u\in L^2(\mathbb T;\mathbb C)$，定义

$$
(Ku)(t)=\int_{\mathbb T}k(s)u(t-s)\,d\mu(s)
$$

并研究 $u=f+Ku$，其中 $f\in L^2$。函数都按几乎处处相等识别。$u$ 也是 $L^1$ 函数，故 $\int\int|k(s)||u(t-s)|\,d\mu(t)d\mu(s)\le\|k\|_1\|u\|_1$。所以卷积几乎处处定义，且可以对 $s,t$ 换序。先在 $s$ 上对权 $|k|$ 使用 Cauchy–Schwarz，再在 $t$ 上积分，由平移不变性得到

$$
\|Ku\|_2^2\le\|k\|_1
 \int_{\mathbb T}\int_{\mathbb T}|k(s)||u(t-s)|^2\,d\mu(s)d\mu(t)
=\|k\|_1^2\|u\|_2^2 .
$$

记 $e_n(t)=e^{int}$ 与 $\widehat u(n)=\int u(t)e^{-int}\,d\mu(t)$，其中 $n\in\mathbb Z$。由于 $e_n(t-s)=e_n(t)e^{-ins}$，有 $K e_n=\widehat k(n)e_n$。对一般 $u$，以相同指数作测试，交换积分并令 $r=t-s$，得到 $\widehat{Ku}(n)=\widehat k(n)\widehat u(n)$。以下使用的外部输入是 $e_n$ 构成 $L^2(\mathbb T)$ 的完备正交系，以及 Fourier 系数的 Parseval 等式。

## 1.2 有限个共振频率给出全部相容条件

令 $\mathcal R=\{n\in\mathbb Z:\widehat k(n)=1\}$。若 $n\in\mathcal R$，方程在频率 $n$ 上要求 $0\cdot\widehat u(n)=\widehat f(n)$。非共振频率则可用除法求系数，下一步要保证这样的系数还组成平方可和列。

**定理 1.1（周期卷积的相容条件与解族）。** 设 $k\in L^1$，则 $\mathcal R$ 有限，且

$$
\delta=\inf_{n\notin\mathcal R}|1-\widehat k(n)|>0 .
$$

方程 $u=f+Ku$ 在 $L^2$ 中有解，恰当 $\widehat f(n)=0$ 对每个 $n\in\mathcal R$ 成立。条件成立时，有唯一一个在共振频率上全部取零的解 $u_\perp$，其余系数及范数满足

$$
\widehat u_\perp(n)=\frac{\widehat f(n)}{1-\widehat k(n)}\quad(n\notin\mathcal R),\qquad
\|u_\perp\|_2\le\delta^{-1}\|f\|_2 .
$$

所有解由 $u_\perp$ 加上 $\mathcal R$ 上指数的任意线性组合得到。$u_\perp$ 在这些解中有最小 $L^2$ 范数。

**证明。** 截断 $k$ 的幅值，令 $k_m=k\mathbf1_{\{|k|\le m\}}$。它有界且在 $L^2$ 中，所以 Parseval 给出 $|\widehat{k_m}(n)|\to0$ 当 $|n|\to\infty$。又因 $|\widehat k(n)-\widehat{k_m}(n)|\le\|k-k_m\|_1$ 且右端随 $m$ 趋于零，可知 $\widehat k(n)\to0$。因而在充分远的频率上 $|1-\widehat k(n)|\ge1/2$。剩下非共振频率只有有限个，每个距离都为正，得到所述下界。

对每个频率，卷积公式给出 $(1-\widehat k(n))\widehat u(n)=\widehat f(n)$，这证明必要性。若条件成立，令共振项为零，其余取上式。由 $\delta>0$ 和 Parseval，这些系数平方可和，确定一个 $L^2$ 函数且有指定范数界。代回时方程两侧有相同 Fourier 系数，完备性保证它们在 $L^2$ 相等。齐次方程的所有非共振系数为零，因此其解正好是所给的有限维空间，与 $u_\perp$ 正交。范数平方相加，证明最小性。$\square$

若 $u_N$ 是将 $u_\perp$ 的系数截断到 $|n|\le N$ 得到的三角多项式，则同一计算给出

$$
\|u_\perp-u_N\|_2\le\delta^{-1}\left(\sum_{|n|>N}|\widehat f(n)|^2\right)^{1/2}.
$$

这把解的截断误差写成右端的 Fourier 尾与最小非零间距的乘积。

## 1.3 回到连续的周期解

当 $k\in L^2$ 时，对任意 $u\in L^2$ 可用 $\int k(t-r)u(r)\,d\mu(r)$ 定义 $Ku$ 的连续代表。确切地说，Cauchy–Schwarz 给出

$$
|Ku(t+h)-Ku(t)|\le\|k(\cdot+h)-k\|_2\|u\|_2.
$$

$L^2$ 平移范数连续，因为可用三角多项式在 $L^2$ 中逼近 $k$，而平移保持范数，且对三角多项式有一致连续性。若 $f$ 连续，由 $u=f+Ku$ 取得连续代表；用这个代表重新计算卷积并不会改变结果。因此定理 1.1 的相容条件也适用于连续解。若 $k,f$ 为实函数，正负频率上的系数共轭，$u_\perp$ 也为实函数。

例如 $k(t)=2\cos t$ 的共振频率是 $\pm1$。令 $f(t)=3+4\cos(2t)$，它在这两个频率的系数都为零，而在其他频率上 $K$ 都为零，故所有实解为 $3+4\cos(2t)+A\cos t+B\sin t$。若把 $f$ 换成 $\cos t$，频率 $1$ 已违反相容条件，因而没有 $L^2$ 解。

## 习题

<div data-mb-exercise="periodic-integral-01-01">

**1.1** 取常核 $k=2$、右端 $f(t)=1+\cos t$，求解。若改取 $k=1$，分别判断 $f(t)=1+\cos t$ 与 $f(t)=\cos t$ 的可解性，并在可解时写出所有实解。

</div>

<div data-mb-exercise="periodic-integral-01-02">

**1.2** 对核 $k(t)=2\cos(2t)$，判断 $f(t)=\sin t+\cos(2t)$ 是否相容。删去 $f$ 的共振项后，求最小 $L^2$ 范数的解以及全部实解。

</div>

<div data-mb-exercise="periodic-integral-01-03">

**1.3** 设 $k\ge0$ 连续且 $\int k\,d\mu=1$。证明 $\mathcal R=\{0\}$，并说明方程何时有唯一的零平均解。可以用模为一的复指数在正权开区间内不恒定这一点。

</div>

<div data-mb-exercise="periodic-integral-01-04">

**1.4** 已知 $f$ 满足相容条件。若 $v$ 是在所有共振频率上取零的近似解，定义残差 $r=f-(I-K)v$。证明 $\|u_\perp-v\|_2\le\delta^{-1}\|r\|_2$，并写出 $v=u_N$ 时的残差系数。

</div>

<div data-mb-exercise="periodic-integral-01-05">

**1.5** 令 $k_\varepsilon(t)=2(1-\varepsilon)\cos t$、$f(t)=\cos t$，其中 $0<\varepsilon<1$。求唯一解和其 $L^2$ 范数，再分析 $\varepsilon=0$ 时的相容条件。

</div>
