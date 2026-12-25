# 第四十二章　用折线逼近布朗运动，普通微分方程会选中哪个随机方程

一条布朗轨迹不可微，但在相邻测量点之间连成直线，就可以像普通外力那样代入微分方程。当测量越来越密，光滑分段的解会不会恰好趋于把外力换成 Itô 积分的解？即使是单个噪声方向，也要先说明漂移如何读。本章用一次变量变换证明最容易看清修正项的一维情形。

## 42.1　改用一个坐标，让外力只负责平移

取确定初值 $x_0$、固定时段 $[0,T]$，设 $b$ 一阶、$\sigma$ 二阶连续可微，函数和相应的各阶导均有界，并且 $0<c\le\sigma(x)\le C<\infty$。给定从零出发、分段可微的驱动 $w$，讨论普通方程
$$
\dot X^w_t=b(X^w_t)+\sigma(X^w_t)\dot w_t,\qquad X^w_0=x_0.
$$
令
$$
F(x)=\int_{x_0}^x\frac{du}{\sigma(u)},\qquad \Phi=F^{-1},
\qquad g(y)=\frac{b(\Phi(y))}{\sigma(\Phi(y))}.
$$
由 $F'(x)\ge1/C$，$F$ 严格递增且值域为整条实线。又 $\Phi'(y)=\sigma(\Phi(y))$，$\Phi$ 为 $C$-Lipschitz。计算 $g'$ 可知它有界：$g'(y)=b'(\Phi(y))-(b\sigma'/\sigma)(\Phi(y))$。因此 $g$ 全局 Lipschitz。按普通链式法则，$Y^w=F(X^w)$ 满足
$$
Y^w_t=w_t+\int_0^t g(Y^w_s)\,ds .
\tag{42.1}
$$
这里已用 $F(x_0)=0$；即使只给一条连续的 $w$，也能用积分方程唯一解出 $Y^w$。例如令 $Z=Y^w-w$，得到连续时间系数且对 $Z$ 全局 Lipschitz 的常微分方程。由 Grönwall 不等式，两条驱动 $w,\widetilde w$ 给出
$$
\sup_{s\le T}|Y^w_s-Y^{\widetilde w}_s|
\le e^{L_gT}\sup_{s\le T}|w_s-\widetilde w_s|.
\tag{42.2}
$$

## 42.2　折线的极限与 Itô 漂移相差半个修正

**定理 42.1（标量 Wong–Zakai 修正的一个全局情形）。** 假设如上。设 $W$ 是标准布朗运动，$W^\pi$ 是确定性划分 $\pi$ 上连起布朗端点的折线。若最大网格间隔趋零，则 $X^{W^\pi}$ 几乎必然在 $[0,T]$ 一致收敛到 $X=\Phi(Y^W)$。该极限满足 Itô 方程
$$
dX_t=\left[b(X_t)+\tfrac12\sigma(X_t)\sigma'(X_t)\right]dt+\sigma(X_t)\,dW_t .
\tag{42.3}
$$
若用 Stratonovich 记号 $dX=b(X)\,dt+\sigma(X)\circ dW$，则 $b$ 是原普通微分方程的漂移。

**证明。** 布朗运动连续样本路径在有限时段一致连续，故 $W^\pi\to W$ 一致；由 (42.2) 和 $\Phi$ 的 Lipschitz 性得 $X^{W^\pi}$ 的一致收敛。极限的变换变量满足 $dY^W=g(Y^W)dt+dW$，由非预见性的积分方程可见它适应于布朗过滤。对 $\Phi(Y^W)$ 用 Itô 公式，$\Phi'=\sigma\circ\Phi$、$\Phi''=(\sigma'\sigma)\circ\Phi$，给 (42.3)。Stratonovich 积分在这里按
$$
\int_0^t \sigma(X_s)\circ dW_s
=\int_0^t \sigma(X_s)\,dW_s+\tfrac12[\sigma(X),W]_t
$$
来读；由连续半鞅的链式协变差 $[\sigma(X),W]_t=\int_0^t \sigma'(X_s)\sigma(X_s)\,ds$，两个写法一致。∎

各段的折线可用到段尾才知道的布朗值，因此不能把近似过程在段内当作适应的 Itô 积分来套等距公式。这里对每条折线只解普通方程，适应性是极限的另一个性质。该证明还表明，在这组一维假设下，只要分段可微的驱动一致趋于同一布朗路径，极限就相同；下一章将给出二维不具有这种稳定性的具体原因。

## 42.3　两个可以手算的差异

先直接考察 $\int_0^T W\,dW$ 的两种有限和。任一确定性网格上，
$$
\begin{aligned}
\sum_i W_{t_i}\Delta W_i
&=\tfrac12\left(W_T^2-\sum_i(\Delta W_i)^2\right),\\
\sum_i\tfrac12(W_{t_i}+W_{t_{i+1}})\Delta W_i&=\tfrac12 W_T^2 .
\end{aligned}
$$
折线的普通积分是第二式，第一式在细网格上依概率趋于 $(W_T^2-T)/2$，因为划分增量平方和趋于 $T$。二者所差的不是一项随着网格缩小就自然消失的误差，而是 $T/2$。

再看 $\dot X=X\dot w,\ X_0=x_0>0$。这里 $\sigma(x)=x$ 不满足上一节的全线有界假设，但对任何有限时段可直接求解：$X^w=x_0e^w$。于是折线极限为 $x_0e^{W_t}$，它的 Itô 漂移是 $X_t/2$；零漂移 Itô 模型 $d\widehat X=\widehat X\,dW$ 的解则是 $x_0e^{W_t-t/2}$。两个模型在原来普通方程里写法相近，但给出的平均量不同。

## 习题

<div data-mb-exercise="ch42-ex01">

用 (42.2) 给出两条驱动相差不超过 $\epsilon$ 时，两个原坐标解在 $[0,T]$ 上的统一误差上界。若 $b=0$，界中的 $e^{L_gT}$ 可换成什么？

</div>

<div data-mb-exercise="ch42-ex02">

取 $b=0,\sigma(x)=2+\sin x$。写出折线极限的 Itô 方程及在 $x=0$ 时的漂移，说明为何原来的普通微分方程没有漂移仍不够判断极限的 Itô 漂移。

</div>

<div data-mb-exercise="ch42-ex03">

对 $x_0e^{W_t}$ 与 $x_0e^{W_t-t/2}$ 求期望，核对哪一个对应零 Itô 漂移。若 $t>0$，两种初值相同的解的期望是否一样？

</div>

<div data-mb-exercise="ch42-ex04">

对任意确定性划分证明 $\sum_i(\Delta W_i)^2$ 的方差至多为 $2T|\pi|$。据此核对本章两种有限和之差的极限。

</div>

<div data-mb-exercise="ch42-ex05">

在定理 42.1 的条件下，$f$ 为三阶连续可微且各阶导有界。分别写出 $f(X)$ 的 Itô 与 Stratonovich 表达式中 $dt$ 的系数。它们之差如何由扩散系数给出？

</div>
