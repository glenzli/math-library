# 第三百零七章 Euler–Maruyama：均方矩与强收敛半阶

之前的时间推进研究确定性微分方程，单步扰动主要来自右端随时间变化和有限精度实现。在随机微分方程中，布朗运动一个时间步的增量典型尺度却是步长的平方根；即使漂移和扩散系数都十分光滑，也不能照搬确定性 Euler 的一阶截断误差结论。本章给出 Euler–Maruyama 的均方矩界、连续插值的误差分解以及固定时间的强收敛证明，并用一个可精确计算均方误差的随机振幅模型说明半阶上界一般无法提高。

## 307.1 Itô 方程及同一噪声下的时间近似

在带滤过的概率空间上，设 $W_t$ 为相对于该滤过的标准一维布朗运动，考虑标量 Itô 方程

$$
\mathrm dX_t=f(X_t)\,\mathrm dt+g(X_t)\,\mathrm dW_t,\qquad X_0\in L^2.
$$

初值对初始信息可测，布朗未来增量与过去信息独立。假设 $f,g:\mathbb R\to\mathbb R$ 全局 Lipschitz，并具共同线性增长界

$$
|f(x)|^2+|g(x)|^2\le K(1+|x|^2).
$$

全局 Lipschitz 本身即保证存在某个有限的 $K$。以下使用标准 Itô 解存在唯一性结论：在这些条件下有唯一适应连续解，其固定有限区间二阶矩有界，并满足积分方程。若条件局部成立而非全局，则通常还要用停时与矩估计等论证控制离开局部区域的事件。

令 $t_n=nh$，$h=T/N\le1$，$\Delta W_n=W_{t_{n+1}}-W_{t_n}$。把漂移和扩散系数都冻结在数值左端状态 $Y_n$，定义

$$
\boxed{Y_{n+1}=Y_n+hf(Y_n)+g(Y_n)\Delta W_n.}
$$

在确切计算强误差时，我们必须令真实解与数值解使用同一个布朗运动（同一个初值和同一组增量）；此时称为耦合的路径近似。实际生成增量可以逐步使用独立的 $N(0,h)$ 随机变量，此处证明则直接将它们看成上述布朗增量。若分别为真解和数值解生成独立噪声，仅比较各自实现的终点差，其均方误差一般不反映离散格式的强收敛性质。

## 307.2 条件矩与稳定的二阶矩界

对过去信息 $\mathcal F_{t_n}$ 条件化，增量满足

$$
\mathbb E[\Delta W_n\mid\mathcal F_{t_n}]=0,\qquad
\mathbb E[(\Delta W_n)^2\mid\mathcal F_{t_n}]=h.
$$

所以 Euler–Maruyama 一步的条件二阶矩精确等于

$$
\mathbb E[Y_{n+1}^2\mid\mathcal F_{t_n}]
=Y_n^2+2hY_nf(Y_n)+h^2 f(Y_n)^2+hg(Y_n)^2.
$$

使用 $2ab\le a^2+b^2$、$h\le1$ 和增长界，得到

$$
\begin{aligned}
\mathbb E[Y_{n+1}^2\mid\mathcal F_{t_n}]
&\le(1+h)Y_n^2+2Kh(1+Y_n^2)\\
&=(1+(1+2K)h)Y_n^2+2Kh.
\end{aligned}
$$

将两端加1再取期望，利用 $1+(1+2K)h\ge1+2Kh$，可得

$$
1+\mathbb E|Y_n|^2
\le (1+(1+2K)h)^n(1+\mathbb E|Y_0|^2)
\le e^{(1+2K)T}(1+\mathbb E|Y_0|^2).
$$

记最后一项为 $M_T$。这一界对给定终止时间范围内所有符合条件的步长一致，并确保下面的随机积分都具有所需的可积性。注意布朗增量虽然几乎处处有限，却没有确定的有限上界，不能用逐路径的固定增量上界代替条件方差估计。

## 307.3 连续插值与强误差分解

定义分段常数过程 $\bar Y_s=Y_n$（$t_n\le s<t_{n+1}$），以及连续插值

$$
\widehat Y_t=Y_0+\int_0^t f(\bar Y_s)\,\mathrm ds+
\int_0^t g(\bar Y_s)\,\mathrm dW_s.
$$

在网格点 $\widehat Y_{t_n}=Y_n$。在步内 $t=t_n+\tau$（$0\le\tau<h$）有

$$
\widehat Y_t-Y_n=\tau f(Y_n)+g(Y_n)(W_t-W_{t_n}),
$$

通过条件二阶矩而非逐路径的三角估计，得到

$$
\mathbb E|\widehat Y_t-\bar Y_t|^2
=\tau^2\mathbb E|f(Y_n)|^2+\tau\mathbb E|g(Y_n)|^2
\le hKM_T.
$$

现在设 $Y_0=X_0$，并取 $L$ 使两个系数都满足 $|f(x)-f(y)|\le L|x-y|$ 和 $|g(x)-g(y)|\le L|x-y|$。令 $E(t)=\mathbb E|X_t-\widehat Y_t|^2$。相减两个积分方程，应用 $(a+b)^2\le2a^2+2b^2$，对普通积分用 Cauchy–Schwarz，对随机积分用 Itô 等距：

$$
E(t)\le 2(T+1)L^2\int_0^t\mathbb E|X_s-\bar Y_s|^2\,\mathrm ds.
$$

再将 $X_s-\bar Y_s=(X_s-\widehat Y_s)+(\widehat Y_s-\bar Y_s)$ 分解，得到

$$
E(t)\le c\int_0^t E(s)\,\mathrm ds+cTKM_T h,\qquad
c=4(T+1)L^2.
$$

由积分型 Grönwall 不等式，

$$
\boxed{\sup_{0\le t\le T}E(t)\le cTKM_T e^{cT} h.}
$$

特别地，在终点网格，均方根误差 $(\mathbb E|X_T-Y_N|^2)^{1/2}=O(h^{1/2})$。这里的上确界位于期望之外；本章没有证明 $\mathbb E[\sup_t|X_t-\widehat Y_t|^2]$ 的相同界，后者需要利用随机积分的极大不等式等额外工具。这项区别对事件穿越、首达时等路径泛函的近似尤其重要。

## 307.4 精确均方误差和半阶的实际边界

考虑无漂移的几何布朗运动 $\mathrm dX_t=\sigma X_t\,\mathrm dW_t$，初值 $X_0=x_0\ne0$ 为确定常数。由 Itô 公式可核对

$$
X_T=x_0\exp(\sigma W_T-\sigma^2T/2),
\qquad
Y_N=x_0\prod_{n=0}^{N-1}(1+\sigma\Delta W_n).
$$

利用独立增量与正态矩母函数，真解和数值解的二阶矩分别为

$$
\mathbb E X_T^2=x_0^2e^{\sigma^2T},\qquad
\mathbb E Y_N^2=x_0^2(1+\sigma^2h)^N.
$$

更关键的是，由 $\Delta W_n\sim N(0,h)$，

$$
\mathbb E[e^{\sigma\Delta W_n-\sigma^2h/2}(1+\sigma\Delta W_n)]
=1+\sigma^2h.
$$

因为各步共用同一增量，$\mathbb E[X_TY_N]=x_0^2(1+\sigma^2h)^N$。因此准确均方误差为

$$
\boxed{\mathbb E|X_T-Y_N|^2
=x_0^2[e^{\sigma^2T}-(1+\sigma^2h)^N].}
$$

固定 $T=Nh$ 且 $\sigma\ne0$，将对数展开 $\log(1+\sigma^2h)=\sigma^2h-\sigma^4h^2/2+O(h^3)$，便得

$$
\mathbb E|X_T-Y_N|^2=x_0^2e^{\sigma^2T}
\frac{\sigma^4 T}{2}h+O(h^2).
$$

一次非零误差首项证明了半阶均方根误差的真实存在，而不仅是上界分析不够紧。另一方面 $\mathbb E X_T=\mathbb E Y_N=x_0$，故对于只关心线性期望的观测，两者在任意步长下已完全一致。弱期望误差与强耦合误差应分别讨论；单个观测量的期望准确，并不能用来认证整个随机状态的强近似精度。

## 习题

<div data-mb-exercise="ch307-ex01">

设 $Y_n=y$ 为给定状态，$f(y)=2y$、$g(y)=3$、$h=0.1$。求 Euler–Maruyama 下一步的条件期望、条件方差和条件二阶矩，取 $y=2$ 给出具体数字。

</div>

<div data-mb-exercise="ch307-ex02">

对于 $f(x)=-x$、$g(x)=2x$、$Y_0=1$，写出 Euler–Maruyama 二阶矩的准确递推及闭式。固定 $h>0$ 时说明二阶矩是否可能随步数增长。

</div>

<div data-mb-exercise="ch307-ex03">

设 $f,g$ 的平方增长界常数 $K=2$、$T=1$、$\mathbb E|Y_0|^2=1$。由本章求 $M_T$，并在 $h=0.01$ 时给出连续插值与分段常数过程的均方距离上界。

</div>

<div data-mb-exercise="ch307-ex04">

无漂移几何布朗运动取 $x_0=1$、$\sigma=1$、$T=1$。计算 $h=1$ 与 $h=1/2$ 的精确均方误差及其平方根，说明误差的比较必须使用共用噪声的交叉矩。

</div>

<div data-mb-exercise="ch307-ex05">

对简单方程 $\mathrm dX_t=\mathrm dW_t$、$X_0=0$，Euler–Maruyama 在网格时刻与真实解完全相同。若却独立模拟另一个布朗运动 $\widetilde W_t$ 作为数值噪声，求 $\mathbb E|W_T-\widetilde W_T|^2$，并解释对此差值作步长收敛拟合会产生何种误判。

</div>

[本章习题解答](SOLUTIONS.md#第三百零七章)
