# 第十七章　比较一堆高斯坐标的最大值，为什么还要避开门槛

同时监测许多方向时，最终往往只关心最大的读数是否超过同一条警戒线。用样本估出的协方差和真值不完全一样；只要两者接近，是否就能放心照搬最大值的概率？直接对「有没有越线」求导做不到，因为它在门槛处突然跳变。先把最大值和门槛各磨平一点，可以用协方差插值衡量误差；再检查有多少高斯最大值被夹在门槛附近，才能把磨平结果换回真实概率。本章先在各边际为标准正态时证明这个窄窗概率界，再把两种误差平衡成一个只依赖协方差最大逐项误差和维数对数的判据。

## 最大值落入一条窄带的概率

令 $Z\in\mathbb R^p$ 为中心高斯向量，每个坐标方差均为一，不要求独立，记 $M_Z=\max_j Z_j$、$\ell=\log(p\vee2)$。以 $\Phi,\phi$ 表示标准正态分布函数与密度。反集中不是说最大值没有集中趋势，而是定量限制它在任意一个很窄的窗口中最多能放多少质量。

**引理 17.1（边际方差相等的反集中）。** 存在数值常数 $C$，使任意 $d>0$ 有
$$
\sup_t P(t<M_Z\le t+d)\le C d\sqrt\ell.
\tag{17.1}
$$

**证明。** 先设协方差满秩。将正态联合密度积分到所有坐标不超过 $x$ 的矩形后，对共同上端点求导：每一项固定一个坐标在 $x$，对其余坐标在 $(-\infty,x]$ 积分。因此 $M_Z$ 的密度为 $\phi(x)G(x)$，其中
$$
G(x)=\sum_j P(Z_k-\rho_{jk}Z_j\le (1-\rho_{jk})x\text{ for all }k\ne j),
\qquad \rho_{jk}=\mathbb E[Z_jZ_k].
$$
每一项是给定 $Z_j=x$ 后的条件概率，因为高斯残差向量 $Z_k-\rho_{jk}Z_j$ 与 $Z_j$ 独立。所有 $1-\rho_{jk}\ge0$，故 $G$ 不减且 $G\le p$。另一方面，$\int_x^\infty\phi(u)G(u)\,du\ge G(x)(1-\Phi(x))$ 而左侧不超过一。因此密度不超过 $\min\{p\phi(x),\phi(x)/(1-\Phi(x))\}$。当 $x\le0$，第二项有绝对常数上界；当 $x\ge0$，在 $[x,x+(1+x)^{-1}]$ 上积分给 $1-\Phi(x)\ge e^{-3/2}\phi(x)/(1+x)$。若 $0\le x\le\sqrt{2\log(p\vee2)}$，密度至多 $C\sqrt\ell$；若再大，用第一项也有常数界。密度积分给 (17.1)。奇异情形把 $Z$ 替换为 $(Z+\sqrt\eta\,W)/\sqrt{1+\eta}$，其中 $W$ 是独立的标准高斯向量。新向量满秩且各边际方差仍一，最大值几乎必然收敛到原值；而原最大值没有原子，因为 $\{M_Z=x\}\subset\bigcup_j\{Z_j=x\}$。于是区间概率也收敛，保留同一界。

## 两层磨平各付出什么代价

取
$$
F_\beta(x)=\beta^{-1}\log\sum_j e^{\beta x_j},\qquad
\omega_j(x)=\frac{e^{\beta x_j}}{\sum_i e^{\beta x_i}},\quad\beta>0 .
$$
设 $m(x)=\max_j x_j$，则 $m(x)\le F_\beta(x)\le m(x)+\log(p)/\beta$，只需把最大指数项从和中提出来。对 $r$ 阶导数，$\|D^rF(x)\|_1$ 表示对所有 $r$ 个下标的导数绝对值求和，而不是只取其中最大元素。

**引理 17.2（平滑最大值的坐标导数）。** $\|DF_\beta\|_1=1$、$\|D^2F_\beta\|_1\le2\beta$、$\|D^3F_\beta\|_1\le6\beta^2$，全部上界对任何点、任何维数成立。

**证明。** 一阶导数为 $\omega_j$，总和一。二阶由 $\partial_i\omega_j=\beta(\omega_j\mathbf1\{i=j\}-\omega_i\omega_j)$，两项各自的绝对和为 $\beta$。再对 $k$ 求一阶导，除掉 $\beta^2$ 后三阶项为
$$
\omega_j\mathbf1\{i=j=k\}-\omega_j\omega_k\mathbf1\{i=j\}
-\omega_j\omega_i\mathbf1\{j=k\}-\omega_j\omega_i\mathbf1\{i=k\}
+2\omega_i\omega_j\omega_k.
$$
前四项分别绝对求和得一，最后一项得二。

取一个三次连续可导、非增的函数 $g$，在 $u\le0$ 为一、$u\ge1$ 为零；例如在 $(0,1)$ 用 $g(u)=1-140\int_0^u v^3(1-v)^3\,dv$。设 $\beta=\ell/\epsilon$，$H_{t,\epsilon}(x)=g((F_\beta(x)-t-\epsilon)/\epsilon)$。于是
$$
\mathbf1\{m(x)\le t\}\le H_{t,\epsilon}(x)\le\mathbf1\{m(x)\le t+2\epsilon\},\qquad
\sup_x\|D^2H_{t,\epsilon}(x)\|_1\le C\ell/\epsilon^2.
\tag{17.2}
$$
由链式法则，上界逐项用 $|g''|\|DF_\beta\|_1^2/\epsilon^2$ 和 $|g'|\|D^2F_\beta\|_1/\epsilon$，再用引理 17.2。同理，
$$
\sup_x\|D^3H_{t,\epsilon}(x)\|_1\le C\ell^2/\epsilon^3,
\tag{17.3}
$$
其中混合项有三种，分别用一阶导与二阶导的绝对和之积控制。这些界中的 $C$ 与门槛 $t$ 无关。

## 让协方差慢慢变过去

**定理 17.3（最大值的协方差比较）。** 对两个中心高斯向量 $X,Z$，假设 $Z$ 的边际方差全为一，$X$ 可奇异或不等方差。令 $\Delta=\max_{i,j}|\operatorname{Cov}(X_i,X_j)-\operatorname{Cov}(Z_i,Z_j)|$。则
$$
\sup_t|P(M_X\le t)-P(M_Z\le t)|\le \min(1,C\Delta^{1/3}\ell^{2/3}).
\tag{17.4}
$$

**证明。** 取相互独立的这两个向量，令 $W_v=\sqrt v\,X+\sqrt{1-v}\,Z$，$0<v<1$。对有界导数的 $H=H_{t,\epsilon}$ 求期望的导数。用高斯分部积分 $\mathbb E[X_i f(X)]=\sum_j\operatorname{Cov}(X_i,X_j)\mathbb E[\partial_j f(X)]$，在 $\partial_iH(W_v)$ 中的链式因子 $\sqrt v$ 抵消求导时的 $1/\sqrt v$；另一项类似。分部积分本身可把高斯向量写成矩阵乘标准高斯向量，再在每个独立坐标上积分，所以允许奇异。由此
$$
\frac d{dv}\mathbb EH(W_v)
 =\frac12\sum_{i,j}\bigl[\operatorname{Cov}(X_i,X_j)-\operatorname{Cov}(Z_i,Z_j)\bigr]
      \mathbb E[\partial_{ij}H(W_v)] .
$$
导数的绝对值至多 $C\Delta\ell/\epsilon^2$，积分得两边平滑期望差。由 (17.2) 的门槛夹逼，一边用 $H_{t,\epsilon}$，另一边用 $H_{t-2\epsilon,\epsilon}$，只需在参考向量 $Z$ 上加不超过 $2\epsilon$ 宽的区间误差。引理 17.1 给总界 $C(\Delta\ell/\epsilon^2+\epsilon\sqrt\ell)$。对 $\Delta>0$ 取 $\epsilon=\Delta^{1/3}\ell^{1/6}$，得 (17.4)；$\Delta=0$ 时高斯联合律相同。

本章的协方差插值不会自己产生高斯性；[下一章的逐项替换](18_growing_dimension_maximum_and_multiplier_calibration.md) 会先把独立观测的和换成协方差相同的高斯，再用本章处理估计协方差所带来的误差。

## 习题

<div data-mb-exercise="ch17-ex01">

对 $p=2$ 且 $x_1=x_2$，求 $F_\beta(x)-m(x)$、梯度和 Hessian，再算 Hessian 的坐标绝对和。一般 $p$ 维的最大值近似间距，能否对所有输入去掉 $\log(p)$？

</div>

<div data-mb-exercise="ch17-ex02">

若全部 $p$ 个标准高斯坐标相互独立，导出最大值的精确密度，核对其中的 $G(x)$ 单调及在 $x=0$ 的值。再说明所有坐标完全相同时，最大值的密度为何不是这个答案。

</div>

<div data-mb-exercise="ch17-ex03">

设 $Z_1=W,Z_2=-W$，$W$ 为标准正态。直接求最大值落在 $(0,d]$ 的概率及 $d\downarrow0$ 的一阶项，比较单个标准正态落在 $(0,d]$ 的概率。这是否与引理 17.1 的奇异情形冲突？

</div>

<div data-mb-exercise="ch17-ex04">

若 $\Delta=n^{-1/2}$、$\log p\asymp n^a$（$a>0$），计算 (17.4) 的阶与可由该界推出收敛的 $a$ 范围；说明超过这一范围时「这个界不趋零」与「真实分布不接近」的区别。

</div>

<div data-mb-exercise="ch17-ex05">

只给定对所有 $t$ 的平滑期望差至多 $D$，并假设参考最大值在任一长度 $2\epsilon$ 的窗内质量至多 $A$。不用重新做插值，只凭 (17.2) 对任意 $t$ 推出 $|P(M_X\le t)-P(M_Z\le t)|\le D+A$，要写出两边分别使用哪个门槛。

</div>

## 延伸阅读

[Victor Chernozhukov、Denis Chetverikov 和 Kengo Kato, *Comparison and anti-concentration bounds for maxima of Gaussian random vectors*](https://arxiv.org/abs/1301.4807) 发展了高斯最大值的协方差比较与反集中；本章证明的是其中一个等边际方差的可直接计算路线。
