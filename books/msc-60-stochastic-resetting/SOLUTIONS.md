# 习题解答

## 第一章　最近一次重置决定粒子的位置

<div data-mb-solution="reset-01-01-answer" data-mb-for="reset-01-01">

**解 1.1。** 由年龄的尾概率及 $0\le A_t\le t$，有
$$
\mathbb E A_t=\int_0^t\mathbb P(A_t>u)\,\mathrm du=\int_0^t e^{-ru}\,\mathrm du=\frac{1-e^{-rt}}r.
$$
当 $x=x_0$，给定重置时钟之后，位置的均值总为 $x_0$，方差为 $\sigma^2 A_t$。因此全方差公式给出 $\operatorname{Var}(X_t)=\sigma^2(1-e^{-rt})/r$，随 $t\to\infty$ 趋于稳态方差 $\sigma^2/r$。

</div>

<div data-mb-solution="reset-01-02-answer" data-mb-for="reset-01-02">

**解 1.2。** 在整个时钟给定后，位置的均值为 $x_0+(x-x_0)\mathbf1_{\{N_t=0\}}$，条件方差仍为 $\sigma^2 A_t$。设 $p_t=e^{-rt}$，于是
$$
\begin{aligned}
\mathbb E X_t&=x_0+p_t(x-x_0),\\
\operatorname{Var}(X_t)&=\frac{\sigma^2(1-p_t)}r+(x-x_0)^2p_t(1-p_t).
\end{aligned}
$$
最后一项是条件均值的方差，来自两类路径的出发位置不同。已经至少重置过一次的路径从 $x_0$ 起算，没有重置的路径仍从 $x$ 起算。取 $x=x_0$ 就回到练习 1.1。

</div>

<div data-mb-solution="reset-01-03-answer" data-mb-for="reset-01-03">

**解 1.3。** 给定指数年龄 $E$，中心位置的方差为 $\sigma^2 E$。标准正态 $G$ 满足 $\mathbb E G^4=3$，可由密度导数 $\phi'(g)=-g\phi(g)$ 分部积分得到 $\mathbb E G^4=3\mathbb E G^2$。因此条件四阶矩为 $3\sigma^4 E^2$。又由尾积分，$\mathbb E E^2=2\int_0^\infty u e^{-ru}\,\mathrm du=2/r^2$，故中心四阶矩为 $6\sigma^4/r^2$。除以稳态方差平方 $\sigma^4/r^2$ 得 $6$。同方差高斯分布的这个比值是 $3$。

</div>

<div data-mb-solution="reset-01-04-answer" data-mb-for="reset-01-04">

**解 1.4。** 取 $q=\sqrt{2r}/\sigma$，对双边指数密度的两条尾分别积分，得 $\mathbb P(|X-x_0|\ge a)=e^{-qa}$。

若关掉重置时钟，从任意与布朗运动独立的初始律出发，过时间 $t>0$ 会把这个律与 $N(0,\sigma^2t)$ 卷积。若有稳态且其特征函数为 $H$，就有 $H(\lambda)=H(\lambda)e^{-\sigma^2t\lambda^2/2}$。每个非零 $\lambda$ 都使右侧的指数因子严格小于 $1$，故 $H(\lambda)=0$。但 $H(0)=1$，且概率特征函数在零处由控制收敛连续，矛盾。

</div>

<div data-mb-solution="reset-01-05-answer" data-mb-for="reset-01-05">

**解 1.5。** 设 $G$ 是标准正态。对 $f(x+\sigma\sqrt t\,G)$ 展开到二阶，期望中的线性项消失。把余项写成二阶导数的积分形式，除以 $t$ 后，$f''$ 相对于 $f''(x)$ 的误差逐点趋零，并被常数乘 $G^2$ 支配。因此
$$
\frac{P_t f(x)-f(x)}t\longrightarrow\frac{\sigma^2}{2}f''(x).
$$
由式（1.1），减去 $f(x)$ 并除以 $t$ 后，未重置项的极限为 $\sigma^2 f''(x)/2-rf(x)$。积分项除以 $t$ 后趋于 $r f(x_0)$，因为 $P_u f(x_0)\to f(x_0)$，且 $r e^{-ru}$ 在零处连续。合并得生成元值 $\sigma^2 f''(x)/2+r(f(x_0)-f(x))$。

</div>

## 第二章　途中重置会怎样改变首达时间

<div data-mb-solution="reset-02-01-answer" data-mb-for="reset-02-01">

**解 2.1。** 此时 $\varphi(u)=e^{-ub}$，代入式（2.1）得
$$
\mathbb E e^{-sT_r}=\frac{(r+s)e^{-(r+s)b}}{s+r e^{-(r+s)b}}.
$$
每次成功的那一轮总要耗时 $b$。若此前至少有一次失败，还要加上严格为正的指数期限。所以 $T_r=b$ 当且仅当第一轮成功，概率为 $e^{-rb}$。平均为 $(e^{rb}-1)/r$，因 $e^{rb}>1+rb$，它严格大于无重置时的 $b$。

</div>

<div data-mb-solution="reset-02-02-answer" data-mb-for="reset-02-02">

**解 2.2。** 指数完成时间有 $\varphi(u)=\rho/(\rho+u)$。代入式（2.1），分母通分后的分子为 $s(\rho+r+s)+r\rho=(s+r)(s+\rho)$，所以所得变换为 $\rho/(s+\rho)$。

也可预先生成整条独立 Poisson 重置时钟，给定截至 $t$ 的重置时刻。这些时刻把 $[0,t]$ 分成有限个长度为 $b_j$ 的区间，包含最后一段尚未结束的尝试。因每次尝试的完成时间独立，存活到 $t$ 的条件概率为 $\prod_j e^{-\rho b_j}=e^{-\rho t}$。它与该时窗里的重置时刻无关，求无条件概率后仍相同。因此 $T_r$ 与没有重置时的完成时间服从同一个指数分布。

</div>

<div data-mb-solution="reset-02-03-answer" data-mb-for="reset-02-03">

**解 2.3。** 用命题 2.1 中的 $c(s),d(s)$。恰有 $j$ 轮失败的事件，对联合期望的贡献是 $v^j d(s)^j c(s)$。于是
$$
\mathbb E[v^F e^{-sT_r}]=\frac{c(s)}{1-vd(s)}
=\frac{\varphi(r+s)}{1-vr(1-\varphi(r+s))/(r+s)}.
$$
在 $s=0$ 时，令 $p=\varphi(r)$，得到几何失败次数的生成函数 $p/(1-v(1-p))$。例如用尾和 $\sum_{j\ge1}\mathbb P(F\ge j)=\sum_{j\ge1}(1-p)^j$，得 $\mathbb EF=(1-p)/p$。所给布朗参数下 $p=1/2$，故平均失败次数为 $1$。

</div>

<div data-mb-solution="reset-02-04-answer" data-mb-for="reset-02-04">

**解 2.4。** 令 $p=\varphi(r)>0$，第 $j$ 轮有指数期限 $J_j$。第 $j$ 轮被实际用到的事件独立于 $J_j$，其概率为 $(1-p)^{j-1}$。将第 $j$ 轮的实际耗时在未到达该轮时记为零，其 $L^2$ 范数至多为 $\sqrt{\mathbb E J_j^2}(1-p)^{(j-1)/2}=\sqrt2(1-p)^{(j-1)/2}/r$。这些范数可求和，因此总耗时的有限部分和的二阶矩有统一上界。部分和非负且单调增加到 $T_r$，所以 $\mathbb E T_r^2<\infty$。

现在由二阶矩及余项界 $0\le e^{-w}-1+w\le w^2/2$（$w\ge0$），可在期望内展开至二阶。写 $G(s)=\mathbb E e^{-sT_r}$，则 $(1-G(s))/s=\mathbb E T_r-(s/2)\mathbb E T_r^2+o(s)$。同时由式（2.1），这个表达式还等于 $(1-\varphi(r+s))/(s+r\varphi(r+s))$。由于 $u$ 在 $r$ 的正邻域中时 $T e^{-uT}$ 有统一上界，$\varphi$ 可求导。对后一个比值在 $s=0$ 处求导并比较一次项，得到
$$
\mathbb E T_r^2=\frac{2(1-p+r\varphi'(r))}{r^2p^2}.
$$
在给定布朗例中，$p=1/2$ 且 $r\varphi'(r)=-p\log2/2$。因此二阶矩为 $(4-2\log2)/r^2$，减去平均的平方 $1/r^2$，得到方差 $(3-2\log2)/r^2$。

</div>

<div data-mb-solution="reset-02-05-answer" data-mb-for="reset-02-05">

**解 2.5。** 首轮的目标距离为 $y-x$。首轮期限前成功的概率为 $\varphi_x(r)$，首轮平均耗时为 $(1-\varphi_x(r))/r$。若首轮失败，就在重置点开始独立的新过程，其平均耗时为 $(1-\varphi_{x_0}(r))/(r\varphi_{x_0}(r))$。相加得
$$
\mathbb E T_{r,x}=\frac{1-\varphi_x(r)}r+(1-\varphi_x(r))\frac{1-\varphi_{x_0}(r)}{r\varphi_{x_0}(r)}
=\frac{1-\varphi_x(r)}{r\varphi_{x_0}(r)}.
$$
当 $x\uparrow y$，分母固定且正，分子单调降至零，因此平均耗时也降至零。取 $x=x_0$ 可恢复式（2.1）的均值公式。

</div>
