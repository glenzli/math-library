# 第一百零五章 Airy 迟后 Duhamel 的双导数平滑与三次预解核

上一章得到齐次 Airy 传播的固定点时间平滑。对非齐次方程，迟后 Duhamel 积分只累积过去的输入；直接取时间全卷积再使用齐次估计，并不能无条件把全积分替换成迟后积分。本章从带阻尼的迟后预解出发，计算三次根控制的空间卷积核，直接得到包含两个空间导数的非齐次平滑上界。

## 105.1 齐次平滑的对偶

令 $T_xf(t)=\partial_x V(t)f(x)$，上一章给 $\|T_xf\|_2=\|f\|_2/\sqrt3$。因而对时空光滑紧支撑 $F$，由 Fubini、对偶与 Minkowski，
$$
\left\|\int_{\mathbb R}V(-s)\partial_xF(\cdot,s)\,ds\right\|_2
\le\frac1{\sqrt3}\int_{\mathbb R}\|F(x,\cdot)\|_{L^2_s}dx.
$$
说明：与测试 $f$ 的 $L^2_x$ 内积配对，使用 $V(s)^*=V(-s)$ 及 $\partial_x^*=-\partial_x$，配对绝对值至多 $\int\|F(x,\cdot)\|_2\|T_xf\|_2 dx$，再对单位 $f$ 取上确界。若对时间积分限制到任意区间，可直接用 $F$ 乘该区间指示函数，或由时间紧支撑逼近得到相同界。

将全时间对偶积分再送入齐次估计，可以控制全时间传播型积分
$$
x\mapsto\partial_x^2\int_\mathbb R V(t-s)F(\cdot,s)\,ds
$$
的 $L_x^\infty L_t^2$ 范数，常数 $1/3$。然而 $\int_{s<t}$ 中上限随输出时间变化，不能在这个论证中直接对每个 $t$ 使用同一初值再断言其时间平方积分；以下通过解析的迟后核解决这一点。

## 105.2 带阻尼的时间 Fourier 乘子

令 $F$ 光滑、紧支撑于时间并在空间 Schwartz，且各 Schwartz 半范数对时间有统一界。对 $\epsilon>0$ 定义
$$
w_\epsilon(x,t)=\int_{-\infty}^t e^{-\epsilon(t-s)}V(t-s)F(\cdot,s)(x)\,ds .
$$
采用空间、时间各自一维酉 Fourier 变换；记双变换为 $\widetilde F(\xi,\tau)$。对空间 Fourier 后的每个频率，迟后时间核为 $\mathbf1_{r>0}e^{-\epsilon r+i r\xi^3}$，其普通（非单位化）时间 Fourier 积分为 $(\epsilon+i(\tau-\xi^3))^{-1}$。因卷积定理（在单位化规范中卷积常数恰抵消），有
$$
\widetilde{\partial_x^2 w_\epsilon}(\xi,\tau)
=\frac{-\xi^2}{\epsilon+i(\tau-\xi^3)}\widetilde F(\xi,\tau).
$$
对每个 $\epsilon>0$，时间核可积，且空间 Schwartz 函数的二阶导数在相应范数内可积分，故先对测试函数或平方可积的变换定义操作，应用 Fubini 和 Fourier 卷积定理即可验证此式。

将频率 $\tau$ 固定，设 $a=\tau-i\epsilon$，则乘子为
$$
-\frac{i\xi^2}{\xi^3-a}=-\frac{i}{3}\sum_{j=1}^3\frac1{\xi-r_j},
$$
其中 $r_j$ 是 $r^3=a$ 的三个不同复根。部分分式来自 $\xi^3-a=\prod_j(\xi-r_j)$ 的对数微分。因为 $a$ 位于下半平面，三根恰一个在上半平面、两个在下半平面：取 $\arg a\in(-\pi,0)$，三个角分别为 $\arg a/3,\arg a/3+2\pi/3,\arg a/3+4\pi/3$。它们都不落在实轴。这一符号直接来自迟后阻尼项，若换成超前积分，半平面位置也会反转。

## 105.3 一侧指数核与统一空间估计

对非实数 $r$，定义
$$
k_r(x)=
\begin{cases}
i\,\mathbf1_{\{x>0\}}e^{irx}, & \operatorname{Im}r>0,\\
-i\,\mathbf1_{\{x<0\}}e^{irx}, & \operatorname{Im}r<0 .
\end{cases}
$$
指数在相应半轴衰减，所以 $k_r\in L^1\cap L^\infty$。普通 Fourier 积分直接计算为
$$
\int_\mathbb R k_r(x)e^{-ix\xi}dx=\frac1{\xi-r}.
$$
例如上半平面时左侧是 $i\int_0^\infty e^{i(r-\xi)x}dx=1/(\xi-r)$；下半平面的积分在负半轴同样成立。因此在空间卷积中，固定 $\tau$ 的双导数迟后乘子对应核
$$
K_{\tau,\epsilon}(x)=
\frac13\mathbf1_{\{x>0\}}\sum_{\operatorname{Im}r_j>0}e^{ir_jx}
-\frac13\mathbf1_{\{x<0\}}\sum_{\operatorname{Im}r_j<0}e^{ir_jx}.
$$
在正半轴仅一根贡献，负半轴两根贡献，每项指数绝对值至多一，所以
$$
\|K_{\tau,\epsilon}\|_\infty\le2/3
$$
统一于所有实 $\tau$、所有 $\epsilon>0$。核在零点的取值不影响卷积；单根虽有依赖 $\epsilon,\tau$ 的 $L^1$ 范数，但上述一致估计只用 $L^\infty$ 范数。

令 $\widehat F_t(x,\tau)$ 为仅在时间上作酉 Fourier 变换，则
$$
\mathcal F_t(\partial_x^2w_\epsilon)(x,\tau)
=\int_\mathbb R K_{\tau,\epsilon}(x-y)\widehat F_t(y,\tau)dy .
$$
这是空间 Fourier 卷积定理与上一节乘子的对应。利用逐个 $\tau$ 的核界，
$$
|\mathcal F_t(\partial_x^2w_\epsilon)(x,\tau)|
\le\tfrac23\int_\mathbb R|\widehat F_t(y,\tau)|dy .
$$
对时间频率作 Minkowski，再由时间 Plancherel 得
$$
\boxed{\sup_x\|\partial_x^2w_\epsilon(x,\cdot)\|_2
\le\tfrac23\int_\mathbb R\|F(y,\cdot)\|_2dy .}
$$
精确的混合范数次序在这里是先时间 $L^2$、后空间 $L^1$ 或一致范数；它不等价于将时空积分次序任意交换。这里给出的是一个显式统一上界，不必声称它对所有 $F$ 是最佳常数。

## 105.4 去阻尼与迟后估计

对固定 $x,t$ 及上述光滑 $F$，由于时间紧支撑，$\partial_x^2V(t-s)F(s)(x)$ 在积分区间有统一可积的支配量（可用 $\int|\xi^2\widehat F(\xi,s)|d\xi$）。故支配收敛给
$$
\partial_x^2w_\epsilon(x,t)\to
\partial_x^2\int_{-\infty}^t V(t-s)F(\cdot,s)(x)ds .
$$
对每个 $x$，用 Fatou 取时间平方积分，并使用上节与 $x$ 无关的界，得到
$$
\boxed{
\left\|\partial_x^2\int_{-\infty}^t V(t-s)F(\cdot,s)ds\right\|_{L_x^\infty L_t^2}
\le\tfrac23\|F\|_{L_x^1 L_t^2}.
}
$$
光滑紧支撑函数在 $L_x^1(L_t^2)$ 稠密（先截断并用简单函数逼近，再以光滑函数逼近），而 $L_x^\infty(L_t^2)$ 完备。故该算子在这些混合范数间有唯一的有界线性延拓。这一延拓给一般输入的弱意义双导数输出，不需要每点的普通 Duhamel 积分或双导数存在。

若只需时间区间 $[0,T]$ 上的迟后 Duhamel，先将输入在该区间外延拓为零，即可使用整线估计；光滑输入可通过截断近似验证区间内的输出为 $\int_0^t V(t-s)F(s)ds$。界的常数不依赖 $T$。

## 105.5 非齐次演化的两类控制

例如零初值受迫 Airy 方程
$$
\partial_t u+\partial_x^3u=\partial_xF,\qquad
u(t)=\int_0^t V(t-s)\partial_xF(s)ds .
$$
对每个 $t\in[0,T]$，由酉性和第一节的对偶估计作用于限制在 $[0,t]$ 的 $F$，
$$
\|u(t)\|_2\le\frac1{\sqrt3}\|F\|_{L_x^1L_t^2([0,T])}.
$$
而取一个空间导数，应用前节迟后估计得到
$$
\|\partial_x u\|_{L_x^\infty L_t^2([0,T])}\le\tfrac23\|F\|_{L_x^1L_t^2([0,T])}.
$$
故同一受迫输入既控制所有时刻的平方积分能量，又控制固定位置的导数时间平方积分。加入初值 $u(0)=f\in L^2$ 后，齐次项分别贡献 $\|f\|_2$、$\|f\|_2/\sqrt3$。这些结论从不同机制得到：一致能量使用齐次平滑的对偶，全时间局部导数使用迟后预解核，不能把二者混为一个形式运算。

## 习题

<div data-mb-exercise="ch105-ex01">

证明齐次 Airy 平滑的对偶估计，并推出全时间传播型双导数积分的上界。解释这为何不能直接代替迟后积分。

</div>
<div data-mb-exercise="ch105-ex02">

从带阻尼 Duhamel 定义推导时空 Fourier 乘子，并求三次根的上下半平面数目。

</div>
<div data-mb-exercise="ch105-ex03">

用一侧指数的普通 Fourier 积分验证预解核，推导核的 $2/3$ 一致上界及带阻尼混合范数估计。

</div>
<div data-mb-exercise="ch105-ex04">

证明如何用支配收敛和 Fatou 去除阻尼，随后给一般混合范数输入的延拓。

</div>
<div data-mb-exercise="ch105-ex05">

对受迫 Airy 方程 $\partial_tu+\partial_x^3u=\partial_xF$，给出初值存在时一致能量与局部时间平滑的明确上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百零五章)
