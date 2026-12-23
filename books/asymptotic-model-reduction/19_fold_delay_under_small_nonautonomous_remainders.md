# 第十九章　扫过折叠时，哪些小余项不会挪走首项延迟

上一章把有限阈值的读数展开到比主延迟更小的一个量级。实际需要分辨两种扰动：一项独立于状态的缓慢偏置可以和整体扫过时间的平移夹在一起；一项依赖于状态的局部余项，则只在内层有界区间表现为小扰动。后者不能直接在极点处取极限，本章在有限负阈值上接一段单调下降估计，保证首项仍由同一个 Airy 零点决定。

## 19.1 加性误差可以由两次平移夹住

取
$$
\varepsilon x'(t)=-t-x(t)^2+r_\varepsilon(t),\qquad
|r_\varepsilon(t)|\le b_\varepsilon\le\min(a/4,T/2) .
$$
其中 $a>0$ 固定，误差连续，在固定时间区间 $[-a,T]$（$T>0$）上有此界。初值 $c_1\sqrt a\le x(-a)\le c_2\sqrt a$ 与[第十八章](18_dynamic_fold_finite_entry_and_threshold_asymptotics.md)相同；固定阈值 $-D$，$D>0$。仍记 $s_*$ 为二次原型的无量纲极点。

**定理 19.1（加性偏置的延迟夹逼）。** 存在只依赖于固定的 $a,D,c_1,c_2,T$ 的正数 $C,c_0$，使 $\varepsilon$ 充分小时有首次达到阈值的时间 $t_D$，且
$$
\left|t_D-\left(\varepsilon^{2/3}s_*-\varepsilon/D\right)\right|
\le b_\varepsilon+C\left(\frac{\varepsilon^{5/3}}{D^3}
                      +\varepsilon^{2/3}e^{-c_0/\varepsilon}\right).
$$
特别地，若 $b_\varepsilon=o(\varepsilon^{2/3})$，主延迟系数不变；想在该误差框架下无偏地保留 $-\varepsilon/D$ 修正，足以要求 $b_\varepsilon=o(\varepsilon)$。

**证明。** 用同一初值解两个方程，将右端的 $r_\varepsilon$ 固定成 $-b_\varepsilon$ 与 $+b_\varepsilon$，分别记为 $x_-,x_+$。对差值相减，例如 $z=x_+-x$ 满足
$$
\varepsilon z'=-(x_++x)z+(b_\varepsilon-r_\varepsilon),\qquad z(-a)=0 .
$$
积分因子公式给 $z\ge0$；同样得到 $x_-\le x$，直到比较的两解之一的存在区间结束。令 $\mathcal T_-,\mathcal T_+$ 为这两个比较解各自的首次阈值时间。$x_-$ 低，不能晚于实际解先到达阈值；$x_+$ 高，实际解不能晚于它。后一条若要检查延拓，可假设到 $\mathcal T_+$ 前仍没到阈值，则 $x>-D$；同时用 $\varepsilon x'\le a+b_\varepsilon-x^2$ 给常数上屏障，于是解有界并可延拓至 $\mathcal T_+$，在那里比较式强制 $x\le-D$。同理排除较早时的上向爆发。故 $\mathcal T_-\le t_D\le\mathcal T_+$。

在负偏置方程把时间换成 $t+b_\varepsilon$，在正偏置换成 $t-b_\varepsilon$，两者都成为原来的无偏二次原型。相应起点仍在过去，启动深度是 $a-b_\varepsilon$ 或 $a+b_\varepsilon$，处在 $[3a/4,5a/4]$ 内；初值与其平方根的比保有正的统一上下界。由定理 18.2 的证明，初值误差估计与极点 Taylor 系数可在这些参数内统一，取 $c_0=4(3a/4)^{3/2}/3$ 即可。再把阈值日期移回原时间，两个结果分别是无偏主式减、加 $b_\varepsilon$，附带同量级的误差项。取夹逼即得结论。

这个界不以扰动振荡很快为理由让它抵消；若只有一致幅度信息，常数偏置就可达到这一级平移，因此不能在一般情况下把 $b_\varepsilon$ 自动改成更高的阶。

## 19.2 余项依赖状态时，极点前再走一段有限路

令 $r(t,x,\varepsilon)$ 在固定的零邻域连续，且对 $x$ 局部 Lipschitz（每个 $\varepsilon$ 固定），并满足
$$
|r(t,x,\varepsilon)|\le C\bigl(|x|^3+|t||x|+t^2+\varepsilon\bigr).
$$
考虑原型附近的方程 $\varepsilon x'=-t-x^2+r(t,x,\varepsilon)$。沿用 $X_*$ 记二次原型的远过去所选轨迹。

**定理 19.2（局部高阶余项保留主延迟）。** 固定 $L>0$，从 $t=-L\varepsilon^{2/3}$ 开始，假设
$$
\varepsilon^{-1/3}x(-L\varepsilon^{2/3})\longrightarrow X_*(-L).
$$
给定充分小的、与 $\varepsilon$ 无关的阈值 $D>0$，令 $t_D$ 为从这个初始时刻起首次到达 $x=-D$ 的时刻。则 $t_D/\varepsilon^{2/3}\to s_*$。该起点条件描述的是已经进入临界内层的轨迹；它不由局部余项界单独保证。

**证明。** 重标 $t=\varepsilon^{2/3}s,\ x=\varepsilon^{1/3}X$。在任意固定有界的 $(s,X)$ 盒子上，缩放后的余项 $\varepsilon^{-2/3}r$ 一致趋零：四项的 $\varepsilon$ 次数分别为 $1/3,1/3,2/3,1/3$。在 $[-L,s_*-\delta]$ 上，取一个比原轨迹的模上界大一的盒子。两方程的主项之差 $-(X+X_*)(X-X_*)$ 在盒中有统一线性界，故对差值积分并用 Grönwall 不等式，得到在首次出盒之前差值一致趋零。小 $\varepsilon$ 时这反过来排除了在所给区间提前出盒，所以整个固定区间都收敛。于是那里 $x=O(\varepsilon^{1/3})$，不可能到达固定负阈值，对任意 $\delta>0$ 得到延迟比的下极限至少为 $s_*$。

上极限的证明不直接在极点观察发散。取一个大而固定的 $M$，找 $s_M\in(0,s_*)$ 使 $X_*(s_M)=-2M$；第九章的单调性和发散说明它存在且 $s_M\to s_*$。由已经证明的紧区间收敛，在 $t_M=\varepsilon^{2/3}s_M$ 有 $x(t_M)\le -M\varepsilon^{1/3}$。若此前已经越过 $-D$ 上界已得，否则考察 $t\in[t_M,t_M+2\varepsilon^{2/3}/M]$、$-D\le x\le-M\varepsilon^{1/3}$ 的条带。此处 $t\ge0$，且 $|t|\le T_0\varepsilon^{2/3}$ 对某个固定 $T_0$。先选 $D$ 够小使 $C|x|^3\le x^2/8$，再令 $\varepsilon$ 小，其余三项分别被 $x^2$ 乘上
$$
\frac{CT_0\varepsilon^{1/3}}M,\qquad
\frac{CT_0^2\varepsilon^{2/3}}{M^2},\qquad
\frac{C\varepsilon^{1/3}}{M^2},
$$
总共可使 $|r|\le x^2/2$。于是 $\varepsilon x'\le-x^2/2$。设 $Y=-x$，$1/Y$ 以至少 $1/(2\varepsilon)$ 的速度下降；在 $2\varepsilon^{2/3}/M$ 内就不能继续停在条带而不穿过 $Y=D$。方程在该条带的有界子区间可延拓，且单调性禁止从上界返回，故确实达到阈值。由此上极限至多 $s_M+2/M$，再让 $M\to\infty$ 得 $s_*$。这个论证只确定首项，不将上一章精确原型的 $\varepsilon/D$ 修正原样搬到含余项方程。

## 习题

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 取 $r_\varepsilon(t)=c\varepsilon^{2/3}$，$c$ 为实常数。用精确时间平移求 $t_D/\varepsilon^{2/3}$ 的极限。它说明仅有 $O(\varepsilon^{2/3})$ 的扰动界有何局限？

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 若 $r_\varepsilon(t)=\varepsilon\cos(t/\varepsilon^2)$，用定理 19.1 求阈值时刻误差量级。该定理本身能否证明振荡使误差变成 $o(\varepsilon)$？

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 在定理 19.2 中取 $r=\gamma x^3$ 且 $\gamma$ 固定，写出缩放后的微分方程。给一个直接使有限下降条带上 $|\gamma x^3|\le x^2/2$ 的阈值条件，并说明原型主延迟的结论。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 取 $r=0$，在内层固定的 $s=-L$ 处令 $X(-L)=X_*(-L)+\eta$，其中 $L>1$ 充分大、$\eta$ 为固定小非零数。用第十八章的系数公式说明此时不能把 $t_D/\varepsilon^{2/3}$ 的极限一概称为 $s_*$。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 在定理 19.2 的下降阶段，若恰从 $x=-M\varepsilon^{1/3}$ 出发，利用 $1/(-x)$ 达到 $1/D$ 的条件，将耗时上界写得更精确一些。为什么它仍不足以证明一般余项下的阈值第一修正必为 $-\varepsilon/D$？

</div>

[本章习题解答](SOLUTIONS.md#第十九章)
