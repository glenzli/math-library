# 第十一章　为什么方格在谱带中间会堆起一个峰

上一章给每个波数坐标配了一个频率。现在把很大的周期方格上的模式逐个计数，问某个很薄的频带能占多少。带底附近，只在原点一小片波数区域找到低频；带中间却有鞍点，绕开它时一个方向频率上升，另一个方向下降。同一水平线会从附近穿过得格外久。本章不用专门的椭圆积分公式，直接把两个方向的概率密度卷起来，读出中点的对数奇性。

## 11.1　有限模式数的极限是一个二维波数面积

本章取 $a=b=\kappa>0$，以平方频率 $\lambda=\omega^2$ 计谱：
$$
\lambda(q)=4\kappa\big(\sin^2(q_1/2)+\sin^2(q_2/2)\big),
\qquad 0\le \lambda\le8\kappa .
\tag{11.1}
$$
若在大周期方格上按重数选一个模式，$q$ 在矩形均匀格点中等概率。让两方向节点数都趋于无穷，归一累积计数趋于在 $[-\pi,\pi]^2$ 取均匀波数时的累积分布。

**命题 11.1（格点计数的面积极限）。** 对任意实数 $\lambda_0$，
$$
\lim_{N_1,N_2\to\infty}\frac{\#\{q\text{ 在周期格上}:\lambda(q)\le\lambda_0\}}{N_1N_2}
=\frac{1}{(2\pi)^2}\big|\{q\in[-\pi,\pi]^2:\lambda(q)\le\lambda_0\}\big|.
\tag{11.2}
$$

**证明。** 对固定 $q_1$，$\lambda(q)=\lambda_0$ 给 $\sin^2(q_2/2)$ 等于一个固定实数，故有效解最多有限个（端点按周期识别不影响面积）。由 Fubini，整个等值集面积为零。子水平集指示的可能不连续点只在等值集和矩形边界上，因而可作 Riemann 积分；均匀波数格点和恰是它的 Riemann 和，给 (11.2)。证毕。

## 11.2　把两个方向各自换成一份反正弦密度

若 $Q_i$ 在 $[-\pi,\pi]$ 独立均匀，令 $U_i=\sin^2(Q_i/2)$ 与 $S=U_1+U_2$，则 $\lambda=4\kappa S$。对 $0\le u\le1$，
$$
\Pr(U_i\le u)=\frac{2}{\pi}\arcsin\sqrt u,\qquad
f_U(u)=\frac1{\pi\sqrt{u(1-u)}}\quad(0<u<1).
$$
第一式是对 $\{|Q_i|\le2\arcsin\sqrt u\}$ 直接量长度，微分得到第二式。独立性的卷积给 $S$ 的密度
$$
g(s)=\frac1{\pi^2}
\int_{\max(0,s-1)}^{\min(1,s)}
\frac{du}{\sqrt{u(1-u)(s-u)(1-s+u)}},
\qquad 0<s<2 .
\tag{11.3}
$$
两个反正弦分布各自关于 $1/2$ 对称，所以 $g(s)=g(2-s)$。这让一侧的估计能同时用到另一侧。

## 11.3　两个端点各贡献一个对数

**定理 11.2（带中对数奇性）。** 当 $s\to1$ 且 $s\ne1$，
$$
g(s)=\frac{2}{\pi^2}\log\frac1{|1-s|}+O(1).
\tag{11.4}
$$
因此平方频率 $\lambda$ 的密度在 $\lambda\to4\kappa$ 时满足
$$
\rho_\lambda(\lambda)=\frac1{2\pi^2\kappa}
\log\frac{4\kappa}{|\lambda-4\kappa|}+O(1).
\tag{11.5}
$$

**证明。** 由对称性只需令 $s=1-\delta$、$\delta\downarrow0$。此时 (11.3) 的积分域为 $[0,s]$，被积函数对 $u\leftrightarrow s-u$ 不变。取不随 $\delta$ 变的小常数 $c>0$，中段 $[c,s-c]$ 上四个因子都远离零，积分一致有界。靠左的 $0<u<c$ 上，
$$
[(1-u)(s-u)]^{-1/2}=1+O(u+\delta),
$$
故把原被积函数换成 $(u(u+\delta))^{-1/2}$ 只会产生均匀有界的积分误差：差的绝对值至多常数乘 $\sqrt{(u+\delta)/u}\le1+\sqrt{\delta/u}$。主积分为
$$
\int_0^c\frac{du}{\sqrt{u(u+\delta)}}=
2\operatorname{arsinh}\sqrt{c/\delta}=\log(1/\delta)+O(1).
$$
右端给相同贡献，乘回 $1/\pi^2$ 得 (11.4)。再用 $\lambda=4\kappa s$ 的密度换元（乘 $1/(4\kappa)$）即得 (11.5)。证毕。

与中点不同，令 $s\downarrow0$ 后在式 (11.3) 取 $u=st$，得到 $g(s)\to1/\pi$：其极限积分是 $\pi^{-2}\int_0^1[t(1-t)]^{-1/2}dt=1/\pi$，可以用 $s<1/2$ 时的倍常数作支配函数。高峰不是每个带边的普遍形状，而来自带中鞍点。周期晶体中这类密度奇性的经典来源见 [van Hove 的原论文](https://doi.org/10.1103/PhysRev.89.1189)。

**例 11.3（密度变大不是出现一个点质量）。** $\int_0^\epsilon\log(1/t)\,dt=\epsilon\log(1/\epsilon)+\epsilon$ 随 $\epsilon\downarrow0$ 趋零。所以中点附近单位宽度的模式数会显著增大，缩到单一点时所占比例仍为零。有限格里又可能有许多个不同标签恰好同频；要区分它们的计数与极限分布是否含原子。

## 习题

<div data-mb-exercise="ch11-ex01">

**11.1** 计算一个方向的 $U=\sin^2(Q/2)$ 不超过 $1/4$ 的概率。

</div>

<div data-mb-exercise="ch11-ex02">

**11.2** 求平方频率 $\lambda$ 的均值与方差。可用 $\sin^2(Q/2)=(1-\cos Q)/2$。

</div>

<div data-mb-exercise="ch11-ex03">

**11.3** 由 $g(s)\to1/\pi$ 求平方频率密度在带底的极限，再求角频率 $\omega$ 的密度当 $\omega\downarrow0$ 的首项。

</div>

<div data-mb-exercise="ch11-ex04">

**11.4** 利用 (11.4) 求 $\Pr(|S-1|<\epsilon)$ 的主项。为什么它既集中又不是点质量？

</div>

<div data-mb-exercise="ch11-ex05">

**11.5** 在 $N\times N$ 方格且 $N$ 为偶数时，恰好平方频率 $4\kappa$ 的模式有多少个？求它们所占比例的极限。

</div>

[习题解答](SOLUTIONS.md#第十一章)
