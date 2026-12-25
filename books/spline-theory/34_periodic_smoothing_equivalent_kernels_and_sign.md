# 第三十四章　把平滑增益变成空间中的核，为什么四阶平滑反而可能产生负值

第三十二、三十三章在周期网格加密时得到连续的频率增益 $(1+\rho|\omega|^{2q})^{-1}$，并讨论了它的迹与有效自由度。但频率乘子都在零和一之间，并不能说明空间中的平滑是非负的局部加权平均。本章从连续极限的变分问题出发，求出一阶和二阶导数惩罚对应的卷积核，特别构造二阶惩罚的负旁瓣。这将区分平方范数的收缩、正性保持和数据是否可能超出原取值范围。

## 34.1　连续周期平滑的变分问题

以周期 $L>0$ 的圆周 $\mathbb T_L=\mathbb R/L\mathbb Z$ 为定义域，使用 Lebesgue 长度测度。令 $q\ge1$ 为整数、$b>0$ 为平滑长度，给定实函数 $f\in L^2(\mathbb T_L)$，考虑
$$
 J(u)=\int_0^L |u-f|^2\,dx+
          b^{2q}\int_0^L |u^{(q)}|^2\,dx,\qquad u\in H^q(\mathbb T_L).
 \tag{34.1}
$$
此处使用周期 Sobolev 空间，导数按弱导数解释，不把某个固定的端点额外当作边界。采用 Fourier 约定
$$
 \omega_k=2\pi k/L,\quad
 \widehat f_k=L^{-1}\int_0^L f(x)e^{-i\omega_kx}\,dx,\quad
 g_b(\omega)=\frac1{1+(b\omega)^{2q}} .
$$

**定理 34.1（平滑算子与周期核）。** (34.1) 有唯一最小者 $u=T_b f$，它满足
$$
 \widehat u_k=g_b(\omega_k)\widehat f_k,\qquad
 T_bf(x)=\int_0^L K_{q,b,L}(x-y)f(y)\,dy,
 \quad
 K_{q,b,L}(x)=\frac1L\sum_{k\in\mathbb Z}g_b(\omega_k)e^{i\omega_kx}.
 \tag{34.2}
$$
核是实偶连续函数，$\int_0^L K_{q,b,L}=1$。算子保持平均，且 $\|T_bf\|_2\le\|f\|_2$。

**证明。** 由 Parseval 公式，泛函等于 $L$ 乘以各频率上的
$|\widehat u_k-\widehat f_k|^2+(b\omega_k)^{2q}|\widehat u_k|^2$ 之和。逐项配方给唯一最小值位置 $\widehat u_k=g_b(\omega_k)\widehat f_k$。由于 $(1+|\omega_k|^{2q})g_b(\omega_k)^2$ 一致有界，这组系数确实定义 $H^q$ 函数。实数据的系数共轭对称，乘以实偶增益后仍如此。增益在大 $|k|$ 时为 $O(|k|^{-2q})$，因此核的 Fourier 级数绝对一致收敛。将卷积逐项积分得相同 Fourier 系数，且其常数频率恰为 $\widehat f_0$，故卷积表示和核的积分成立。增益 $0<g_b\le1$ 再经 Parseval 给收缩性。$\square$

对实光滑数据，这一平滑也可以写成微分方程
$$
 u+(-1)^qb^{2q}u^{(2q)}=f
$$
的周期解。对一般 $f\in L^2$ 同样在弱意义下成立，并由乘子界得到 $u\in H^{2q}$。这里的 $b^{2q}$ 正是第三十二章中的 $\rho$，但本章讨论连续模型，不声称网格尺度与 $b$ 同阶时也能直接使用此核。

## 34.2　两个实线核的明确形状

用实线 Fourier 变换 $\mathcal F k(\omega)=\int_{\mathbb R}k(x)e^{-i\omega x}\,dx$。对 $q=1,2$ 定义
$$
 \begin{aligned}
 k_{1,b}(x)&=\frac{1}{2b}e^{-|x|/b},\\
 k_{2,b}(x)&=\frac{1}{2\sqrt2 b}e^{-|x|/(\sqrt2 b)}
 \left[
       \cos\frac{|x|}{\sqrt2 b}
       +\sin\frac{|x|}{\sqrt2 b}
 \right].
 \end{aligned}
 \tag{34.3}
$$

**定理 34.2（实线核与周期化）。** 两个核均在 $L^1(\mathbb R)$，且
$$
 \mathcal F k_{q,b}(\omega)=g_b(\omega),\qquad
 K_{q,b,L}(x)=\sum_{n\in\mathbb Z}k_{q,b}(x+nL),\qquad q=1,2 .
 \tag{34.4}
$$

**证明。** 两个显式函数均指数衰减、连续、偶对称。对 $q=1$，在 $x\ne0$ 时有 $k_{1,b}-b^2k_{1,b}''=0$；一阶导数在原点的右极限为 $-1/(2b^2)$，左极限为 $1/(2b^2)$，跳跃为 $-1/b^2$。故分布意义下 $k_{1,b}-b^2k_{1,b}''=\delta_0$。对 $q=2$，设 $t=x/(\sqrt2 b)>0$ 与 $F(t)=e^{-t}(\cos t+\sin t)$。直接求导得
$$
 F'=-2e^{-t}\sin t,\quad
 F''=2e^{-t}(\sin t-\cos t),\quad
 F'''=4e^{-t}\cos t,\quad F''''=-4F .
$$
因此 $x\ne0$ 时 $k_{2,b}+b^4k_{2,b}^{(4)}=0$。偶延拓在原点连续到二阶（一阶导数的极限为零）；三阶导数的跳跃为 $2\cdot4/(2\sqrt2 b\cdot(\sqrt2 b)^3)=1/b^4$。这给出 $k_{2,b}+b^4k_{2,b}^{(4)}=\delta_0$。对两条分布恒等式作 Fourier 变换，即得第一个 (34.4) 等式。

实线核在一切格移的求和在 $[0,L]$ 上绝对一致收敛，这是由指数衰减得到的几何级数界。其第 $k$ 个周期 Fourier 系数为
$$
 L^{-1}\int_0^L\sum_n k_{q,b}(x+nL)e^{-i\omega_kx}\,dx
 =L^{-1}\int_{\mathbb R} k_{q,b}(y)e^{-i\omega_ky}\,dy
 =L^{-1}g_b(\omega_k).
$$
这里的相位因 $\omega_k nL$ 为 $2\pi$ 整数倍而不变。由连续函数的 Fourier 系数唯一性，与 (34.2) 的核相同。$\square$

可特别在 $0\le x\le L$ 将一阶实线核的两组格移直接求和为
$$
 K_{1,b,L}(x)=
 \frac{e^{-x/b}+e^{-(L-x)/b}}{2b(1-e^{-L/b})}.
 \tag{34.5}
$$
它严格为正。若 $f$ 实且本质值落在 $[m,M]$ 内，则因 $K$ 非负且积分一，有 $m\le T_bf(x)\le M$。这是比 $L^2$ 收缩更强的一种逐点范围保持性质。

## 34.3　二阶惩罚的负瓣与尺度

虽然 $k_{2,b}$ 的 Fourier 变换处处正，但在 $x=\pi\sqrt2 b$ 有
$$
 k_{2,b}(\pi\sqrt2 b)=-\frac{e^{-\pi}}{2\sqrt2 b}<0.
$$
把它周期化，会不会所有负瓣都被其它周期的正值盖掉？这取决于 $b/L$。

**命题 34.3（窄核负瓣，宽核正性）。** 固定周期 $L$，当 $b/L$ 充分小时 $K_{2,b,L}$ 在某处严格为负。反过来，若
$$
 2\left(\frac{L}{2\pi b}\right)^4 \sum_{k=1}^\infty k^{-4}<1,
 \tag{34.6}
$$
则 $K_{2,b,L}$ 处处严格为正。

**证明。** 令 $x_b=\pi\sqrt2 b$，充分小的 $b$ 使 $x_b<L/2$。对任意非零整数 $n$，有 $|x_b+nL|\ge|n|L-L/2$。根据 (34.3)，
$$
 \left|b\sum_{n\ne0}k_{2,b}(x_b+nL)\right|
 \le C\sum_{n\ne0}e^{-(|n|-1/2)L/(\sqrt2b)}\longrightarrow0 .
$$
于是 $bK_{2,b,L}(x_b)\to -e^{-\pi}/(2\sqrt2)$，证明第一结论。另一方面由 (34.2) 和三角不等式，
$$
 K_{2,b,L}(x)\ge \frac1L\left(1-
             2\sum_{k=1}^\infty \frac1{1+(2\pi b k/L)^4}\right)
 \ge\frac1L\left(1-2(L/(2\pi b))^4\sum_{k=1}^\infty k^{-4}\right).
$$
在 (34.6) 的充分条件下下界严格正。$\square$

若周期核在 $x_b$ 为负，连续性给出邻域上的严格负值。取光滑非负、非零的周期测试函数 $f$，支撑在 $x_b-y$ 仍属于该邻域的一小段 $y$ 上，则 $T_bf(x_b)<0$。所以对窄的四阶平滑算子，即使输入非负且光滑，也不必输出非负。这种过冲并不是说明平滑不稳定（它仍是 $L^2$ 收缩）；而是说明四阶核不是简单概率平均。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　单个频率的最优解。** 取 $L=2\pi,q=2,b=1/2$，给 $f(x)=3+2\cos (2x)+\sin(4x)$，求最小者的显式式子。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　核的总质量。** 直接对 (34.3) 的两个实线核积分，得到总质量一；不借助 Fourier 变换。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　该怎样定位负瓣。** 确定 $k_{2,b}(x)$ 在 $x>0$ 的第一个负值区间，并求 $x=\pi\sqrt2 b$ 处与 $k_{2,b}(0)$ 的比值。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　一条无需计算级数的宽核界。** 使用 $\sum_{k\ge1}k^{-4}\le1+\int_1^\infty s^{-4}ds$，证明 $b\ge L/\pi$ 时周期四阶核严格正，并给出统一正下界。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　为什么没有非负核的最大值保证。** 假设实连续周期核 $K$ 积分为一，且 $K$ 在某处严格负。构造满足 $0\le f\le1$ 的光滑周期函数，使 $K*f$ 某处严格负。再通过一个互补函数给出输出大于一的例子。

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
