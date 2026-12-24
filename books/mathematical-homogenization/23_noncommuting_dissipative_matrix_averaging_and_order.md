# 第二十三章　时间切换的算子不交换，平均方程还能可靠描述慢演化吗

上一章的时间依赖热方程有一组共同的 Fourier 模态。在这种情形，经过完整快周期，积累的衰减指数和平均导率完全一样。但是有限维的扩散或耗散系统常有不同时刻的不同特征方向；先通过一个耗散矩阵、再通过另一个，与相反顺序一般不相等。不能继续把每个时刻的矩阵直接放进同一个指数积分。本章说明，若矩阵始终自伴非负且有界，虽然单周期的顺序效应真实存在，快周期的尺度仍提供一个可量化的平均误差。

## 23.1 有限维耗散演化

设 $H(r)$ 为周期一的可测 Hermitian $n\times n$ 矩阵，几乎处处满足
$$
 0\le\mu I\preceq H(r)\preceq MI,
$$
其中 $M<\infty$、$\mu\ge0$。记周期平均 $\bar H=\int_0^1H(r)dr$，以及零均值振荡的原函数
$$
 Q(r)=\int_0^r(H(a)-\bar H)da,\qquad D=\sup_{r\in[0,1]}\|Q(r)\|_{\rm op}.
$$
该原函数周期为一。给定 $x_0\in\mathbb C^n$，比较
$$
 \begin{aligned}
 x_\varepsilon'(t)&=-H(t/\varepsilon)x_\varepsilon(t),\
 \bar x'(t)&=-\bar H\bar x(t),\
 x_\varepsilon(0)&=\bar x(0)=x_0 .
 \end{aligned}
 \tag{23.1}
$$
对有界可测矩阵，可由积分方程的 Picard 迭代构造唯一绝对连续解：在长度 $T$ 的区间上，逐次差的上界由指数级数中的 $(MT)^k/k!$ 控制，保证一致收敛；对两个解的差重复积分估计也得到唯一性。写 $U_\varepsilon(t,s)$ 为从 $s$ 到 $t$ 的（$0\le s\le t$）线性演化矩阵。

**引理 23.1（耗散压缩与起始时间导数）。** 对上述演化，有
$$
 \|U_\varepsilon(t,s)\|_{\rm op}\le e^{-\mu(t-s)},\qquad
 \partial_s U_\varepsilon(t,s)=U_\varepsilon(t,s)H(s/\varepsilon)
 \tag{23.2}
$$
第二式关于 $s$ 几乎处处成立。平均演化 $e^{-\bar Ht}$ 也具有压缩界 $e^{-\mu t}$。

**证明。** 从任意起始时间 $s$ 的解 $x(t)$ 出发，
$$
 \frac{d}{dt}\|x(t)\|^2=-2x(t)^*H(t/\varepsilon)x(t)\le-2\mu\|x(t)\|^2 .
$$
乘指数积分因子得到所需范数估计。平均矩阵仍满足相同上下界，所以同理适用。为求起始时间导数，令 $F(t)=U_\varepsilon(t,0)$，这是列向量分别解同一方程的绝对连续矩阵。它在有限时间可逆，因为有界系数的初值问题也能从终点向前反解；建立反向积分方程用同样的收敛估计。由传播合成关系 $U_\varepsilon(t,s)=F(t)F(s)^{-1}$。在求导存在的时刻对逆矩阵求导，利用 $F'(s)=-H(s/\varepsilon)F(s)$，便得到 $\partial_s U_\varepsilon(t,s)=U_\varepsilon(t,s)H(s/\varepsilon)$。在紧时间区间上逆矩阵亦绝对连续，例如逆矩阵范数连续有界后，可由两点的逆差公式继承绝对连续性。

## 23.2 用有限周期原函数消去大振荡

直接估计 (23.1) 两个系数的差通常只能得到 $O(t)$，因为 $H(t/\varepsilon)-\bar H$ 在快时间中的幅值没有变小。正确的小量是它的时间原函数 $Q_\varepsilon(s)=\varepsilon Q(s/\varepsilon)$，其导数为 $H(s/\varepsilon)-\bar H$，且范数最多为 $D\varepsilon$。

**定理 23.2（非交换耗散矩阵的平均误差）。** 对所有 $t\ge0$，
$$
 \|x_\varepsilon(t)-\bar x(t)\|
 \le D\varepsilon(1+2Mt)e^{-\mu t}\|x_0\|.
 \tag{23.3}
$$
特别地任意有限时间区间上误差为 $O(\varepsilon)$；若 $\mu>0$，在所有非负时间上还有统一界
$$
 \sup_{t\ge0}\|x_\varepsilon(t)-\bar x(t)\|
 \le D\varepsilon\left(1+\frac{2M}{\mathrm e\mu}\right)\|x_0\|.
 \tag{23.4}
$$

**证明。** 两解之差满足初值零的非齐次问题，变参数公式给
$$
 x_\varepsilon(t)-\bar x(t)
 =-\int_0^t U_\varepsilon(t,s)(H(s/\varepsilon)-\bar H)\bar x(s)ds .
$$
对乘积 $U_\varepsilon(t,s)Q_\varepsilon(s)\bar x(s)$ 关于 $s$ 求导。由引理23.1 及平均方程，注意矩阵次序不能交换，积分中的积分因子满足
$$
 \begin{aligned}
 &U_\varepsilon(t,s)Q_\varepsilon'(s)\bar x(s)\\
 &=\frac{d}{ds}[U_\varepsilon(t,s)Q_\varepsilon(s)\bar x(s)]\\
 &\quad-U_\varepsilon(t,s)H(s/\varepsilon)Q_\varepsilon(s)\bar x(s)
 +U_\varepsilon(t,s)Q_\varepsilon(s)\bar H\bar x(s).
 \end{aligned}
$$
各因子在有限区间绝对连续或有界可测，故乘法求导及分部积分合法。端点 $s=0$ 的原函数为零，$s=t$ 时演化矩阵是恒等，端点项范数至多 $D\varepsilon e^{-\mu t}\|x_0\|$。余下两项分别使用
$$
 \|U_\varepsilon(t,s)\|\le e^{-\mu(t-s)},\quad
 \|H(s/\varepsilon)\|,\|\bar H\|\le M,\quad
 \|Q_\varepsilon(s)\|\le D\varepsilon,\quad
 \|\bar x(s)\|\le e^{-\mu s}\|x_0\|
$$
得到总积分上界 $2MtD\varepsilon e^{-\mu t}\|x_0\|$。合并即 (23.3)。当 $\mu>0$，利用 $e^{-\mu t}\le1$ 和 $t e^{-\mu t}\le1/(\mathrm e\mu)$ 得 (23.4)。

该估计不依赖各时刻的特征基是否一致，也不要求矩阵之间交换。当 $t$ 正好位于整周期末时，边界项 $Q_\varepsilon(t)$ 消失，但那两个保持原矩阵顺序的积分项通常不消失。下面直接算一个最小例子。

## 23.3 单周期中的顺序差

设一个快周期前半段使用 $H_1$，后半段使用 $H_2$，且两矩阵都是 Hermitian 非负矩阵。令半周期长度 $h=\varepsilon/2$，则单周期精确演化为 $U=e^{-hH_2}e^{-hH_1}$，平均方程单周期演化为 $V=e^{-h(H_1+H_2)}$。

**命题 23.3（单周期首个非交换项）。** 当 $h\to0$ 而 $H_1,H_2$ 固定时，在算子范数下
$$
 U-V=\tfrac12 h^2(H_2H_1-H_1H_2)+O(h^3).
 \tag{23.5}
$$

**证明。** 矩阵指数的幂级数在算子范数下绝对收敛，截到二阶后剩余范数由 $\sum_{k\ge3}|h|^k\|H_j\|^k/k!$ 控制，为 $O(h^3)$。逐项相乘得到
$$
 U=I-h(H_1+H_2)+h^2(\tfrac12H_1^2+\tfrac12H_2^2+H_2H_1)+O(h^3).
$$
而 $V$ 的二阶项是 $h^2(H_1+H_2)^2/2$，其混合部分为 $h^2(H_1H_2+H_2H_1)/2$。相减得 (23.5)。若二矩阵交换，指数乘法可以由二项展开直接合并，单周期精确相同；非交换时首个差异确实可能出现在二阶。

**例 23.4（两个正交投影的切换）。** 取
$$
 H_1=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
 H_2=\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$
两矩阵都是正交投影，非负且范数为一。令 $p=e^{-h}$，利用投影满足 $H_i^2=H_i$ 得指数 $I+(p-1)H_i$。精确单周期矩阵为
$$
 U=\frac12\begin{pmatrix}
 p(1+p)&p-1\\p(p-1)&1+p
 \end{pmatrix}.
$$
当 $h>0$，$U_{12}-U_{21}=-(1-p)^2/2\ne0$，故 $U$ 不是实对称矩阵。但 $V=e^{-h(H_1+H_2)}$ 必为实对称矩阵，二者不可能相等。这个差异与 (23.5) 相符：其中交换子不为零，快周期内的顺序信息确实保留下来。

定理23.2 的有限维假设很重要：对于随时间变化的无界偏微分算子，直接使用 $\|H\|\le M$ 不成立，时间积分的换序和乘积求导也涉及定义域。因此该证明是有界耗散系统的平均定理，不是对任意时变椭圆算子的一般定理。

## 23.4 习题

<div data-mb-exercise="ch23-ex01">

**23.1** 令前半周期 $H_1=\operatorname{diag}(1,4)$，后半周期 $H_2=\operatorname{diag}(3,2)$。写出整周期精确演化并核对平均；计算 $t=3\varepsilon/4$ 的两个真实指数衰减因子。

</div>

<div data-mb-exercise="ch23-ex02">

**23.2** 对任意半周期恒定的切换矩阵 $H_1,H_2$，求 $Q(r)$ 的分段表达式及常数 $D$。再对例23.4的矩阵求 $D$ 的精确值。

</div>

<div data-mb-exercise="ch23-ex03">

**23.3** 在例23.4中将快周期内的两个矩阵顺序互换，写出新单周期矩阵，计算其与原矩阵之差，判断平均矩阵是否改变。

</div>

<div data-mb-exercise="ch23-ex04">

**23.4** 给例23.4的两个矩阵都加上 $\rho I$，其中 $\rho>0$。计算定理23.2 中可用的 $M,\mu,D$，并写出所有非负时间的统一误差界。

</div>

<div data-mb-exercise="ch23-ex05">

**23.5** 利用 (23.5) 知某两个固定非负 Hermitian 矩阵的单周期误差至多 $K\varepsilon^2$（足够小的 $\varepsilon$），证明在整周期时刻 $t=\ell\varepsilon\le T$，误差算子范数至多 $KT\varepsilon$。不使用两单周期矩阵交换的假设。

</div>

[查看习题解答](SOLUTIONS.md#第二十三章)
