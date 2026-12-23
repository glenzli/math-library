# 第十六章　平均为零的周期驱动，也可能在很久以后把状态推走

第三章把一圈内的状态先冻住，再看外界驱动是否抵消。若均值等于零，在普通慢时间上，平均方程就让状态停在原地。可是实际轨道在前半圈已经稍稍移动，后半圈遇到的是另一个位置的速度场。单看一圈，这个差别比位移本身还小一阶；积上足够多圈，它却能变成看得见的漂移。本章将这项按前后顺序算出来，并给出哪一种时间尺度上可以只跟踪这个二阶漂移。

## 16.1 先多算一项的一周期映射

令 $\tau$ 为快时间、$P>0$ 为固定周期，研究
$$
\frac{dx_\varepsilon}{d\tau}=\varepsilon F_\tau(x_\varepsilon),\qquad
F_{\theta+P}=F_\theta,\qquad x_\varepsilon(0)=x_0.
$$
状态在 $\mathbb R^d$。场对状态为 $C^2$，对相位允许有限个分段连续点，各分段上的空间导数也连续。设 $F_\theta,D F_\theta,D^2 F_\theta$ 在整个状态空间和一周期中分别有统一界 $M_0,M_1,M_2$，其中 $D$ 是对状态求导，界用欧氏范数及其算子范数。这样方程可在每个分段上解并在端点连续拼接；因速率有界，不会在有限时间逃走。以下主假设是冻结在任一点后，整圈平均均为零：
$$
\int_0^P F_\theta(x)\,d\theta=0\qquad(x\in\mathbb R^d).
\tag{16.1}
$$
定义周期原函数和二阶场
$$
U_\theta(x)=\int_0^\theta F_\sigma(x)\,d\sigma,\qquad
B(x)=\frac1P\int_0^P D F_\theta(x)\,U_\theta(x)\,d\theta .
\tag{16.2}
$$
$U_0=U_P=0$。式（16.2）里的 $U_\theta$ 只积累到当前相位；若把前半圈和后半圈的作用交换，$B$ 未必保持不变。

**命题 16.1（含有余项界的周期展开）。** 记 $\Phi_\varepsilon(x)$ 为从 $x$ 出发走一整圈后的点。则
$$
\Phi_\varepsilon(x)=x+\varepsilon^2P B(x)+R_\varepsilon(x),
\qquad
\sup_x|R_\varepsilon(x)|\le
\frac{P^3}{6}(M_1^2M_0+M_2M_0^2)\varepsilon^3.
\tag{16.3}
$$

**证明。** 令 $x(\theta)$ 为以 $x$ 为初值的一圈轨道。积分方程先给 $|x(\theta)-x|\le\varepsilon M_0\theta$；再在积分中用 Lipschitz 界得到
$$
|x(\theta)-x-\varepsilon U_\theta(x)|
\le\varepsilon M_1\int_0^\theta |x(\sigma)-x|\,d\sigma
\le\frac12\varepsilon^2 M_1M_0\theta^2 .
$$
将 $F_\theta(x(\theta))$ 在 $x$ 处展开一次。Taylor 余项的范数至多 $\tfrac12M_2\varepsilon^2 M_0^2\theta^2$；用 $\varepsilon U_\theta(x)$ 替代一阶项中的实际位移，另生误差至多 $\tfrac12\varepsilon^2 M_1^2M_0\theta^2$。外面还有一个 $\varepsilon$ 因子，积分 $\theta^2$ 从零到 $P$ 后得所述余项。零阶场的积分由式（16.1）消掉，余下正是 $\varepsilon^2P B(x)$。按分段积分时，相位跳点是零测集，不影响估计。

这不是把 $F_\theta$ 换成它的二阶幂。公式取的是“较早相位造成的位移”，再乘“当前场随位置变化的导数”，两者的先后在余项消失后仍保留下来。

## 16.2 改用更慢的一只钟

记 $s=\varepsilon^2\tau$，让 $y$ 解自治方程 $dy/ds=B(y)$，$y(0)=x_0$。由定义可逐项求空间导数，给出一致界和 Lipschitz 常数
$$
M_B=\tfrac{P}{2}M_1M_0,\qquad
L_B=\tfrac{P}{2}(M_2M_0+M_1^2).
$$
例如前者使用 $|U_\theta|\le M_0\theta$，后者用 $\|D U_\theta\|\le M_1\theta$ 并对 $D F_\theta\,U_\theta$ 用乘积法则。

**定理 16.2（二阶平均及其时间范围）。** 在上述假设下，对每个固定 $S>0$，存在与 $x_0$ 和 $0<\varepsilon\le1$ 无关的常数 $C_S$，使
$$
\sup_{0\le\tau\le S/\varepsilon^2}
|x_\varepsilon(\tau)-y(\varepsilon^2\tau)|
\le C_S\varepsilon.
\tag{16.4}
$$

**证明。** 取慢时间步长 $h=\varepsilon^2P$，在快时间整周期端点记 $X_n=x_\varepsilon(nP)$、$Y_n=y(nh)$。真实周期因 $F$ 周期性反复用同一个 $\Phi_\varepsilon$，故 $X_{n+1}=X_n+h B(X_n)+O(\varepsilon^3)$，误差界由式（16.3）统一给出。慢方程的积分式给
$$
|Y_{n+1}-Y_n-hB(Y_n)|\le\frac12 L_B M_B h^2
$$
（沿慢轨道每步移动不超过 $M_B$ 乘时间）。于是 $e_n=|X_n-Y_n|$ 满足
$$
e_{n+1}\le(1+hL_B)e_n+C\varepsilon^3+\tfrac12L_B M_B h^2,\qquad e_0=0 .
$$
对 $nh\le S$ 反复代入，几何和至多 $n e^{SL_B}$。因 $n\le S/(\varepsilon^2P)$，两类误差分别累积成 $O(\varepsilon)$ 与 $O(\varepsilon^2)$。对于整周期之间的任意 $\tau$，与前一个端点比较，实际轨道偏移至多 $\varepsilon M_0P$，慢轨道偏移至多 $M_Bh$。三角不等式给出式（16.4）。

当 $B=0$，本结论说明在快时间 $O(\varepsilon^{-2})$ 内轨道还只在初值附近 $O(\varepsilon)$。它并未断言所有整圈端点恰好回到原位，或者再放大一阶时间也没有移动。

## 16.3 用一个相位相关坐标拿掉圈内波动

令
$$
V_\theta(y)=\int_0^\theta
   \bigl(D F_\sigma(y)\,U_\sigma(y)-B(y)\bigr)\,d\sigma .
$$
被积场的周期均值为零，因此 $V_0=V_P=0$，与 $U$ 一样周期且有统一的函数和空间导数界。可在不改变整圈端点读数的前提下，使用新的坐标
$$
x=y+\varepsilon U_\theta(y)+\varepsilon^2 V_\theta(y).
\tag{16.5}
$$

**命题 16.3（第二阶正常形）。** 对足够小的正 $\varepsilon$，式（16.5）在每个相位是全局可逆的状态坐标变换。在新坐标中，精确方程为
$$
\frac{dy}{d\tau}
=\varepsilon^2 B(y)+O(\varepsilon^3)
$$
（余项对相位和状态一致，接合点处按分段或几乎处处理解）。

**证明。** 固定 $x,\theta$，以 $y=x-\varepsilon U_\theta(y)-\varepsilon^2V_\theta(y)$ 求逆；由导数界，对小 $\varepsilon$ 此映射的 Lipschitz 常数小于一，Banach 不动点给唯一的全局逆。导数矩阵 $I+\varepsilon D U_\theta+\varepsilon^2D V_\theta$ 与单位差小，也有一致逆界。令 $\theta=\tau$ 的周期相位，链式法则在连续分段上得到
$$
(I+\varepsilon D U_\theta+\varepsilon^2 D V_\theta)y'
=\varepsilon F_\theta(x)-\varepsilon F_\theta(y)
-\varepsilon^2(D F_\theta(y)U_\theta(y)-B(y)).
$$
将第一项按式（16.5）在 $y$ 处展开一阶，差的首项是 $\varepsilon^2 D F_\theta(y)U_\theta(y)$，恰好消去右端的对应项。剩下 $\varepsilon^2B(y)+O(\varepsilon^3)$，左乘接近单位的逆便得到结论。整周期两项坐标改动都为零，所以新旧坐标在端点恰好一致。

式（16.5）给的是精确新坐标与真实状态的关系，不是把定理 16.2 的近似轨道代入就能无条件提升到 $O(\varepsilon^2)$：那条近似还没有算出三阶漂移的长期累积。

## 习题

[本章习题解答](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 若 $F_\theta(x)=a(\theta)X(x)$，$X$ 为有全局流的自治向量场，且 $\int_0^P a(\theta)\,d\theta=0$，求 $B$。说明这种情形下整圈映射是否真的恒等，而不只是二阶看起来恒等。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 在二维取 $F_\theta(u,v)=(\sin\theta,\cos\theta\,\tanh u)$，周期 $2\pi$。算出 $B$，并先精确解第一坐标，再用直接积分核对第二坐标每圈的首个非零漂移项。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 不假设均值为零，记 $\overline F=P^{-1}\int_0^P F_\theta\,d\theta$，仍按式（16.2）计算 $B$（此时只在一圈内用 $U_\theta$）。求一个自治场 $\,\varepsilon\overline F+\varepsilon^2 C$，使它的时间 $P$ 映射与原方程的整圈映射相差 $O(\varepsilon^3)$，说明为什么不能直接令 $C=B$。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 在式（16.1）的条件下，比较 $F_{P-\theta}=F_\theta$ 与 $F_{P-\theta}=-F_\theta$。证明前一种使 $B=0$；后一种为什么能保证整个周期映射精确恒等？

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 给定一周期的零均值场 $G_\theta$（周期为 $1$），令 $F_\tau=G_{\tau/P}$。求 $B$ 与 $G$ 的二阶平均场的关系；用改钟说明误差真正由 $\varepsilon P$ 控制，以及哪只慢时间钟可以看到相同的二阶轨道。

</div>
