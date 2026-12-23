# 第十章　振幅只变一点，为什么过几圈后就对不上相位

长度上的边界层要求换一把尺，时间上也有类似的情形：某个修正每一圈都很小，累积几百圈却可能使波峰跑到波谷附近。此时不能靠把振幅修正写得更长来解决；先重新量「一圈」的时间，才能让两条波形对齐。本章先由能量积分求真实周期，再验证按新相位写的波形近似。

## 10.1 用振幅组成无量纲小参数

设一个无阻力弹簧满足 $m\ddot z+kz+\beta z^3=0$，其中 $m,k>0$，最大位移初值为 $z(0)=A>0,\dot z(0)=0$。取 $z=Aq$、$s=t\sqrt{k/m}$，方程化为
$$
q''(s)+q(s)+\epsilon q(s)^3=0,\qquad
q(0)=1,\quad q'(0)=0,\qquad \epsilon=\frac{\beta A^2}{k}.
\tag{10.1}
$$
撇号相对于无量纲时间 $s$。小参数不是 $\beta$ 本身，而是用初始振幅度量的三次恢复力和线性恢复力之比。增大振幅即使不改变弹簧本身，也会改变这个比值。物理时间的一圈是无量纲周期乘 $\sqrt{m/k}$。

**命题 10.1（真实周期）。** 当 $\epsilon>-1$ 时，（10.1）的解在 $[-1,1]$ 间往返，最小正周期为
$$
T_\epsilon
=4\int_0^{\pi/2}
 \left(1+\tfrac{\epsilon}{2}(1+\sin^2\theta)\right)^{-1/2}\,d\theta.
\tag{10.2}
$$
当 $\epsilon\to0$ 时，
$$
T_\epsilon=2\pi\bigl(1-\tfrac38\epsilon+O(\epsilon^2)\bigr),\qquad
\Omega_\epsilon:=\frac{2\pi}{T_\epsilon}
=1+\tfrac38\epsilon+O(\epsilon^2).
\tag{10.3}
$$

**证明。** 将（10.1）乘 $q'$ 并积分得到能量守恒
$$
(q')^2=(1-q^2)\left(1+\tfrac{\epsilon}{2}(1+q^2)\right).
$$
因为 $q''(0)=-(1+\epsilon)<0$，最初沿负速度支路前进。括号在整个 $[-1,1]$ 上严格正，速度只在端点为零；过端点的时间积分有限，因为单次平方根奇点可积。积分从 $1$ 到 $0$ 给四分之一周期：方程在时间反射、位移取负下不变，由解唯一性可将这段轨道反射拼成完整往返。严格单调的半周期及端点处的反向加速度保证首次回到同一初始状态就是完整一圈。令积分变量 $q=\sin\theta$，便得到（10.2）。

在 $|\epsilon|\le1/2$ 时，括号均远离零，Taylor 展开的一阶余项由统一常数乘 $\epsilon^2$ 控制。因为 $\int_0^{\pi/2}\sin^2\theta\,d\theta=\pi/4$，积分的一阶相对修正为 $-3\epsilon/8$。最后对周期的相对系数取倒数，即得（10.3）。正 $\epsilon$ 在这一阶缩短周期，负 $\epsilon$ 延长周期。

## 10.2 先改相位，再修整波形

**定理 10.2（按相位一致的一阶波形）。** 令 $\phi=\Omega_\epsilon s$，将精确解写成 $q(s)=Q_\epsilon(\phi)$。对所有充分小的 $|\epsilon|$，
$$
Q_\epsilon(\phi)
= \cos\phi+\tfrac{\epsilon}{32}(\cos3\phi-\cos\phi)
  +O(\epsilon^2).
\tag{10.4}
$$
余项及其对 $\phi$ 的一阶导数在全体实数 $\phi$ 上都由统一常数乘 $\epsilon^2$ 控制。

**证明。** 精确的 $Q_\epsilon$ 为 $2\pi$ 周期，满足 $\Omega_\epsilon^2 Q_\epsilon''+Q_\epsilon+\epsilon Q_\epsilon^3=0$，初始条件仍是 $(1,0)$。取待验证的公式 $\cos\phi+\epsilon w(\phi)$ 代入，利用 $\Omega_\epsilon^2=1+3\epsilon/4+O(\epsilon^2)$。一阶项给
$$
w''+w=\tfrac34\cos\phi-\cos^3\phi=-\tfrac14\cos3\phi.
$$
这里消掉了与齐次方程同频的 $\cos\phi$ 强迫；若不先修正频率，它会留下增长项。满足 $w(0)=w'(0)=0$ 的解恰为 $(\cos3\phi-\cos\phi)/32$。

代回验证该有限式的原方程残差在 $[0,2\pi]$ 一致为 $O(\epsilon^2)$，且初值精确。两条波形的位移均落在有界区间，$\Omega_\epsilon$ 也远离零，所以写成两个一阶方程后，向量场在位移的共同范围内有统一 Lipschitz 常数。对两状态差的积分式用 Grönwall 不等式，得两波形及其导数在 $[0,2\pi]$ 上相差 $O(\epsilon^2)$。两者均为 $2\pi$ 周期，故得到全相位界。这是先校准时间再消去同频项的 Poincaré–Lindstedt 思路；本例没有把形式展开当成存在性证明。

## 10.3 哪些误差会随时间累计

若把（10.4）中的相位仍写成 $s$，最早丢掉的是 $\Omega_\epsilon s-s$，而非三次谐波。对固定 $s$ 展开 $\cos(\Omega_\epsilon s)$ 会出现 $-\tfrac38\epsilon s\sin s$。它随 $s$ 增大，在 $s$ 为 $1/|\epsilon|$ 数量级时可能不再小；但精确轨道始终满足 $|q|\le1$，所以这不是振幅增长，只说明旧相位上的展开不一致。

若用精确的 $\Omega_\epsilon$，式（10.4）的误差对任意时间都一致为 $O(\epsilon^2)$。若只用一阶频率 $1+3\epsilon/8$，还须另加 $O(\epsilon^2|s|)$ 的相位误差。因此在 $|s|\le L/|\epsilon|$（固定 $L$）上，后者只保证 $O(|\epsilon|)$ 精度。更通用的时间改写可参阅 [Mahaffy 的微分方程讲义中 Poincaré–Lindstedt 一节](https://jmahaffy.sdsu.edu/courses/f19/math537/beamer/perturb.pdf)。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**10.1** 取 $m=2,k=8,\beta=4,A=1/5$。求无量纲小参数与一阶物理周期；把振幅翻倍时，参数与首项相对周期改变量各改变多少？

</div>

<div data-mb-exercise="ch10-ex02">

**10.2** 直接从（10.2）证明 $T_\epsilon$ 在 $\epsilon>-1$ 上严格递减，且当 $\epsilon\downarrow-1$ 时趋于无穷。代入（10.1）说明端点参数时从该初值出发为何不再往返。

</div>

<div data-mb-exercise="ch10-ex03">

**10.3** 将（10.2）的展开多做一阶，求 $T_\epsilon/(2\pi)$ 与 $\Omega_\epsilon$ 的二阶系数。

</div>

<div data-mb-exercise="ch10-ex04">

**10.4** 固定旧时间 $s$，设近似 $q(s)=\cos s+\epsilon w_{\rm old}(s)$。将它代回（10.1）求一阶方程与满足零修正初值的解。指出其中不是有界振荡的部分。

</div>

<div data-mb-exercise="ch10-ex05">

**10.5** 令 $Q_{\rm app}$ 为（10.4）中去掉余项的波形。证明用一阶频率代替精确频率的总误差满足 $|q(s)-Q_{\rm app}((1+3\epsilon/8)s)|\le C\epsilon^2(1+|s|)$，再给出 $|s|\le L/|\epsilon|$ 上的统一阶。

</div>
