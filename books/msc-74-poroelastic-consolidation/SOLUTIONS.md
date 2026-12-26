# 习题解答

## 第一章　应力、孔隙压力和流体储量怎样耦合

<div data-mb-solution="solution-poro-effective-storage-numeric" data-mb-for="poro-effective-storage-numeric">

**1.1　解。** $S=1/3+2^2/6=1$，所以 $\kappa/S=3$。应力增量为零时，$\Delta e=\alpha\Delta p/E=2/6=1/3$。储量增量为 $c_0\Delta p+\alpha\Delta e=1/3+2/3=1$，也等于 $S\Delta p$。

</div>

<div data-mb-solution="solution-poro-zero-direct-storage" data-mb-for="poro-zero-direct-storage">

**1.2　解。** 当 $c_0=0$，$e=(s+\alpha p)/E$ 使 $\zeta=\alpha s/E+(\alpha^2/E)p$。若 $s$ 保持常值，压力方程为 $(\alpha^2/E)p_t=\kappa p_{xx}$，其时间导数系数为正。如果 $\alpha$ 也为零，$\zeta$ 恒为零，守恒只要求 $q_x=0$，即 $p_{xx}=0$；压力方程不再有时间导数。

</div>

<div data-mb-solution="solution-poro-compressive-power-sign" data-mb-for="poro-compressive-power-sign">

**1.3　解。** 两端的 $pq$ 都为零，左端机械功率也为零，因为 $u_t(0,t)=0$。故净边界功率为 $\sigma(L,t)u_t(L,t)=(-P)(-V)=PV>0$。能量变化率还要减去内部 Darcy 耗散。

</div>

<div data-mb-solution="solution-poro-pressure-mode-dissipation" data-mb-for="poro-pressure-mode-dissipation">

**1.4　解。** 两种边界功率都为零。由 $p_x=(A\pi/L)\cos(\pi x/L)$ 和 $\int_0^L\cos^2(\pi x/L)\,dx=L/2$，能量变化率为 $-\kappa A^2\pi^2/(2L)$，在 $A\ne0$ 时严格为负。

</div>

<div data-mb-solution="solution-poro-storage-conservation-window" data-mb-for="poro-storage-conservation-window">

**1.5　解。** 对 $\zeta_t=-q_x$ 在 $[a,b]$ 上积分，得到 $\frac{d}{dt}\int_a^b\zeta\,dx=q(a,t)-q(b,t)$。正向穿过左端的通量增加区间储量，正向穿过右端的通量减少储量。整杆两端封闭时 $q(0,t)=q(L,t)=0$，总储量恒定。

</div>

## 第二章　排水如何逐渐改变压缩量

<div data-mb-solution="solution-poro-undrained-incompressible-storage-jump" data-mb-for="poro-undrained-incompressible-storage-jump">

**2.1　解。** $S=(1/2)^2/2=1/8$。由 (2.1)，$\Delta p=-(1/2)(-3)/(2\cdot1/8)=6$，且 $\Delta e=0$。最终压力增量消失，载荷仍为 $-3$，故最终应变增量为 $-3/2$。

</div>

<div data-mb-solution="solution-poro-even-mode-no-endpoint-change" data-mb-for="poro-even-mode-no-endpoint-change">

**2.2　解。** 令 $\lambda=\chi\pi^2/L^2$，则 $p(x,t)=2e^{-\lambda t}\sin(\pi x/L)+e^{-4\lambda t}\sin(2\pi x/L)$。第二模的积分为零，第一模的正弦积分等于 $2L/\pi$。由 (2.3)，压力对 $U(t)$ 的贡献是 $4\alpha L e^{-\lambda t}/(\pi E)$。

</div>

<div data-mb-solution="solution-poro-drained-time-length-scaling" data-mb-for="poro-drained-time-length-scaling">

**2.3　解。** 从 $e^{-\chi(\pi/L)^2t_{1/2}}=1/2$ 得 $t_{1/2}=L^2\log2/(\chi\pi^2)$。在 $L=1$ 与 $L=2$ 时，分别为 $\log2/(\chi\pi^2)$ 与 $4\log2/(\chi\pi^2)$，第二个半衰时间是第一个的四倍。

</div>

<div data-mb-solution="solution-poro-constant-data-tail-control" data-mb-for="poro-constant-data-tail-control">

**2.4　解。** 令 $\lambda=\chi\pi^2/L^2$。第一模项为 $(8P/\pi^2)e^{-\lambda t}$；其余各模的 $n^2\ge9$，所以

$$
0\le\bar p(t)-\frac{8P}{\pi^2}e^{-\lambda t}
\le\frac{8P}{\pi^2}e^{-9\lambda t}\sum_{j=1}^{\infty}\frac{1}{(2j+1)^2}
=P\left(1-\frac8{\pi^2}\right)e^{-9\lambda t}.
$$

最后一步也可从初值计算核对：$L^2$ 初值收敛使 $\bar p(t)\to P$，而 (2.4) 的平方倒数提供逐项取极限所需的可求和支配，故 $\sum_{j=0}^{\infty}(2j+1)^{-2}=\pi^2/8$。

</div>

<div data-mb-solution="solution-poro-single-drainage-rate" data-mb-for="poro-single-drainage-rate">

**2.5　解。** $p(0,t)=0$ 对应空间形状 $\sin(kx)$，$p_x(L,t)=0$ 使 $k\cos(kL)=0$。非零模的波数为 $(n+1/2)\pi/L$，$n=0,1,\ldots$。第一模衰减率为 $\chi(\pi/(2L))^2$，是双端排水 $\chi(\pi/L)^2$ 的四分之一。

</div>

## 第三章　封闭排水端时的平均约束

<div data-mb-solution="solution-poro-storage-operator-quadratic-form" data-mb-for="poro-storage-operator-quadratic-form">

**3.1　解。** 利用 $\int_0^L(p-\bar p)\,dx=0$，

$$
\int_0^L p(SI-\gamma\Pi)p\,dx
=S\int_0^L p^2dx-\gamma L\bar p^2
=S\int_0^L (p-\bar p)^2dx+c_0L\bar p^2 .
$$

因为 $S>0$，当 $c_0>0$ 时两项之和只在 $p=0$ 时为零，所以正定。$c_0=0$ 时二次型半正定，零方向恰是所有常函数。

</div>

<div data-mb-solution="solution-poro-sealed-linear-mean-strain" data-mb-for="poro-sealed-linear-mean-strain">

**3.2　解。** 由 (3.3)，$\dot{\bar p}=-(\alpha/c_0)\dot b=-2(-1/4)=1/2$。所以 $\bar p(t)=p_*+t/2$。给定平均应变不断降低，封闭时总储量不能变化，由直接储量项的压力升高补偿应变项的下降。

</div>

<div data-mb-solution="solution-poro-sealed-one-cosine-mode" data-mb-for="poro-sealed-one-cosine-mode">

**3.3　解。** $b$ 不变且 $c_0>0$，故 $\bar p=P$。设 $\lambda=\kappa\pi^2/(SL^2)$，第一余弦模态衰减，故

$$
p(x,t)=P+A e^{-\lambda t}\cos(\pi x/L),\qquad
e(x,t)=b_0+\frac{\alpha}{E}A e^{-\lambda t}\cos(\pi x/L),\qquad
\sigma(t)=Eb_0-\alpha P.
$$

应变与应力由 (3.1) 恢复，余弦起伏对反力没有贡献。

</div>

<div data-mb-solution="solution-poro-sealed-zero-storage-compatibility" data-mb-for="poro-sealed-zero-storage-compatibility">

**3.4　解。** $c_0=0$ 时 $\int_0^L\zeta\,dx=\alpha L b(t)$。若 $b(t)=b_0+t$，它的时间导数为 $\alpha L>0$，与封闭端的总储量守恒矛盾。若 $b$ 固定而把 $p(x,t)$ 改为 $p(x,t)+r(t)$，式 (3.1) 给 $\sigma(t)\mapsto\sigma(t)-\alpha r(t)$。因为 $p-\bar p$ 未变，应变与通量均不变。

</div>

<div data-mb-solution="solution-poro-nonzero-flux-mean-balance" data-mb-for="poro-nonzero-flux-mean-balance">

**3.5　解。** $\int_0^L\zeta\,dx=L(c_0\bar p+\alpha b)$。总储量变化率为 $q(0,t)-q(L,t)$，所以

$$
\dot{\bar p}(t)=\frac{q(0,t)-q(L,t)}{Lc_0}-\frac{\alpha}{c_0}\dot b(t).
$$

当 $b$ 恒定、$q(0,t)>0$、$q(L,t)=0$ 时，平均压力严格上升。

</div>
