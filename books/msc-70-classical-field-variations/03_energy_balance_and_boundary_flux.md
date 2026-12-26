# 第三章　局部守恒时，区域内的能量还会改变吗

让一个右行脉冲穿过固定的观察区间。它进入区间时，区间内的能量增加；离开时，区间内的能量减少。整条线上没有能量源，波动方程也处处成立。因此若要从局部守恒说到积分守恒，除了选定流的时间分量，还要问侧边界允许哪些能量进出。周期匹配、固定边值和自由端的作用，都可以在同一个通量公式中直接核算。

## 3.1　局部能量式的三项

取时间区间 $I$ 和空间区域 $D\subset\mathbb R^d$。假定 $D$ 有界、边界分片 $C^1$，实标量场 $\phi$ 在 $I\times\overline D$ 的邻域内为 $C^2$，$V\in C^2(\mathbb R)$ 为势能密度函数，$F(t,\mathbf x)$ 为给定的连续源。考虑

$$
\phi_{tt}-\Delta\phi+V'(\phi)=F .
\tag{3.1}
$$

当 $F$ 为 $C^2$ 时，这可以由密度 $\tfrac12\phi_t^2-\tfrac12|\nabla\phi|^2-V(\phi)+F\phi$ 导出。能量平衡本身只需要上面声明的场与源的正则性。记场自身的能量密度与外向通量向量为

$$
e=\frac12\phi_t^2+\frac12|\nabla\phi|^2+V(\phi),\qquad
\mathbf J=-\phi_t\nabla\phi.
\tag{3.2}
$$

它们在无源时就是[第二章](02_noether_identity_and_classical_currents.md)的 $T^0{}_0$ 和 $(T^i{}_0)_{i=1}^d$。若将源耦合 $F\phi$ 也算在拉格朗日密度里，则正则能量密度变成 $e-F\phi$。先用 $e$ 可以把源对场做的功单独显示出来。

**定理 3.1（区域能量平衡）。** 设 $\phi$ 满足 (3.1)，记 $E_D(t)=\int_D e(t,\mathbf x)\,\mathrm d\mathbf x$。则

$$
\partial_t e+\nabla\cdot\mathbf J=F\phi_t,\qquad
\frac{\mathrm d}{\mathrm dt}E_D(t)
=-\int_{\partial D}\mathbf J\cdot n\,\mathrm d\sigma
 +\int_D F\phi_t\,\mathrm d\mathbf x,
\tag{3.3}
$$

其中 $n$ 是空间区域的外单位法向。

**证明。** 对 (3.2) 第一式求时间导数，

$$
\partial_t e=\phi_t\phi_{tt}
+\nabla\phi\cdot\nabla\phi_t+V'(\phi)\phi_t .
$$

空间散度为 $\nabla\cdot\mathbf J=-\nabla\phi_t\cdot\nabla\phi-\phi_t\Delta\phi$。相加约去混合项，余下 $\phi_t(\phi_{tt}-\Delta\phi+V'(\phi))$，由方程等于 $F\phi_t$。在任一紧时间子区间上，$e$ 及 $\partial_t e$ 在有界区域的闭包上连续有界，所以可交换时间求导和空间积分。再对 $\mathbf J$ 用散度定理，即得积分式。$\square$

若 $F$ 可微，从第一式减去 $\partial_t(F\phi)$ 可见

$$
\partial_t(e-F\phi)+\nabla\cdot\mathbf J=-F_t\phi .
$$

所以在源固定而不随时间变化时，包含耦合的正则能量与场自身的能量可以给出不同的平衡式。前者的体项为零，后者仍可能收取 $F\phi_t$ 的功率。

## 3.2　哪些边界条件能让积分量恒定

当 $F=0$，由 (3.3) 可直接找出使总能量恒定的边界情形。

- 若时间不变的 Dirichlet 数据为 $\phi(t,\mathbf x)|_{\partial D}=g(\mathbf x)$，则边界上 $\phi_t=0$，所以 $\mathbf J\cdot n=0$。
- 若取齐次 Neumann 数据 $\partial_n\phi=0$，则 $\mathbf J\cdot n=-\phi_t\partial_n\phi=0$。
- 若空间在长方体上周期匹配，以该长方体积分，配对的两张面上 $\phi_t$ 与空间梯度相同，外法向相反。两面上的通量积分相消。
- 若空间是 $\mathbb R^d$，令 $V(0)=0$，并假定在每个紧时间区间上，$\phi$ 的空间支撑都落在同一个有界集合中。选一个严格包含该集合的球做积分，球面附近没有场及其导数，边界通量为零，球外的能量密度也为零。因此全空间能量在该时间区间恒定。

对某个固定观察区间，局部守恒本身允许净通量。设 $d=1$、$V=0$、$F=0$，令 $f$ 是光滑紧支函数，且在 $[-1,1]$ 上为 $f(y)=y^2/2$。取右行波 $\phi(t,x^1)=f(x^1-t)$，它满足 $\phi_{tt}=\partial_1^2\phi$。此时 $e=J^1=f'(x^1-t)^2$。若 $D=(0,1)$、$0<t<1/2$，则

$$
E_D(t)=\int_0^1 (x^1-t)^2\,\mathrm dx^1
=\frac13-t+t^2 .
$$

这段时间内 $E_D'(t)=2t-1<0$。而端点通量给出 $J^1(t,0)-J^1(t,1)=t^2-(1-t)^2=2t-1$，恰与积分求导一致。全空间能量仍恒定，因为在任何紧时间区间，脉冲都只在一个有界集合内移动。

## 3.3　同一散度下，流密度还可以改变

局部守恒律只规定一个流的散度。若需要为同一个散度挑选另一种表示，有一种可直接验证的改动方式。

**命题 3.2（反对称张量产生的流改进）。** 设 $j^\mu$ 为 $C^1$ 流，$K^{\mu\nu}$ 是 $C^2$ 的反对称张量场，满足 $K^{\mu\nu}=-K^{\nu\mu}$。定义

$$
\widetilde j^\mu=j^\mu+\partial_\nu K^{\mu\nu}.
\tag{3.4}
$$

则 $\partial_\mu\widetilde j^\mu=\partial_\mu j^\mu$。在有界区域 $D$ 上，两种流的积分荷 $Q_D=\int_D j^0\,\mathrm d\mathbf x$ 相差

$$
\widetilde Q_D-Q_D=\int_{\partial D}K^{0i}n_i\,\mathrm d\sigma .
\tag{3.5}
$$

**证明。** 将求和的两个指标交换，再用反对称性和混合偏导交换，

$$
\partial_\mu\partial_\nu K^{\mu\nu}
=-\partial_\mu\partial_\nu K^{\mu\nu},
$$

因此额外的散度为零。因 $K^{00}=0$，时间分量的增量是 $\partial_i K^{0i}$。对它在 $D$ 上积分，用空间散度定理即可。$\square$

一维若取 $K^{01}=\chi(t,x^1)$，改进增加 $\partial_1\chi$ 作为密度，增加 $-\partial_t\chi$ 作为通量。比如 $\chi=\phi^2$，若两端都取齐次 Dirichlet 数据，增加的总荷就是两个端点 $\phi^2$ 的差，恰为零。一般边界上则要保留 (3.5) 这一项。第一章研究的是改变作用量的边界项，本节研究的是同一个局部散度下改变流的表示；两项计算各自的边界值，得以核对积分量的变化。

## 习题

<div data-mb-exercise="energy-of-periodic-standing-wave">

**3.1　周期驻波的总能量。** 在长度为 $\ell>0$ 的一维周期区间取 $k=2\pi n/\ell$，其中 $n\ge1$ 为整数。设 $\phi=A_0\cos(\omega t)\cos(kx^1)$、$\omega^2=k^2+m^2$、$V(\phi)=m^2\phi^2/2$，$F=0$。直接积分求 $E_D(t)$。

</div>

<div data-mb-exercise="robin-boundary-energy">

**3.2　Robin 边界的储能。** 对无源场，在边界施加 $\partial_n\phi+\beta(\mathbf x)\phi=0$，其中 $\beta$ 连续且与时间无关。求一个由 $E_D$ 与边界场值组成的守恒量，并说明守恒来自何处。

</div>

<div data-mb-exercise="constant-source-and-canonical-energy">

**3.3　无净通量时，源仍能做功。** 在体积为 $|D|$ 的周期长方体取 $V=0$、$F=F_0$ 为非零常数。令空间常值场 $\phi(t,\mathbf x)=F_0t^2/2$。核对场方程，分别求 $E_D(t)$、源的总功率与含耦合项 $-F_0\phi$ 的正则能量积分。

</div>

<div data-mb-exercise="improvement-density-and-flux-shift">

**3.4　改进量怎样通过端点流动。** 在 $D=(0,\ell)$ 取 $K^{01}=t x^1$，并由反对称性确定 $K^{10}$。求增加的密度、通量与积分荷。核对积分荷的导数和两端的净流入量相同。

</div>

<div data-mb-exercise="internal-rotation-charge-with-robin-data">

**3.5　内部旋转荷看见怎样的边界。** 对第二章的旋转对称双实场，令边界满足 $\partial_n u+\beta_u u=0$、$\partial_n v+\beta_v v=0$，其中 $\beta_u,\beta_v$ 为连续的边界函数。由 (2.8) 计算内部旋转流的外向通量及积分荷导数，并说明相同的 Robin 系数怎样保证守恒。

</div>

[查看习题解答](SOLUTIONS.md#第三章)
