# 第二十五章　把非线性势阱慢慢改形，什么量能在许多个周期内保持

冻结参数时能量守恒；势阱缓慢变形时，能量会随外界做功而漂移。第二十三章借用了线性振子的快旋转来抵消累积变化，但普通非线性轨道并不是圆，也没有一个统一频率可先移出去。这里改为沿冻结轨道走完一圈，求出一个周期性的修正量。它能逐点吸收作用量变化中的零平均部分，让剩下的误差提升到二阶导数尺度；经过约 $\varepsilon^{-1}$ 的时间后，就仍只剩一阶量级的累计误差。

## 25.1　瞬时能量会变，作用量变化却没有冻结平均

沿用[第二十四章](24_nonlinear_action_period_and_parameter_derivatives.md)的势阱。令 $\lambda(t)=\Lambda(\varepsilon t)$，其中 $\Lambda$ 在固定 $0\le s\le S$ 上为 $C^2$，取值留在允许参数区间的一个紧子区间；$0<\varepsilon\le1$。以下先假设考虑的实际轨道在 $0\le t\le S/\varepsilon$ 存在，且其瞬时能量留在某个与 $\varepsilon$ 无关的紧正区间 $[E_-,E_+]$。在实际时间 $t$，沿非自治 Hamilton 轨道记 $z(t)=(q(t),p(t))$、$E(t)=H_{\lambda(t)}(z(t))$。Hamilton 部分在求能量的全导数时抵消，故
$$
  \dot E=\dot\lambda\,\partial_\lambda V,\qquad
  \frac{d}{dt}I(E(t),\lambda(t))=\dot\lambda\,h(z(t),\lambda(t)),
$$
其中在相点 $z=(q,p)$ 上定义
$$
  h=I_\lambda\big(H_\lambda(z),\lambda\big)
       +I_E\big(H_\lambda(z),\lambda\big)\partial_\lambda V(q,\lambda).
\tag{25.1}
$$
用式 (24.2) 可见，$h$ 沿任一冻结轨道的时间平均恰为零。我们不能把实际非自治轨道直接替换为冻结轨道，而要把这个零平均变成逐点恒等式。

## 25.2　构造随相位周期出现的修正

对冻结轨道，取起点 $(0,\sqrt{2E})$；它穿过 $q=0$ 截面时速度非零。以 $r\in\mathbb R/\mathbb Z$ 表示已经走完的周期分数，令 $\Psi(E,\lambda,r)$ 为冻结轨道走了 $rT$ 时间后的相点。这个坐标覆盖整个闭轨道且不重复，除了一圈首尾的同一点。它光滑，且固定 $\lambda$ 时两方向独立：$H_\lambda(\Psi)=E$ 给能量方向导数一、相位方向导数零，而相位方向本身与非零的冻结速度相乘。故在正能量环带上由逆函数定理得到光滑的反向坐标。

写
$$
 U(\Psi(E,\lambda,r),\lambda)
    =T(E,\lambda)\int_0^r h(\Psi(E,\lambda,u),\lambda)\,du .
\tag{25.2}
$$
每周期的积分为零，故这定义了光滑、周期性的 $U$，没有相位接缝。冻结流沿相位方向的速度为 $1/T$，于是 $\{U,H_\lambda\}=h$，这里 Poisson 括号约定为 $\{U,H\}=\partial_q U\,\partial_p H-\partial_p U\,\partial_q H$。在带稍大正能量邻域的紧集上，$U$ 和固定 $z$ 时的 $\partial_\lambda U$ 有统一界。原坐标在转向点并不奇异，因为那里的 $p=0$，但 $\dot p=-\partial_qV\ne0$。

## 25.3　修正后的导数是二阶，长时间累计仍是一阶

**定理 25.1（有限慢时间内的绝热不变性）。** 在 25.1 的假设下，存在与 $\varepsilon$ 无关的常数 $C$，使
$$
 \sup_{0\le t\le S/\varepsilon}
   \big|I(E(t),\lambda(t))-I(E(0),\lambda(0))\big|\le C\varepsilon .
\tag{25.3}
$$

**证明。** 对实际运动求导，$dU/dt=\{U,H_\lambda\}+\dot\lambda\,(\partial_\lambda U)_z$。令 $J(t)=I(E(t),\lambda(t))-\dot\lambda(t)U(z(t),\lambda(t))$，就有逐点恒等式
$$
 \dot J=-\ddot\lambda\,U-\dot\lambda^2\,(\partial_\lambda U)_z.
$$
由于 $\dot\lambda=\varepsilon\Lambda'$、$\ddot\lambda=\varepsilon^2\Lambda''$，右端一致为 $O(\varepsilon^2)$。因此 $J(t)-J(0)=O(\varepsilon)$，而 $J-I$ 在任意时刻也是 $O(\varepsilon)$，相加即证。$\square$

举一个足以保证能量留在紧正区间的条件：若在参数范围内 $|\partial_\lambda V|\le c V$，则 $V\le E$，由 $\dot E$ 的式子和 Gronwall 得 $E(0)e^{-cM}\le E(t)\le E(0)e^{cM}$，其中 $M=\int_0^S|\Lambda'(s)|\,ds$。取固定正能初值；若势阱在该参数范围内一致向两端增长，能量界也给相点界，所以局部解可延拓到整个区间。这里没有经过能量为零的平衡点或周期无界的分离曲线。

在幂律阱 $V=\lambda q^{2m}/(2m)$、紧参数区间 $\lambda>0$ 内，该附加条件自动成立。由 (24.4) 和 (25.3)，在固定正能量初值下
$$
 \frac{E(t)}{E(0)}
  =\left(\frac{\lambda(t)}{\lambda(0)}\right)^{1/(m+1)}
    \bigl(1+O(\varepsilon)\bigr)
$$
一致成立。这是能量和冻结频率的追踪起点，不是对累积相位误差的直接估计。许多个周期的相位是否对齐，还需要另算慢扰动的相位贡献。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1　原函数的零点不必选在截面上。** 在 $U$ 上加任一光滑函数 $C(H_\lambda(z),\lambda)$。说明冻结方向方程和绝热估计为什么仍成立。

</div>

<div data-mb-exercise="ch25-ex02">

**25.2　四次阱加硬时，幅度、能量和频率分别往哪里走。** 若某时刻的 $\lambda$ 到了起点的两倍，给出 $m=2$ 下冻结转向幅度 $A$、能量 $E$、冻结角频率 $\omega$ 的主项倍率。

</div>

<div data-mb-exercise="ch25-ex03">

**25.3　把两端的慢速变形都停下来。** 若 $\Lambda'(0)=\Lambda'(S)=0$，比较 $I$ 和 $J$ 在两端的值。仅用正文的导数界说明能够保证的端点误差阶，解释为什么不直接得到二阶误差。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4　混合势阱的能量走不出去。** 对 $V=q^2/2+\lambda q^4$，若 $\Lambda(s)\ge\lambda_->0$，证明存在与 $\varepsilon$ 无关的紧正能量区间，适用于固定正能量初值。

</div>

<div data-mb-exercise="ch25-ex05">

**25.5　齐次阱里可以直接写出修正。** 对 $V=\lambda q^{2m}/(2m)$，由 $W=qp$ 的导数证明，$\log I+\dot\lambda W/(4m\lambda E)$ 的导数一致为 $O(\varepsilon^2)$。这里 $I,E$ 取瞬时值。

</div>

[查看本章题解](SOLUTIONS.md#第二十五章)
