# 第十二章　边界偏爱某些方向，液滴还会是圆的吗

若每个方向一厘米边界的能量都相同，固定面积时该把周长压短，答案是圆。如果沿某些方向的边界更贵，周长本身就不是正确的账。上一章已经说明尖锐界面模型怎样从薄过渡层留下来；现在直接研究平面上的界面，当能量取决于外法向时，哪种形状最省能量。为了把等号条件也讲清楚，我们用每个方向上的支撑距离记形状：平移只改一次谐波，真正改变形状的是其余谐波。

## 12.1 用切线的位置记录凸曲线

在平面令 $n(\theta)=(\cos\theta,\sin\theta)$、$\tau(\theta)=(-\sin\theta,\cos\theta)$。对紧凸域 $K$，支撑函数为 $h(\theta)=\max_{x\in K}x\cdot n(\theta)$。本章只考虑光滑严格凸曲线，且曲率处处为正；也可以直接从光滑且 $h+h''>0$ 的 $2\pi$ 周期支撑函数出发。

**命题 12.1（支撑函数的圆弧与面积公式）。** 上述凸域的边界由外法向角参数化为
$$
x(\theta)=h(\theta)n(\theta)+h'(\theta)\tau(\theta),\qquad
\rho(\theta)=h(\theta)+h''(\theta),\qquad ds=\rho(\theta)d\theta .
$$
其中 $\rho$ 是曲率半径。反过来，任意光滑周期函数 $h$ 若有 $\rho>0$，该参数曲线确实围出一块以 $h$ 为支撑函数的严格凸域。面积为
$$
|K|=\frac12\int_0^{2\pi} h\rho\,d\theta
=\frac12\int_0^{2\pi}(h^2-(h')^2)\,d\theta .
$$

**证明。** 对凸曲线的支撑点 $x(\theta)$，有 $h=x\cdot n$；因 $x'$ 沿切线，对 $\theta$ 求导得 $h'=x\cdot\tau$。反过来定义 $x=h n+h'\tau$ 后，利用 $n'=\tau,\ \tau'=-n$ 可直接算出 $x'=\rho\tau$。若 $\rho>0$，对任意固定 $\phi$，导数 $d_\theta[x(\theta)\cdot n(\phi)]=\rho(\theta)\sin(\phi-\theta)$ 在 $\phi-\pi$ 到 $\phi$ 为正，在 $\phi$ 到 $\phi+\pi$ 为负。因此 $\theta=\phi$ 是该方向唯一的最大值点，最大值为 $h(\phi)$。这也排除不同法向角给出同一个点；曲线凸包的每个支撑面只有这样一个点，所以其边界恰是该曲线。曲率半径由 $ds/d\theta$ 给出。方向按逆时针，面积公式 $\tfrac12\int\det(x,x')d\theta$ 给 $\tfrac12\int h\rho$；再周期分部积分即可。

## 12.2 各向异性能量与 Wulff 形

设 $\gamma(\theta)>0$ 是单位长度、法向为 $n(\theta)$ 的界面能，光滑且 $\gamma+\gamma''>0$。该假设排除了晶面折角。定义
$$
P_\gamma(K)=\int_{\partial K}\gamma(\theta)\,ds,\qquad
W_\gamma=\bigcap_{\theta}\{x\in\mathbb R^2:x\cdot n(\theta)\le\gamma(\theta)\}.
$$
命题 12.1 保证 $W_\gamma$ 是以 $\gamma$ 为支撑函数的严格凸域，称为 Wulff 形。把 $W_\gamma$ 放大 $s>0$ 倍，面积乘 $s^2$，界面能乘 $s$。

**定理 12.2（平面光滑严格凸类内的 Wulff 不等式）。** 对每个如上 $K$，
$$
P_\gamma(K)^2\ge 4|W_\gamma|\,|K|.
$$
等号当且仅当 $K$ 是某个 $sW_\gamma$ 的平移。因此在该类、面积给定时，最优形状是缩放到指定面积的 Wulff 形，惟一性只差平移。

**证明。** 对任意两个光滑周期函数定义双线性型
$$
Q(h,k)=\frac12\int_0^{2\pi}(hk-h'k')d\theta .
$$
命题 12.1 给 $|K|=Q(h,h)$、$|W_\gamma|=Q(\gamma,\gamma)$，分部积分给 $P_\gamma(K)=2Q(h,\gamma)$。设 $m_h$ 是 $h$ 的均值。把 $h$ 展成 $m_h+\sum_{j\ge1}(a_j(h)\cos j\theta+b_j(h)\sin j\theta)$，对另一个函数作同样展开；正交性给
$$
\frac{Q(h,k)}{\pi}=m_hm_k-\langle h,k\rangle_{-},\qquad
\langle h,k\rangle_{-}=
\frac12\sum_{j\ge2}(j^2-1)
  [a_j(h)a_j(k)+b_j(h)b_j(k)].
$$
记 $u=\sqrt{\langle h,h\rangle_-}$、$v=\sqrt{\langle\gamma,\gamma\rangle_-}$。由于 $\int h=\int\rho>0$，且 $Q(h,h)=|K|>0$，有 $m_h>u$；同理 $m_\gamma>v$。Cauchy–Schwarz 给 $Q(h,\gamma)/\pi\ge m_hm_\gamma-uv>0$，而
$$
(m_hm_\gamma-uv)^2-(m_h^2-u^2)(m_\gamma^2-v^2)
=(m_hv-m_\gamma u)^2\ge0 .
$$
合起来便得到平方不等式。取等要求高频系数向量同向比例，且其范数与均值的比例相同；若一方高频范数为零，则另一方也必须为零。故 $h=(m_h/m_\gamma)\gamma$ 加上只含 $\cos\theta,\sin\theta$ 的函数。一次谐波正是平移向量与法向的点积，所以得到等号条件；反向直接代入即得等号。

本证明是二维正曲率类内的证明，不把它当作任意有限周长集的结论。更一般的 Wulff 定理及等号问题可参读 [Fonseca 与 Müller 的研究](https://doi.org/10.1017/S0308210500028365)。

## 习题

<div data-mb-exercise="ch12-ex01">

**习题 12.1。** 从支撑函数的定义，证明平移 $K$ 只会给 $h$ 加一次谐波。直接用 $Q$ 的积分公式核对此变化不改面积或各向异界面能。

</div>

<div data-mb-exercise="ch12-ex02">

**习题 12.2。** 取 $\gamma=1+\epsilon\cos(k\theta)$，整数 $k\ge2$。给出保证 $\gamma,\gamma+\gamma''$ 严格为正的条件，算出 Wulff 形的面积、普通周长和自己的各向异界面能。

</div>

<div data-mb-exercise="ch12-ex03">

**习题 12.3。** 以半轴 $a,b>0$ 的椭圆支撑函数 $\gamma=\sqrt{a^2\cos^2\theta+b^2\sin^2\theta}$ 作能量权。验证曲率半径为 $a^2b^2/\gamma^3$，并求给定面积 $S>0$ 时的最小能量。

</div>

<div data-mb-exercise="ch12-ex04">

**习题 12.4。** 令 $\gamma=1$，记 $h=m+g$、$\int g=0$。把普通等周亏量 $\operatorname{length}(\partial K)^2-4\pi|K|$ 写成 $g$ 的一个积分，读出它为何只能在圆上消失。

</div>

<div data-mb-exercise="ch12-ex05">

**习题 12.5。** 取 $0<|\epsilon|<1/3$、$\gamma(\theta)=1+\epsilon\cos2\theta$。把 $W_\gamma$ 旋转角 $\phi$ 而不旋转能量权，计算旋转后图形的 $P_\gamma$，并判断哪些 $\phi$ 仍最优。

</div>
