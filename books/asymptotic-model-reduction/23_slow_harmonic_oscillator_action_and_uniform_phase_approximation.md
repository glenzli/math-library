# 第二十三章　慢变谐振子的作用量与长时间相位近似

当振荡频率固定时，一个线性谐振子的总能量不变；若支配频率的参数不断缓慢改变，能量一般也随之改变。把改变后的振幅简单看成保持原值，会错过一个小而持续的伸缩效应。这里从普通二阶微分方程出发，使用依赖频率的坐标，将快旋转和慢伸缩严格分开。在固定的慢时间区间上，证明一项接近守恒的量，并给出同时近似位置和速度的公式。

## 23.1 慢参数和归一化坐标

固定 $S>0$，取 $\Omega\in C^2([0,S])$ 且 $\min_{[0,S]}\Omega>0$。对参数 $0<\varepsilon\le1$ 定义实际频率

$$
\omega(t)=\Omega(\varepsilon t),\qquad 0\le t\le S/\varepsilon.
$$

研究实值谐振子

$$
\ddot q+\omega(t)^2q=0,\qquad p=\dot q,
$$

其位置、速度在整个有限时间区间上由线性常微分方程唯一确定。即使 $\dot\omega$ 只有 $O(\varepsilon)$，实际时间长度却为 $O(1/\varepsilon)$；对含小系数的微分方程直接忽略这项变化，并不能保证小的累计误差。

在每一时刻定义

$$
X=\sqrt\omega\,q,\quad Y=\frac p{\sqrt\omega},\quad
a=\frac{\dot\omega}{2\omega},\qquad
I=\frac{X^2+Y^2}{2}.
$$

于是 $I=E/\omega$，其中 $E=(p^2+\omega^2q^2)/2$ 是瞬时能量。利用 $\dot q=p,\ \dot p=-\omega^2q$，直接求导可得

$$
\dot X=\omega Y+aX,\qquad
\dot Y=-\omega X-aY.
$$

频率项构成快旋转；$a$ 在两个方向上的符号相反，只提供慢伸缩。再求导得到两个基本恒等式

$$
\dot I=a(X^2-Y^2),\qquad
\frac{d}{dt}(XY)=\omega(Y^2-X^2).
$$

它们揭示了第一个式子里的快振荡项：无需知道一个完整的周期，只要观察第二个量的导数，就能提取抵消。

## 23.2 在整个慢时间区间上控制作用量

为把常数和时间变量区分开，记慢时间为 $s$，并定义

$$
A_0=\sup_{0\le s\le S}\left|\frac{\Omega'(s)}{2\Omega(s)}\right|,
\qquad
\rho(s)=\frac{\Omega'(s)}{2\Omega(s)^2},\quad
B_0=\sup|\rho|,\quad B_1=\sup|\rho'|.
$$

这些量有限，且与 $\varepsilon$ 无关。记 $M=\exp(2A_0 S)$。

**定理 23.1（作用量的长时间稳定性）。** 对任意初值，在整个 $0\le t\le S/\varepsilon$ 上，

$$
|I(t)-I(0)|\le
\varepsilon I(0)\big[B_0(M+1)+SB_1M\big].
$$

**证明。** 因为 $|X^2-Y^2|\le2I$，首先有 $|\dot I|\le2|a|I\le2\varepsilon A_0 I$；Gronwall 不等式给出粗略但统一的界 $I(t)\le M I(0)$。若 $I(0)=0$，解恒为零。否则也可从同一微分不等式得到 $I(t)\ge M^{-1}I(0)$。

令 $b(t)=a(t)/\omega(t)=\varepsilon\rho(\varepsilon t)$，由基本恒等式，

$$
\dot I=-b\frac{d}{dt}(XY).
$$

积分并分部积分得

$$
I(t)-I(0)=-b(t)X(t)Y(t)+b(0)X(0)Y(0)
+\int_0^t\dot b(\tau)X(\tau)Y(\tau)\,d\tau.
$$

现在 $|\dot b|\le\varepsilon^2 B_1$，$|XY|\le I$。两端点项分别至多为 $\varepsilon B_0 M I(0)$、$\varepsilon B_0I(0)$；积分项至多为 $(S/\varepsilon)\varepsilon^2 B_1MI(0)$。相加即得结论。$\square$

用慢变修正量

$$
J=I+bXY
$$

也可以直接看出抵消：$\dot J=\dot bXY=O(\varepsilon^2 I(0))$。这是一条瞬时导数估计；在长达 $S/\varepsilon$ 的区间内，它给出的累计误差是 $O(\varepsilon I(0))$，不能仅凭这一式将长时间误差宣称成二阶。

能量满足 $E(t)=\omega(t)I(t)$，故当 $\varepsilon\to0$ 时，

$$
E(t)=\frac{\omega(t)}{\omega(0)}E(0)
+O\big(\varepsilon\omega(t)I(0)\big).
$$

能量本身不必近似不变；近似不变的是除以瞬时频率后的比值 $I$。

## 23.3 消去旋转后的统一相位与振幅

设 $z=X+\mathrm iY$，定义累积相位和旋转坐标

$$
\Phi(t)=\int_0^t\omega(\tau)\,d\tau,\qquad
w(t)=e^{\mathrm i\Phi(t)}z(t).
$$

由归一化坐标方程，

$$
\dot z=-\mathrm i\omega z+a\overline z,\qquad
\dot w=a e^{2\mathrm i\Phi}\overline w.
$$

后一方程系数小但含有快速转动。下面直接对这一项分部积分。

**定理 23.2（统一复振幅近似）。** 令 $C=\exp(A_0S)$。在同一长时间区间上，

$$
|w(t)-w(0)|\le
\frac{\varepsilon C}{2}|w(0)|
\big[2B_0+S(B_1+B_0 A_0)\big].
$$

因此

$$
z(t)=e^{-\mathrm i\Phi(t)}\big(z(0)+O(\varepsilon |z(0)|)\big)
$$

其中大 $O$ 常数独立于 $t,\varepsilon$ 及初值。

**证明。** 由 $|w|^2=2I$ 和定理中的粗略界，$|w(t)|\le C|w(0)|$。同时 $|\dot w|\le\varepsilon A_0 C|w(0)|$。设 $b=a/\omega$ 如前，利用 $(e^{2\mathrm i\Phi})'=2\mathrm i\omega e^{2\mathrm i\Phi}$，积分方程可写成

$$
\begin{aligned}
w(t)-w(0)
={}&\left[\frac{b e^{2\mathrm i\Phi}\overline w}{2\mathrm i}\right]_0^t\\
&-\int_0^t\frac{e^{2\mathrm i\Phi}}{2\mathrm i}
\big(\dot b\,\overline w+b\,\overline{\dot w}\big)\,d\tau.
\end{aligned}
$$

边界项的模不超过 $\varepsilon B_0 C|w(0)|$。积分项被

$$
\frac12 t\varepsilon^2 C|w(0)|(B_1+B_0 A_0)
\le\frac{\varepsilon CS}{2}|w(0)|(B_1+B_0 A_0)
$$

控制。从 $w(0)=z(0)$ 和 $z=e^{-\mathrm i\Phi}w$ 得到最终结论。$\square$

取初始归一化坐标 $X_0=\sqrt{\omega(0)}q(0)$、$Y_0=p(0)/\sqrt{\omega(0)}$，把复旋转展开为实坐标：

$$
\begin{aligned}
q(t)&=\frac{X_0\cos\Phi(t)+Y_0\sin\Phi(t)}{\sqrt{\omega(t)}}
+O\left(\frac{\varepsilon\sqrt{X_0^2+Y_0^2}}{\sqrt{\omega(t)}}\right),\\
p(t)&=\sqrt{\omega(t)}\big[-X_0\sin\Phi(t)+Y_0\cos\Phi(t)\big]
+O\left(\varepsilon\sqrt{\omega(t)}\sqrt{X_0^2+Y_0^2}\right).
\end{aligned}
$$

可见位置振幅尺度为 $\omega(t)^{-1/2}$，速度振幅尺度为 $\omega(t)^{1/2}$。初值决定复振幅而不是某个任意固定的相位；若初值为零，误差项也为零。

## 23.4 通过近似解的残差再次理解尺度

记 $F(t)=\omega(t)^{-1/2}$ 和 $g(\phi)=X_0\cos\phi+Y_0\sin\phi$，取位置近似 $q_{\rm app}(t)=F(t)g(\Phi(t))$。求导两次并使用 $g''=-g$，其中 $g'$、$g''$ 表示相位自变量的导数：

$$
\ddot q_{\rm app}+\omega^2 q_{\rm app}
=\ddot F\,g+(2\dot F\omega+F\dot\omega)g'.
$$

选择 $F=\omega^{-1/2}$ 恰使括号为零，余下

$$
\ddot q_{\rm app}+\omega^2 q_{\rm app}
=\left(-\frac{\ddot\omega}{2\omega}
+\frac{3\dot\omega^2}{4\omega^2}\right)q_{\rm app}.
$$

括号中的时间导数使残差相对量级为 $O(\varepsilon^2)$。这解释了近似法为什么选用平方根幅度而不是固定振幅。须注意，$q_{\rm app}(0)=q(0)$，但 $\dot q_{\rm app}(0)=p(0)-a(0)q(0)$，不一定精确满足第二个初始条件。第三节对真实解的统一误差证明既处理了这种初始偏差，又避免把小残差直接当成长时间的小误差。

如果 $\Omega$ 在某个慢时刻降到零，则 $\omega^{-1/2}$ 和 $\rho=\Omega'/(2\Omega^2)$ 可能无界，以上证明不适用。这正是此种近似方法的实质边界：快旋转频率必须在所讨论的慢区间内始终与零分离。

## 习题

<div data-mb-exercise="ch23-ex01">

从 $\dot X=\omega Y+aX,\ \dot Y=-\omega X-aY$ 独立推导 $I$、$XY$ 的导数。以常频 $\omega=\omega_0$ 为例，说明为什么 $I$ 在此时精确守恒。

</div>

<div data-mb-exercise="ch23-ex02">

取 $\Omega(s)=1+s$，$0\le s\le1$。求 $A_0,B_0,B_1,M$ 和作用量误差的显式界。粗略 Gronwall 界自身能否证明 $I(t)-I(0)=O(\varepsilon)$？

</div>

<div data-mb-exercise="ch23-ex03">

设 $\Omega(s)=\omega_0e^{\kappa s}$，其中 $\omega_0>0,\kappa>0$。求实际累积相位 $\Phi(t)$，写出 $q(0)=q_0,\ p(0)=0$ 时的主阶位置与速度近似，说明 $t=S/\varepsilon$ 时能量比的首项。

</div>

<div data-mb-exercise="ch23-ex04">

设 $\omega(t)=1+\varepsilon t$。从 $F=\omega^{-1/2}$ 独立求出 $\ddot F/F$，并给出第三节位置主项的方程残差和初始速度偏差。不使用残差就直接宣称位置误差为 $O(\varepsilon^2)$ 有何问题？

</div>

<div data-mb-exercise="ch23-ex05">

考虑 $\Omega(s)=\omega_0/(1+s)^2$，$\omega_0>0$。证明 $F(t)=\omega(t)^{-1/2}$ 的二阶导数为零，因此 $F(t)(A\cos\Phi+B\sin\Phi)$ 是原方程的精确解。用给定 $q(0)=q_0,p(0)=p_0$ 求精确 $A,B$，与第三节的近似初值系数比较。

</div>
