# 第十七章　频率随时间改了，振子的周期轮廓还能怎样固定下来

常频振子的动能和势能彼此转化，一圈回来，相图仍是同一条椭圆。若频率随时间变化，直接计算总能量就会发现额外的一项；原来的椭圆不再固定。不过，可以让位置刻度随时间变化，同时在动量刻度里减掉这一伸缩自身的速度。选对刻度后，变化的相图就变成一个恰好保持半径的圆。

## 17.1　换长度刻度之前，先记住它本身的变化

取单位质量，设实连续频率 $\omega(t)>0$，振子满足
$$
\ddot q+\omega(t)^2q=0,\qquad p=\dot q,\qquad
E(t)=\tfrac12[p^2+\omega(t)^2q^2] .
\tag{17.1}
$$
若 $\omega$ 可微，则 $\dot E=\omega\dot\omega q^2$，这解释了不能照搬[第八章](08_action_angle_and_period.md)常频模型的守恒能量。对任意正的 $C^2$ 刻度函数 $\rho(t)$，定义
$$
Q=\frac q\rho,\qquad P=\rho p-\dot\rho\,q .
\tag{17.2}
$$
第一项是缩放后的位置；第二项没有只取 $\rho p$，因为还要扣掉随着刻度展开或收缩而产生的速度。

**定理 17.1（Ermakov–Lewis 不变量及其误差）。** 定义刻度缺陷
$$
\mathcal R_\rho=\ddot\rho+\omega^2\rho-\rho^{-3},
\qquad I_\rho=\tfrac12(Q^2+P^2).
\tag{17.3}
$$
则
$$
\dot Q=\rho^{-2}P,\qquad
\dot P=-\rho^{-2}Q-\rho\mathcal R_\rho Q,\qquad
\dot I_\rho=-\rho\mathcal R_\rho QP.
\tag{17.4}
$$
尤其在 $\mathcal R_\rho=0$ 时 $I_\rho$ 恰好守恒；用新时间 $\tau(t)=\int_{t_0}^t \rho(s)^{-2}\,ds$，$(Q,P)$ 是单位频率的常系数振子。

**证明。** 除法求导给 $\dot Q=(\rho p-\dot\rho q)/\rho^2$；第二式求导时两项 $\dot\rho p$ 消去，剩 $\dot P=\rho\dot p-\ddot\rho q=-(\rho\omega^2+\ddot\rho)\rho Q$，即 (17.4) 的第二式。再代入 $\dot I_\rho=Q\dot Q+P\dot P$，相反号的两项相消。当缺陷为零，$\dot\tau=\rho^{-2}>0$，故可在其取值区间改用 $\tau$，得到 $dQ/d\tau=P,dP/d\tau=-Q$。整个推导是对真解 $(q,p)$ 作坐标变换，没有把 $\omega(t)$ 当常数。

## 17.2　一个正刻度可以用两份线性解造出来

**定理 17.2（正 Ermakov–Pinney 刻度的构造）。** 取原方程的两份实解 $u,v$，Wronskian $W=u\dot v-\dot u v\ne0$。若
$$
G=\begin{pmatrix}a&b\\b&c\end{pmatrix}
$$
是正定矩阵，并且 $(ac-b^2)W^2=1$，则
$$
\rho(t)=\sqrt{a u(t)^2+2b u(t)v(t)+c v(t)^2}
\tag{17.5}
$$
在共同定义区间处处为正，满足 $\ddot\rho+\omega^2\rho=\rho^{-3}$。给定任何 $\rho(t_0)=r_0>0,\dot\rho(t_0)=s_0$，都可用合适的线性解达到这组初值。

**证明。** $W' =u\ddot v-\ddot u v=0$，所以非零 $W$ 在整个区间保持，尤其 $u,v$ 不会同时为零。写 $X=(u,v)^{\mathsf T}$，取 $T=G^{1/2}X$，则 $\rho=\|T\|>0$ 且 $\ddot T=-\omega^2 T$。对范数两次求导有
$$
\ddot\rho+\omega^2\rho
=\frac{\|T\|^2\|\dot T\|^2-(T\cdot\dot T)^2}{\rho^3}
=\frac{\det(T,\dot T)^2}{\rho^3}
=\frac{(ac-b^2)W^2}{\rho^3}.
$$
第二个等号是二维行列式与内积的恒等式。要达到给定初值，取 $G=I$，给线性方程的初值
$$
u(t_0)=r_0,\quad \dot u(t_0)=s_0,\quad
v(t_0)=0,\quad \dot v(t_0)=1/r_0 .
$$
此时 $W=1$，且由 $\rho=\sqrt{u^2+v^2}$ 在 $t_0$ 的值与导数正好得到 $r_0,s_0$。

**例 17.3（随时间变频仍有一个精确的旋转时间）。** 在 $t>-1$ 取 $\omega(t)^2=5/[4(1+t)^2]$。$\rho=\sqrt{1+t}$ 时
$\ddot\rho=-\tfrac14(1+t)^{-3/2}$，所以 $\ddot\rho+\omega^2\rho=(1+t)^{-3/2}=\rho^{-3}$。若 $t_0=0$，新时间是 $\tau=\log(1+t)$；此时常系数的旋转不发生在原有的线性时间上。曲线半径在 $(Q,P)$ 中固定，而 $(q,p)$ 中相同的 $I_\rho$ 等值椭圆随 $\rho,\dot\rho$ 改变。下一章将选择一份容易读出的近似刻度，用其缺陷直接控制缓变振子的作用量。

## 习题

<div data-mb-exercise="ch17-ex01">

**习题 17.1。** 对常频 $\omega>0$，取常刻度 $\rho=\omega^{-1/2}$，计算 $Q,P,I_\rho,\tau$，核对它怎样还原常频振子的 $E/\omega$。

</div>

<div data-mb-exercise="ch17-ex02">

**习题 17.2。** 取 $\omega=1,u=\cos t,v=\sin t$，在 (17.5) 选 $G=\operatorname{diag}(2,1/2)$。对真解 $q=\cos t$，分别在 $t=0,\pi/2$ 算 $I_\rho$，说明所选刻度虽不恒定仍使这些读数相同。

</div>

<div data-mb-exercise="ch17-ex03">

**习题 17.3。** 仍在 $\omega=1$，改用 $u=2\cos t,v=3\sin t$。求 $W$，找一个对角正定的 $G$ 使 $\rho\equiv1$，并说明若取 $G=I$，缺陷为什么不为零。

</div>

<div data-mb-exercise="ch17-ex04">

**习题 17.4。** 对例 17.3 的频率，用 (17.2) 与新时间的旋转方程，写出满足 $q(0)=q_0,\dot q(0)=p_0$ 的显式 $q(t)$，并核对初值。

</div>

<div data-mb-exercise="ch17-ex05">

**习题 17.5。** 固定同一时刻，计算 $(q,p)\mapsto(Q,P)$ 的 Jacobian 行列式。若 $I_\rho=I_0>0$，求原相平面上所围面积与位置 $q$ 的最大绝对值；哪一个随时变刻度改变？

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
