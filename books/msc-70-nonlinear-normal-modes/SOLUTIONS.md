# 习题解答

## 第一章

<div data-mb-solution="nonlinear-modes-01-initial-answer" data-mb-for="nonlinear-modes-01-initial">

**1.1** 正交变换给 $u=1,v=0$ 米，两个模态速度亦为零。因 $v$ 的状态为零，定理 1.2 保证同向运动。能量为 $(4/2)\cdot1^2+(2/4)\cdot1^4=5/2$ 焦耳。$\ddot u=-(4+2)/2=-3$、$\ddot v=0$ 米每平方秒，经逆变换得两个滑块初加速度都是 $-3/\sqrt2$ 米每平方秒。

</div>

<div data-mb-solution="nonlinear-modes-01-bounds-answer" data-mb-for="nonlinear-modes-01-bounds">

**1.2** 因所有能量项非负，$k_su^2\le2E$、$k_av^2\le2E$、$m\dot u^2\le2E$、$m\dot v^2\le2E$。分别得 $\sqrt{2E/k_s}$、$\sqrt{2E/k_a}$、$\sqrt{2E/m}$、$\sqrt{2E/m}$ 的上界。$E=0$ 时这四个量都必须为零，且该零状态确实属于模型。

</div>

<div data-mb-solution="nonlinear-modes-01-swap-answer" data-mb-for="nonlinear-modes-01-swap">

**1.3** 按定义，交换使 $u,\dot u$ 不变而 $v,\dot v$ 取反。把 $(u,-v)$ 代回，第一个方程右边含 $v^2$，不变，第二个方程的每项关于 $v$ 都是奇函数，整体反号；左边 $\ddot u$ 不变而 $\ddot v$ 反号，故仍满足两式。

</div>

<div data-mb-solution="nonlinear-modes-01-asymmetry-answer" data-mb-for="nonlinear-modes-01-asymmetry">

**1.4** 新的 $v$ 力多出 $-\delta u$。当 $u=A$、$v=0$ 时，原方程的 $v$ 力为零，新加项给 $\ddot v=-\delta A/m\ne0$。换 $v$ 的符号时 $\delta uv$ 也换符号，势不再由这种反射保持，同向轴不能维持一般初始状态。

</div>

<div data-mb-solution="nonlinear-modes-01-superposition-answer" data-mb-for="nonlinear-modes-01-superposition">

**1.5** 两单轴解的和给出的初加速度是 $(-(k_sA+\alpha A^3)/m,-(k_aB+\beta B^3)/m)$。但把 $(A,B)$ 代入原方程的初加速度，还要加 $(-\gamma AB^2/m,-\gamma A^2B/m)$。由于 $\gamma>0$ 且 $AB\ne0$，两者不相等。所以相加之曲线虽然从正确初态出发，却不是原方程的解。

</div>

## 第二章

<div data-mb-solution="nonlinear-modes-02-linear-answer" data-mb-for="nonlinear-modes-02-linear">

**2.1** $\eta=0$ 时被积函数为 $1/\sqrt{k}$，故 $T=4\sqrt{m/k}\cdot\pi/2=2\pi\sqrt{m/k}$。$\ddot y+(k/m)y=0$ 的初值解可直接验为 $y=A\cos(\sqrt{k/m}\,t)$。$A>0$ 时第一次回到位置 $A$、速度零的正时刻为 $2\pi\sqrt{m/k}$，与积分一致。

</div>

<div data-mb-solution="nonlinear-modes-02-bounds-answer" data-mb-for="nonlinear-modes-02-bounds">

**2.2** 积分分母内的量介于 $k+\eta A^2/2$ 与 $k+\eta A^2$ 之间。取倒平方根并乘以积分区间长度，得
$$
\frac{T_0}{\sqrt{1+\eta A^2/k}}\le T(A)
\le\frac{T_0}{\sqrt{1+\eta A^2/(2k)}}.
$$
若 $\eta>0$、$A>0$，则对 $0<\theta<\pi/2$，$0<\sin^2\theta<1$，两个点态界在这一正长度区间上都严格，故两个积分界严格。

</div>

<div data-mb-solution="nonlinear-modes-02-frequency-answer" data-mb-for="nonlinear-modes-02-frequency">

**2.3** 令 $c=3\eta/(8k)$。由 $T=T_0(1-cA^2+O(A^4))$，取倒数使用 $1/(1+s)=1-s+O(s^2)$，得到
$$
\Omega(A)=\sqrt{k/m}\left(1+\frac{3\eta}{8k}A^2+O(A^4)\right).
$$
$\eta>0$ 时，最早的非零振幅修正为正，频率向上偏移。

</div>

<div data-mb-solution="nonlinear-modes-02-cross-term-answer" data-mb-for="nonlinear-modes-02-cross-term">

**2.4** 横向方程为 $\ddot\zeta+(4+3U(t)^2)\zeta=0$。在转折点 $|U|=1$ 米，系数为 $7$ 每平方秒；过零点系数为 $4$ 每平方秒。同向轨迹满足 $m\ddot U+k_sU+\alpha U^3=0$，没有 $\gamma$；固定其他参数和轴上初值，改变 $\gamma$ 不改变周期。

</div>

<div data-mb-solution="nonlinear-modes-02-halving-answer" data-mb-for="nonlinear-modes-02-halving">

**2.5** 按定理 2.1，模态从 $A$ 释放，于 $T/2=2\tau$ 到达 $-A$ 且速度为零。$-U(t)$ 与 $U(t+T/2)$ 都满足同一奇恢复力的方程，并有相同初值 $(-A,0)$；由该定理证明中的唯一性，二者相等。$\gamma=0$ 时，令 $\nu=\sqrt{k_a/m}$，有
$$
\zeta(t)=z_0\cos(\nu t)+\frac{z_1}{\nu}\sin(\nu t).
$$
横向方程的系数是常数，每一个正数都是它的周期，所以其系数没有最小正周期；这与某个非零横向解本身的最小周期并不矛盾。

</div>
