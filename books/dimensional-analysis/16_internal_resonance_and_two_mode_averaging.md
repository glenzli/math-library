# 第十六章　两只自由振子恰成倍频，快振动为什么还能慢慢传递能量

弹簧没有外力和阻尼，不等于每个振动模态的能量各自不变。若两个自然频率恰成二比一，低频振动的平方带来的倍频成分，可以一直与高频模态合拍。反过来，高频和低频的乘积也含有原低频。这里从无量纲的两个保守振子出发，把真正留在慢方程中的项挑出来，再说明这一近似对原方程可以保证多久。

## 16.1　把两个位置的快相位各自转掉

以频率较低的一支为时间单位，取基频 $\omega_1=1,\omega_2=2$，正则坐标为 $(q_1,p_1,q_2,p_2)$。考虑抽象 Hamiltonian
$$
H_\epsilon=\frac12(p_1^2+q_1^2)+\frac12(p_2^2+4q_2^2)
+\epsilon\left[\kappa q_1^2q_2+\sigma\,\frac{p_2^2+4q_2^2}{4}\right],
\qquad 0<\epsilon\ll1 .
\tag{16.1}
$$
$\kappa,\sigma$ 是固定实数。第一项扰动是弱的内部耦合；若关掉耦合，第二项把高频支的自然频率改为 $2+\epsilon\sigma$。这与[第十三章](13_parametric_resonance_and_floquet_multipliers.md)外界按节拍改变同一只振子的刚度不同：这里总 Hamiltonian 没有显含时间。

取
$$
z_j=\frac{\sqrt{\omega_j}q_j+i p_j/\sqrt{\omega_j}}{\sqrt2},\qquad
q_j=\frac{z_j+\bar z_j}{\sqrt{2\omega_j}},\qquad
w_j=e^{i\omega_j t}z_j,\qquad T=\epsilon t .
$$
则未扰动能量为 $|z_1|^2+2|z_2|^2$；复正则写法是 $\dot z_j=-i\,\partial_{\bar z_j}H_\epsilon$，把 $z,\bar z$ 当作独立变量求形式偏导。这个符号可以直接由 $\dot q_j=H_{p_j}$、$\dot p_j=-H_{q_j}$ 代入验算。旋转坐标消掉线性快项，剩下的 $w$ 方程是对慢时间 $T$ 由下式产生：
$$
K(\theta,w)=\sigma|w_2|^2+
\frac{\kappa}{4}(w_1e^{-i\theta}+\bar w_1e^{i\theta})^2
(w_2 e^{-2i\theta}+\bar w_2 e^{2i\theta}),\qquad \theta=T/\epsilon .
\tag{16.2}
$$

**命题 16.1（共振平均保留的 Hamiltonian）。** 令 $g=\kappa/4$。对一个快周期求平均，只留下
$$
\mathcal H(w)=\sigma |w_2|^2+g(w_1^2\bar w_2+\bar w_1^{\,2}w_2).
\qquad
\begin{cases}
w_1'=-2ig\,\bar w_1 w_2,\\
w_2'=-i\sigma w_2-ig w_1^2 .
\end{cases}
\tag{16.3}
$$
撇号指对 $T$ 求导，右侧是平均方程，而非原快方程的逐时刻等式。

**证明。** 先展开 $q_1^2q_2$：$q_1$ 的分母为 $\sqrt2$，$q_2$ 的分母为 $2$，合起来得到 (16.2) 的 $1/4$。在长式中 $w_1^2e^{-2i\theta}$ 乘以 $\bar w_2e^{2i\theta}$ 后相位抵消，其共轭项也一样。其他乘积都带非零整数频率，整周期平均为零。$\partial_{\bar w}$ 可与这个有限求和交换，再按复正则方程求导得到 (16.3)。若把基频 $2$ 换成 $3$，低频平方只有频率 $0,\pm2$，它们都不能消掉 $\pm3$，同一耦合的一阶平均就没有这两项。

## 16.2　近似适用于固定慢时间，并且有守恒量维持振幅

**定理 16.2（有限慢时间上的非线性平均误差）。** 固定初值 $w(0)$ 和 $L>0$。原方程在旋转坐标下的解 $w_\epsilon$，与同初值的平均方程解 $W$，在 $0\le T\le L$ 上满足
$$
\sup_{0\le T\le L}\|w_\epsilon(T)-W(T)\|\le C_L\epsilon
$$
当 $\epsilon$ 充分小。这里的常数可依赖初始振幅、固定参数和 $L$。

**证明。** 先在平均方程中令 $I_j=|w_j|^2$。直接计算
$$
I_1'=-4g\,\operatorname{Im}(w_1^2\bar w_2),\qquad
I_2'=2g\,\operatorname{Im}(w_1^2\bar w_2).
$$
所以 $J_0=I_1+2I_2$ 保持不变，平均解永远留在一个有界集；光滑性给全局解。取一个包含平均轨道且边界与之有正距离的大球，先在 $w_\epsilon$ 未离开该球的时间范围估计。

设 $F(\theta,w)$ 为 (16.2) 对应的向量场，$\bar F$ 为均值。周期原函数
$$
B(\theta,w)=\int_0^\theta [F(s,w)-\bar F(w)]\,ds
$$
与其关于 $w$ 的导数均在此球上一致有界。沿原轨道求 $\epsilon B(T/\epsilon,w_\epsilon(T))$ 的导数，得
$$
F(T/\epsilon,w_\epsilon)-\bar F(w_\epsilon)+
\epsilon D_w B(T/\epsilon,w_\epsilon)\,w_\epsilon' .
$$
在球内 $w_\epsilon'$ 也一致有界，故将非平均项从 $0$ 积到任意 $T\le L$，所得范数至多 $C\epsilon(1+L)$。两组积分方程作差，$\bar F$ 在球内 Lipschitz，由 Grönwall 不等式得所称 $C_L\epsilon$。取 $\epsilon$ 小到该界不够触及球边，就闭合了最初的停时限制。换回原时间，保证区间是 $0\le t\le L/\epsilon$；这不等价于解释原方程在任意长时间的能量交换。

平均模型的另一守恒量是 $\mathcal H$ 自己，因为 (16.3) 是自治 Hamilton 方程。$J_0$ 保持的是加权模态能量：一份高频作用量和两份低频作用量在这笔账里等重。单看一支的振幅，便会走错方向。

## 习题

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 展开 (16.2) 中三因子的乘积，只写出快频率为零的项及其系数。若改成 $\omega_2=3$，说明为何所有耦合项的快频率都不为零。

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 取 $g=1/4,\sigma=0$，在 $w_1=1,w_2=-i$ 时求 $I_1',I_2'$ 与 $J_0'$。两支的作用量是否必须以相同速度传递？

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 比较平均方程从 $w_1=0,w_2\ne0$ 和从 $w_1\ne0,w_2=0$ 起步的短时行为。假设 $g\ne0$，给出后一种初值下 $I_2(T)$ 的第一个非零量级与系数。

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 在平均 Hamiltonian (16.3) 下施加 $(w_1,w_2)\mapsto(e^{i\alpha}w_1,e^{2i\alpha}w_2)$。证明 $\mathcal H$ 不变，并从它的 Hamilton 方程直接验证 $\mathcal H$ 沿轨道常值；此处可按实正则变量或复变量计算。

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 对标量方程 $y'=-y+\cos(T/\epsilon)$，与平均方程 $Y'=-Y$ 给同初值。求 $y-Y$ 的精确解并证明其绝对值至多 $2\epsilon$。这个例子中无穷时间仍有统一界，是否使定理 16.2 的有限时间条件自动消失？

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
