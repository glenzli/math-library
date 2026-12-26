# 第三章　随机振动的谱峰在哪里

截取一段平稳位移记录，把它与延后若干秒的同一条记录相比较。延迟改变时，两份记录的平均乘积随之变化。把这个相关函数分解成不同频率，可以看出哪个频率附近的位移贡献较大。本章将谱峰的位置和无噪声振子的自然频率逐一比较，并解释为何有时谱峰会落在零频。

## 3.1 平稳位移的时间相关

设从[第二章](02_stationary_covariance_and_energy.md)的不变分布出发，令 $P=\sigma^2/(4\gamma\omega_0^2)$。定义 $R_q(t)=\langle q_{s+t}q_s\rangle$，其中 $s$ 取到使两时刻非负。由时间齐次 Markov 演化和不变分布，这个函数与 $s$ 无关。平稳性及实数量乘法交换使 $R_q$ 是偶函数。

对 $t\ge0$，条件于时刻 $s$ 的状态，未来布朗增量具有均值零且独立，故
$$
R_q(t)=P(e^{tA})_{11}
=P[g'(t)+2\gamma g(t)] .
$$
第一式用同一时刻的 $\operatorname{Cov}(q,v)=0$，第二式来自初值为单位位移、零速度的确定解。特别地，欠阻尼时，$\nu=\sqrt{\omega_0^2-\gamma^2}>0$，所以
$$
R_q(t)=P e^{-\gamma|t|}
\left[\cos(\nu|t|)+\frac{\gamma}{\nu}\sin(\nu|t|)\right].
$$
相位中同时出现余弦与正弦。它与单位初速度的脉冲函数 $g$ 不同，起点满足 $R_q(0)=P$ 和 $R_q'(0)=0$。

## 3.2 由脉冲核求双边谱

采用角频率 $\Omega\in\mathbb R$，定义双边功率谱
$$
S_q(\Omega)=\int_{\mathbb R}R_q(t)e^{-i\Omega t}\,\mathrm dt .
$$
按这个约定，若 $S_q$ 也可积，则反演公式在零延迟处是 $R_q(0)=(2\pi)^{-1}\int_{\mathbb R}S_q(\Omega)\,\mathrm d\Omega$。

**定理 3.1（位移谱）。** 位移的平稳相关可积，且
$$
S_q(\Omega)=
\frac{\sigma^2}{(\omega_0^2-\Omega^2)^2+4\gamma^2\Omega^2}.
$$

**证明。** 将 $g$ 在负时间延拓为零。由第二章矩阵协方差积分，$t\ge0$ 时
$$
R_q(t)=\sigma^2\int_{\mathbb R}g(u+t)g(u)\,\mathrm du .
$$
由代换变量，右边为偶函数，故在所有实时间上成立。$g$ 指数衰减且在有限区间上有界，故可积。对相关函数取绝对值并积分，由 Fubini 定理受 $\sigma^2\|g\|_1^2$ 控制。将被积变量改为 $v=u+t$，就得到 $S_q(\Omega)=\sigma^2|\widehat g(\Omega)|^2$，其中 $\widehat g(\Omega)=\int_0^\infty g(t)e^{-i\Omega t}\,\mathrm dt$。

对 $g''+2\gamma g'+\omega_0^2g=0$ 作同样的积分变换。$g(0)=0$、$g'(0)=1$，且 $g,g'$ 在无穷远衰减。分部积分给出 $\widehat{g'}=i\Omega\widehat g$ 和 $\widehat{g''}=-1-\Omega^2\widehat g$，从而
$$
\widehat g(\Omega)=\frac{1}{\omega_0^2-\Omega^2+2i\gamma\Omega}.
$$
取模平方便得所求，且所得谱随 $|\Omega|$ 增大按 $|\Omega|^{-4}$ 衰减，故可积。$\square$

## 3.3 何时出现非零位移谱峰

把分母看作 $z=\Omega^2\ge0$ 的二次多项式，得到
$$
z^2+(4\gamma^2-2\omega_0^2)z+\omega_0^4.
$$
若 $\omega_0^2>2\gamma^2$，它在 $z=\omega_0^2-2\gamma^2$ 取得最小值。因此位移谱在两个对称的非零频率 $\Omega=\pm\sqrt{\omega_0^2-2\gamma^2}$ 达到最大。若 $\omega_0^2\le2\gamma^2$，则在 $z=0$ 取得唯一最小值，位移谱的最大值在零频。

例如 $\gamma=3\omega_0/4$ 时，脉冲响应仍有正弦因子，属于欠阻尼情形。然而 $2\gamma^2=9\omega_0^2/8>\omega_0^2$，位移谱在零频最高。一次脉冲是否会出现往复振荡，与持续激励下双边位移谱是否有非零峰值，是由两个不同不等式决定的。

## 习题

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 取 $\omega_0=2,\gamma=1,\sigma=2$。求位移谱的峰值角频率、峰值与零频谱值。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 说明欠阻尼但位移谱没有非零峰值的全部 $\gamma$ 取值区间。检验 $\gamma=3\omega_0/4$ 落在其中。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 在临界阻尼 $\gamma=\omega_0$ 时，用 $g(t)=te^{-\gamma t}$ 写出 $R_q(t)$，并核对它在 $t=0$ 的一阶导数。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 证明平稳速度的双边谱是 $S_v(\Omega)=\Omega^2 S_q(\Omega)$，并求它的峰值角频率和峰值，假设 $\sigma>0$、$\gamma>0$。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 分别求 $|\Omega|\to\infty$ 时 $\Omega^4 S_q(\Omega)$ 和 $\Omega^2 S_v(\Omega)$ 的极限，并由此判定两个双边谱的高频尾部是否可积。

</div>

[本章习题解答](SOLUTIONS.md#第三章)
