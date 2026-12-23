# 第十五章　非线性平均轨道及其加性涨落过程

如果所有快模式共享同一份非线性反馈，切换只改变外部推动，那么快链的累积扰动仍可像上一章那样先算出来。剩下的问题是：在一个随时间变化的平均轨迹附近，同样的扰动会不会被不同时刻的反馈放大或压小？这里不把非线性原方程贸然替换成一个扩散方程，而是先把误差除以正确尺度。只对这个缩放误差作线性化，才能说明高斯波动经过的是哪一组时变矩阵。

## 15.1 从连续的输入路径到连续的误差路径

沿用[第十四章](14_fast_markov_additive_functional_path_limits.md)的有限快链、中心观测与扩散矩阵 $D$。令 $F:\mathbb R^d\to\mathbb R^d$ 为 $C^1$，全局 Lipschitz 常数为 $L$，导数矩阵还具有全局 Lipschitz 常数 $K$。考虑
$$
\dot X_t^\varepsilon=F(X_t^\varepsilon)+b_{J_t^\varepsilon},
\qquad
\dot x_t=F(x_t)+\bar b,\qquad X_0^\varepsilon=x_0=x(0).
$$
两方程固定时间窗均有唯一连续绝对连续解：$b_i$ 有界，$F$ 全局 Lipschitz，逐段解或直接积分都给同一解。记 $Z^\varepsilon=(X^\varepsilon-x)/\sqrt\varepsilon$，$A(t)=DF(x_t)$。

**定理 15.1（非线性加性慢变量的路径涨落）。** 在每个固定 $[0,T]$ 上，$Z^\varepsilon$ 在一致拓扑下依分布收敛到线性随机方程
$$
dZ_t=A(t)Z_t\,dt+D^{1/2}dB_t,\qquad Z_0=0
$$
的连续解。这里的 $B$ 为上一章极限中的标准 Brownian 运动；原方程不含白噪声，也没有被宣称在任意长时间都能用此近似。

**证明。** 两原方程相减再积分得
$$
Z^\varepsilon(t)=W^\varepsilon(t)+\int_0^t
\frac{F(x_s+\sqrt\varepsilon Z^\varepsilon(s))-F(x_s)}{\sqrt\varepsilon}\,ds .
$$
用 $F$ 的 Lipschitz 界和 Gronwall 不等式，得 $\|Z^\varepsilon\|_\infty\le e^{LT}\|W^\varepsilon\|_\infty$。定义连续路径上的线性映射 $\mathcal T$：把 $w$ 送到唯一满足 $z(t)=w(t)+\int_0^t A(s)z(s)\,ds$ 的 $z$。这是线性积分方程，可由逐次迭代构造；对两个输入相减再用 Gronwall，映射的一致范数 Lipschitz 常数至多 $e^{LT}$。

将分子用导数积分展开，除以 $\sqrt\varepsilon$ 后，与 $A(s)Z^\varepsilon(s)$ 的差的范数至多 $(K/2)\sqrt\varepsilon|Z^\varepsilon(s)|^2$。因此再一次 Gronwall 给
$$
\|Z^\varepsilon-\mathcal T W^\varepsilon\|_\infty
\le \frac{KT}{2}e^{3LT}\sqrt\varepsilon\,\|W^\varepsilon\|_\infty^2.
$$
上一章的路径收敛使右边依概率趋零；连续映射定理给 $\mathcal T W^\varepsilon\Rightarrow \mathcal T(D^{1/2}B)$。加上趋零的误差仍有同一分布极限。最后积分形式辨认 $\mathcal T(D^{1/2}B)$ 恰为所述随机方程的解。

这里关键是驱动的状态依赖只出现于共享的 $F$。若改成各快模式各有一个不同的 $F_i$，中心化扰动本身将随慢位置改变，上一章固定状态观测的处理不能原样套用。

## 15.2 协方差沿平均轨道传播

**推论 15.2（协方差核）。** 令 $\Phi(t,s)$ 为 $\dot z=A(t)z$ 的状态转移矩阵。极限是中心高斯过程，且
$$
\mathbb E[Z_t Z_s^{\mathsf T}]
=\int_0^{t\wedge s}\Phi(t,u)D\Phi(s,u)^{\mathsf T}\,du .
$$
特别地，时刻 $t$ 的协方差 $C(t)$ 满足 $C'=A(t)C+CA(t)^{\mathsf T}+D,\ C(0)=0$。

**证明。** $U(t)=\Phi(t,0)$ 可逆，$U^{-1}$ 的导数为 $-U^{-1}A(t)$。对 $U(t)^{-1}Z_t$ 用乘积法则，确定性矩阵没有二次变差，漂移项相消。于是 $Z_t=\int_0^t\Phi(t,u)D^{1/2}dB_u$。被积函数是确定性的，故任意有限多个时刻的线性组合都是中心正态；交叉协方差由共用的积分时间 $0\le u\le t\wedge s$ 给出。对 $s=t$ 的积分求导，首项给 $D$，两侧的状态转移求导给其余两项。若 $A$ 常数，这正还原第十三章的固定时刻方差；这里还得到不同观察时点间的交叉相关。

## 习题

<div data-mb-exercise="ch15-ex01">

**习题 15.1。** 若 $F$ 为常向量，比较 $Z^\varepsilon$ 和 $W^\varepsilon$，写出极限过程的协方差核。

</div>

<div data-mb-exercise="ch15-ex02">

**习题 15.2。** 一维情形 $F(y)=-\lambda y$、$\lambda>0$，写出 $t\ge s$ 时的极限协方差，并求先取路径尺度极限后的 $t=s\to\infty$ 方差极限。

</div>

<div data-mb-exercise="ch15-ex03">

**习题 15.3。** 设 $F(y)=\cos y,\ \bar b=0,\ x(0)=\pi/2$。求平均轨道和它附近的极限涨落方程，指出为何原 $F$ 非线性而极限仍为高斯。

</div>

<div data-mb-exercise="ch15-ex04">

**习题 15.4。** 初值改成 $X_0^\varepsilon=x_0+\sqrt\varepsilon z_0^\varepsilon$，且确定性的 $z_0^\varepsilon\to z_0$。写出新的极限均值和协方差，并用同一论证说明它们如何得到。

</div>

<div data-mb-exercise="ch15-ex05">

**习题 15.5。** 令 $A=\begin{pmatrix}0&1\\0&0\end{pmatrix}$、$D=\operatorname{diag}(0,1)$。求 $C(t)$ 并判断 $t>0$ 时的秩。速率方差矩阵的秩是否必等于时刻方差的秩？

</div>
