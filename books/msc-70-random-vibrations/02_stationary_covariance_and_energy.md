# 第二章　随机力不停，振子的能量为何能平衡

振子的某一次读数仍然会持续变化，但重复实验得到的位移和速度分布可以在长时间后稳定下来。阻尼使早期的脉冲逐渐失去影响，新的随机脉冲仍进入系统。要把这个平衡量出来，可以分别求两个坐标的方差、它们的协方差，并用一条独立的能量账核对这些数字。也可以将阻尼降到零，看看同一条能量账还会不会给出有限的稳态值。

## 2.1 从暂态响应得到一个不变分布

沿用[第一章](01_transient_langevin_oscillator.md)的 $A,b,\sigma$。由于 $\gamma,\omega_0>0$，$e^{tA}$ 指数衰减，至多伴随一个一次多项式因子。因而矩阵积分
$$
\Sigma_\infty=\sigma^2\int_0^\infty e^{sA}b b^\top e^{sA^\top}\,\mathrm ds
$$
存在。确定核的 Itô 积分是高斯向量，因为它可由有限个独立正态增量的线性组合在均方意义下逼近，并且对应的均值和协方差都收敛。

**定理 2.1（唯一不变分布与协方差）。** 该随机振子存在唯一的不变分布，且为零均值高斯分布。其协方差为
$$
\Sigma_\infty=
\begin{pmatrix}
\sigma^2/(4\gamma\omega_0^2)&0\\
0&\sigma^2/(4\gamma)
\end{pmatrix}.
$$
对与后续布朗增量独立的任意初始概率分布，时刻 $t$ 的分布都在 $t\to\infty$ 时弱收敛于它。

**证明。** 对任意初值仍有定理 1.1 的表达。第一项 $e^{tA}X_0$ 逐样本趋零，后项为零均值高斯，协方差为 $\sigma^2\int_0^t e^{sA}bb^\top e^{sA^\top}\,\mathrm ds$，趋于 $\Sigma_\infty$。由高斯特征函数连续依赖协方差，这个随时间的分布趋于 $N(0,\Sigma_\infty)$。若初值独立地取该高斯分布，则协方差演化为
$$
e^{tA}\Sigma_\infty e^{tA^\top}
+\sigma^2\int_0^t e^{sA}bb^\top e^{sA^\top}\,\mathrm ds=\Sigma_\infty ,
$$
因为第一项是原积分从 $t$ 到无穷的部分。因此它不变，且任意不变分布都必须等于该弱极限。

对矩阵积分中去掉 $\sigma^2$ 的被积函数求导并积分，得到
$$
A\Sigma_\infty+\Sigma_\infty A^\top+\sigma^2bb^\top=0 .
$$
将 $\Sigma_\infty=\begin{pmatrix}P&C\\C&V\end{pmatrix}$ 代入，由左上角得 $2C=0$，由右下角得 $-2\omega_0^2 C-4\gamma V+\sigma^2=0$，由非对角元得 $V-\omega_0^2P-2\gamma C=0$。解得所述矩阵。$\square$

若过程从这个不变分布出发，任一时刻的 $(q_t,v_t)$ 都是同一正态向量，而且它们的协方差为零，因而同一时刻独立。不同时间的读数仍可能相关。第三章正用这样的时间相关计算谱。

## 2.2 功与耗散的独立核对

以单位质量计，机械能为
$$
\mathcal E_t=\frac12(v_t^2+\omega_0^2q_t^2).
$$

**命题 2.2（平均能量收支）。** 若初始二阶矩有限，则
$$
\frac{\mathrm d}{\mathrm dt}\langle\mathcal E_t\rangle
=-2\gamma\langle v_t^2\rangle+\frac{\sigma^2}{2},
$$
其中 $\langle\cdot\rangle$ 表示期望。若取平稳分布，平均动能和平均势能各为 $\sigma^2/(8\gamma)$。

**证明。** 对 $\mathcal E_t$ 套 Itô 公式。位移的微分项为 $\omega_0^2q_tv_t\,\mathrm dt$，速度的漂移贡献为 $-\omega_0^2q_tv_t\,\mathrm dt-2\gamma v_t^2\,\mathrm dt$，两项含回复力的功相消。速度的二阶变差项为 $\tfrac12\sigma^2\,\mathrm dt$，随机功为 $\sigma v_t\,\mathrm dW_t$。线性响应给出有限时间区间上的有限二阶矩，因而该随机积分的期望为零，得到平均式。在平稳分布中，由定理 2.1，$V=\omega_0^2P=\sigma^2/(4\gamma)$，代入动、势能即可。$\square$

若指定温度参数 $T>0$，在本书无量纲单位中取 $\sigma^2=4\gamma T$，则两个平均能量各为 $T/2$。若保持噪声强度不变，只增大阻尼，平稳方差会降低。两种实验控制的是不同的参数。

## 2.3 阻尼为零时发生什么

若暂时令 $\gamma=0$ 而仍有 $\sigma>0$，单位脉冲响应为 $g(t)=\sin(\omega_0 t)/\omega_0$，速度方差从确定初值出发为
$$
\sigma^2\int_0^t\cos^2(\omega_0s)\,\mathrm ds
=\sigma^2\left[\frac t2+\frac{\sin(2\omega_0t)}{4\omega_0}\right].
$$
它随时间无界增长。平均能量式此时也只有正的注入项 $\sigma^2/2$，从有限二阶矩的初值不能得到不变的能量平均。这给出一个直接的边界反例，说明平稳协方差公式依赖阻尼为正。

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 取 $\gamma=2,\omega_0=3,\sigma=6$。求平稳位移方差、速度方差、协方差和平均总机械能。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 设初始数据为确定值。写出暂态协方差矩阵对时间的初始导数，并分别解释位移和速度的方差初始斜率。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 从一个平稳模型把阻尼参数 $\gamma$ 加倍，保持 $\omega_0$ 不变。分别计算固定 $\sigma$ 与固定 $T=\sigma^2/(4\gamma)$ 时，新旧平稳位移方差的比。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 对 $\gamma=0,\omega_0>0,\sigma>0$ 的模型，用平均能量方程证明没有具有有限二阶矩的不变分布。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 在平稳情形取 $\sigma^2=4\gamma T$。证明对 $E_0\ge0$ 有 $\mathbb P(\mathcal E_t>E_0)=e^{-E_0/T}$。提示先将 $v_t,\omega_0 q_t$ 标准化，再在二维正态密度上使用极坐标。

</div>

[本章习题解答](SOLUTIONS.md#第二章)
