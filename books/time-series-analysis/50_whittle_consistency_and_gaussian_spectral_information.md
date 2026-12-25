# 第五十章　只近似边界，为什么仍能估对谱参数

单个周期图读数即使在样本增大后也会跳动，但高斯频域似然汇总了整段频率。参数正确时，汇总量在各频率上的平均和波动有什么尺度？本章先由谱的对比函数证明频域最小化确实指向真实参数，再直接把高斯得分写成二次型，不把真实时间段的傅里叶坐标误当成独立，从而得到谱信息和渐近协方差。

## 50.1　频域目标的平均有唯一的正确位置

假设实值均值零高斯平稳过程的谱是 $f_{\theta_0}$。参数 $\theta$ 属于紧集 $\Theta\subset\mathbb R^p$，真值 $\theta_0$ 为内点；谱关于 $(\theta,\omega)$ 连续，实且偶，统一满足 $0<c\le f_\theta(\omega)\le C$。此外假定可识别，即 $f_\theta=f_{\theta_0}$ 几乎处处只在 $\theta=\theta_0$ 时发生。先要求真实协方差 $\gamma_0$ 满足 $\sum_h|h|\,|\gamma_0(h)|<\infty$；其它候选的循环阵可以直接由格点特征值 $f_\theta(\omega_j)$ 定义。

**定理 50.1（Whittle 一致性）。** 在这些假设下，任何可测的 Whittle 最小化参数 $\widehat\theta_n$ 依概率趋于 $\theta_0$。

**证明。** 用 $T_0$ 表示真实的样本协方差、$C_0$ 表示真实谱的循环替代、$C_\theta$ 表示候选循环阵。上一章给 $\|T_0-C_0\|_*=O(1)$。由于 $E[X^\mathsf{T}C_\theta^{-1}X]=\operatorname{tr}(C_\theta^{-1}T_0)$，且 $\|C_\theta^{-1}\|_{\mathrm{op}}\le1/c$ 一致成立，这个迹除以 $n$ 后用 $C_0$ 替换 $T_0$，误差一致为 $O(1/n)$。此时两个矩阵共用 Fourier 坐标，Riemann 和的极限为归一化目标
$$
 L(\theta)=\frac12\int_{\mathbb T}\left[\log f_\theta(\omega)
              +\frac{f_{\theta_0}(\omega)}{f_\theta(\omega)}\right]\,dm(\omega).
 \tag{50.1}
$$
由共同连续性和紧性，Riemann 和对 $\theta$ 一致收敛。对固定 $\theta$，高斯二次型方差为 $2\operatorname{tr}[(T_0^{1/2} C_\theta^{-1} T_0^{1/2})^2]=O(n)$，故归一化的随机波动趋零。对整个参数集取有限网：$f_\theta^{-1}$ 的一致连续性控制相近参数的 $C_\theta^{-1}$ 算子范数之差，乘 $\|X\|^2/n=O_{\mathrm P}(1)$ 可在网点之间控制随机目标变化；期望项也有同样的连续性。于是 $\ell_W/n$ 在紧集上一致依概率趋于（50.1）。

令 $u=f_\theta/f_{\theta_0}$，则目标差的被积函数是 $\log u+u^{-1}-1$，非负且只在 $u=1$ 取零。由可识别性，$L$ 的唯一最小位置是真值；离开真值任一固定邻域都会留下正的目标差，结合一致收敛得到所述一致性。

## 50.2　得分的二次型极限及谱信息

在上一节条件外，要求 $f_\theta$ 的两阶参数导数存在且与 $\omega$ 共同连续（定义在 $\Theta$ 的某个邻域）。令
$$
 w(\omega)=\left.\nabla_\theta\log f_\theta(\omega)\right|_{\theta=\theta_0},\qquad
 \mathcal I=\frac12\int_{\mathbb T} w(\omega)w(\omega)^\mathsf{T}\,dm(\omega).
$$

**定理 50.2（高斯短记忆下的正态极限）。** 若 $\mathcal I$ 正定，则
$$
 \sqrt n(\widehat\theta_n-\theta_0)\Longrightarrow
  N_p(0,\mathcal I^{-1}).
 \tag{50.2}
$$

**证明。** 固定方向 $a\in\mathbb R^p$，令 $D_{n,a}$ 为傅里叶特征值等于 $a^\mathsf{T}w(\omega_j)/f_{\theta_0}(\omega_j)$ 的实对称循环阵。沿该方向的得分为
$$
 a^\mathsf{T}\nabla_\theta\ell_W(\theta_0)
   =\frac12\sum_j a^\mathsf{T}w(\omega_j)-\frac12 X^\mathsf{T}D_{n,a}X .
$$
循环替代下这两项的期望恰抵消；真实协方差与循环阵的核范数差为 $O(1)$，故真实得分期望也只是 $O(1)$。方差除以 $n$ 为
$\operatorname{tr}(D_{n,a}T_0D_{n,a}T_0)/(2n)$。依次将两个 $T_0$ 换成 $C_0$，用各算子范数一致有界和核范数误差，迹变化仅 $O(1)$。因此方差极限是 $a^\mathsf{T}\mathcal I a$。

直接在真实模型下将 $T_0^{1/2}D_{n,a}T_0^{1/2}$ 正交对角化。高斯二次型的中心化部分是一组独立标准正态平方减 1 的加权和。其系数在除 $\sqrt n$ 前统一有界；归一化后四阶矩总和为 $O(1/n)$。利用方差极限和 Lyapunov 条件得到沿 $a$ 的中心极限定理；$a=0$ 是平凡情形，Cramér–Wold 给多元得分极限。

将目标再微分一次，Hessian 的每个元素仍是一个确定的频率和与一个高斯二次型之和。其系数由 $\log f_\theta$ 与 $1/f_\theta$ 的二阶导数给出，在紧集上有界且一致连续，故上一节的核范数替换、Riemann 和及有限网论证同样给 $\nabla_\theta^2\ell_W/n$ 一致趋于 $\nabla^2L$。由（50.1）求导，在真值处所有乘 $1-f_{\theta_0}/f_\theta$ 的项消掉，剩下 $\nabla^2L(\theta_0)=\mathcal I$。一致性使最小化参数以趋于一的概率落在真值附近的内部球中，梯度在那里为零。沿真值至该估计的线段积分 Hessian，解得归一化估计误差是一阶得分的负值乘以 $\mathcal I^{-1}$，再用 Slutsky 便得到（50.2）。

正态近似在此使用了高斯二次型结构和有界谱。长记忆、未知均值的额外处理、谱接近零或非高斯过程不由这一证明直接覆盖。即使渐近有效，有限窗下的平均周期图仍是 Fejér 卷积而非原谱；[去偏 Whittle 方法](https://arxiv.org/abs/1605.06718)正是针对这一有限窗区别，而不是把傅里叶读数重新宣称为精确独立。

## 习题

[查看本章题解](SOLUTIONS.md#第五十章)

<div data-mb-exercise="ch50-ex01">

在白噪声谱 $f_\theta(\omega)=\theta>0$ 中，直接最小化（49.1）得到估计量，并用谱信息公式和独立高斯方差计算两种方式核对它的渐近方差。

</div>

<div data-mb-exercise="ch50-ex02">

取 $f_{\phi,\eta}(\omega)=e^\eta/|1-\phi e^{-i\omega}|^2$、$|\phi|<1$。将 $\partial_\phi \log f$ 展开成余弦级数，计算 $\phi$ 和 $\eta$ 的谱信息矩阵。为什么两者交叉项为零？

</div>

<div data-mb-exercise="ch50-ex03">

取 $f_\theta(\omega)=\exp(\theta^3\cos\omega)$、$\theta\in[-1,1]$、真值 $\theta_0=0$。证明可识别但谱信息为零。改用 $\eta=\theta^3$ 后，求原参数的非退化归一化及极限。

</div>

<div data-mb-exercise="ch50-ex04">

在定理 50.2 中写出固定方向得分的精确期望，用 $T_0-C_0$ 表示。说明为什么它可能非零，却不影响所证的 $\sqrt n$ 估计极限。

</div>

<div data-mb-exercise="ch50-ex05">

证明仅有 $\sum_h|\gamma_0(h)|<\infty$ 时，（49.2）的 $b_n/n\to0$。再证若 $\sum_h\sqrt{|h|}\,|\gamma_0(h)|<\infty$，则 $b_n/\sqrt n\to0$。按本章的证明，说明两个较弱条件分别足以保住哪一级结论。

</div>
