# 第二章　把竖直频率送入全纯的上侧延拓

Heisenberg 边界的 CR 方程有一项竖直导数，它的系数只依赖横向复坐标。把真实的竖直坐标换成 Fourier 频率后，导数变成一个频率因子，方程的解便可以写成整函数乘以 Gaussian。快速衰减的边界数据只能容许一种频率符号。这样把实坐标推进上半方向时，每个允许频率的贡献都会衰减，逐频写出的公式因而能在整个上侧域收敛，并在返回边界时恢复原函数。

## 2.1 约定竖直 Fourier 变换

令 $f\in\mathcal S(\mathbb R^3;\mathbb C)$，其中实坐标为 $x,y,t$、$z=x+iy$。Schwartz 条件指所有偏导数乘以任意多项式权重都保持有界。只在 $t$ 上变换，取

$$
\widehat f(z,\lambda)=\int_{\mathbb R}e^{-it\lambda}f(z,t)\,dt,
\qquad
f(z,t)=\frac1{2\pi}\int_{\mathbb R}e^{it\lambda}\widehat f(z,\lambda)\,d\lambda.
$$

这里用到 Schwartz 类上的一维 Fourier 反演。分部积分给出 $\widehat{\partial_t f}=i\lambda\widehat f$。微分可通过积分号，所以 $\widehat{\partial_{\bar z} f}=\partial_{\bar z}\widehat f$。另外，对任意非负整数 $A,B$，存在常数 $C_{A,B}$，使得

$$
|\widehat f(z,\lambda)|\le C_{A,B}(1+|z|)^{-A}(1+|\lambda|)^{-B}.
$$

确实，$\lambda$ 有界时直接从 $f$ 的 $t$ 可积界取得横向衰减，$|\lambda|\ge1$ 时在 $t$ 上分部积分 $B$ 次，得到 $|\lambda|^{-B}$ 与 $\partial_t^B f$ 的积分。两种 $t$ 积分可用 Schwartz 界 $C(1+|z|)^{-A}(1+|t|)^{-2}$ 统一控制。对横向导数也可使用同一论证。

## 2.2 每个频率上的方程

**命题 2.1（非正频率消失）。** 若 $f\in\mathcal S(\mathbb R^3;\mathbb C)$ 满足 $\bar Lf=(\partial_{\bar z}-iz\partial_t)f=0$，则对每个实数 $\lambda$，函数

$$
a_\lambda(z)=e^{\lambda|z|^2}\widehat f(z,\lambda)
$$

在整个 $\mathbb C$ 上全纯。若 $\lambda\le0$，则 $a_\lambda=0$，从而 $\widehat f(\cdot,\lambda)=0$。

**证明。** 变换方程时，$-iz\cdot i\lambda=\lambda z$，得到

$$
\partial_{\bar z}\widehat f+\lambda z\widehat f=0.
$$

由于 $\partial_{\bar z}|z|^2=z$，上式恰好使 $\partial_{\bar z}(e^{\lambda|z|^2}\widehat f)=0$。普通 Cauchy–Riemann 方程给出 $a_\lambda$ 是整函数。若 $\lambda\le0$，指数因子至多为一，所以横向 Schwartz 衰减使 $a_\lambda$ 有界且在 $|z|\to\infty$ 时趋零。Liouville 定理先给出常值，再由趋零得常值为零。$\square$

对 $\lambda>0$，$\widehat f$ 则由整函数乘以 $e^{-\lambda|z|^2}$ 给出。在所选 Fourier 约定下，正频率对应上侧域内的指数衰减。

## 2.3 上侧延拓与边界值

令 Siegel 域为 $\Omega=\{(z,w):\operatorname{Im}w>|z|^2\}$。其边界是第一章的 $M$，并有 $\overline\Omega=\{\operatorname{Im}w\ge|z|^2\}$。

**定理 2.2（Schwartz CR 数据的延拓）。** 设 $f\in\mathcal S(\mathbb R^3;\mathbb C)$ 满足 $\bar Lf=0$。则

$$
F(z,w)=\frac1{2\pi}\int_0^\infty a_\lambda(z)e^{i\lambda w}\,d\lambda
$$

在 $\overline\Omega$ 上绝对收敛，给出连续函数，且 $F$ 在 $\Omega$ 内全纯，满足边界条件 $F(z,t+i|z|^2)=f(z,t)$。这个延拓在全纯于 $\Omega$、连续于 $\overline\Omega$ 的函数中唯一。

**证明。** 写 $w=t+is$。对 $s\ge|z|^2$，

$$
|a_\lambda(z)e^{i\lambda w}|=|\widehat f(z,\lambda)|e^{-\lambda(s-|z|^2)}
\le C_{0,2}(1+\lambda)^{-2}\qquad(\lambda\ge0).
$$

右边的积分有限，所以积分绝对收敛，且尾部在闭域上一致趋零。$\widehat f$ 关于 $(z,\lambda)$ 连续，故由支配收敛得 $F$ 在闭域连续。

对每个固定的 $\lambda$，$a_\lambda(z)e^{i\lambda w}$ 联合全纯。将频率积分截到 $[0,R]$，其 Riemann 和在任意紧的内部多圆盘上按联合连续性一致逼近截断积分。每个 Riemann 和全纯。局部一致极限保持全纯性，可由在较大多圆盘上对每个变量迭代 Cauchy 积分公式，再在较小多圆盘展开收敛级数见出。故截断积分全纯，再由尾部一致收敛得完整积分全纯。

在 $w=t+i|z|^2$ 代入后，$e^{-\lambda|z|^2}$ 恰好抵消 $a_\lambda$ 定义中的指数因子，故

$$
F(z,t+i|z|^2)=\frac1{2\pi}\int_0^\infty\widehat f(z,\lambda)e^{it\lambda}\,d\lambda=f(z,t).
$$

最后一步由命题 2.1 及 Fourier 反演。若两个连续延拓有相同迹，令 $H$ 为其差。固定 $z$，$w\mapsto H(z,w)$ 在上半平面 $\operatorname{Im}w>|z|^2$ 全纯，并连续地在边界直线上取零。平移到实轴后，Schwarz 反射定理使它跨过实轴全纯。恒等定理给出它在上半平面恒零，因为延拓在实轴的一个区间上为零。对每个 $z$ 都如此，故两个延拓相同。$\square$

更具体地，令 $w=t+i(|z|^2+h)$（$h\ge0$）。延拓的竖直 Fourier 积分在这个高度把原数据的正频率乘以 $e^{-\lambda h}$。因此可直接估计 $h\downarrow0$ 的边界误差，并能逐项观察各频率在上侧如何衰减。

## 习题

<div data-mb-exercise="cr-02-single-mode">

**2.1　单个竖直频率。** 对整数 $m\ge0$、实数 $\lambda$，令 $u(z,t)=z^m e^{i\lambda t-\lambda|z|^2}$，直接验证 $\bar Lu=0$ 并给出其环境全纯函数。比较 $\lambda>0$、$\lambda<0$ 时横向模长的增长，说明单一振荡模式是否属于整个 $\mathbb R^3$ 上的 Schwartz 类。

</div>

<div data-mb-exercise="cr-02-positive-frequency-packet">

**2.2　一个非零的 Schwartz CR 数据。** 取非零非负 $\chi\in C_c^\infty((1,2))$，令

$$
f(z,t)=\frac1{2\pi}\int_1^2 \chi(\lambda)z\,e^{i\lambda t-\lambda|z|^2}\,d\lambda.
$$

证明它是非零 Schwartz CR 函数，并写出定理 2.2 给出的全纯延拓。

</div>

<div data-mb-exercise="cr-02-uniform-boundary-rate">

**2.3　量化竖直边界极限。** 在定理 2.2 的条件下，证明存在有限常数 $C_f$，使所有 $h>0$ 都有

$$
\sup_{z,t}|F(z,t+i(|z|^2+h))-f(z,t)|\le C_f h.
$$

给出 $C_f$ 的一个 Fourier 积分表达式。

</div>

<div data-mb-exercise="cr-02-real-boundary-data">

**2.4　实值边界数据的频率对称性。** 设 $f$ 满足定理 2.2，且处处取实值。用 $\widehat f(z,-\lambda)=\overline{\widehat f(z,\lambda)}$ 与非正频率消失，证明 $f$ 恒为零。

</div>

<div data-mb-exercise="cr-02-negative-frequency-packet">

**2.5　只在竖直方向的衰减不够。** 取非零非负 $\chi\in C_c^\infty((-2,-1))$，定义

$$
u(z,t)=\frac1{2\pi}\int_{-2}^{-1}\chi(\lambda)e^{i\lambda t-\lambda|z|^2}\,d\lambda.
$$

证明对每个固定 $z$，$u(z,\cdot)$ 都是 Schwartz 函数，且 $u$ 满足 CR 方程。计算它的竖直频率支持，并用 $t=0$ 的下界说明它为什么不满足命题 2.1 的全空间 Schwartz 假设。

</div>
