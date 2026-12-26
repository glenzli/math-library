# 第一章　埋藏薄层怎样把密度图变成上方的重力数据

同一张薄层密度图上，宽缓的起伏和密集的正负条纹都会改变上方的重力场。若把高度抬高，密集条纹会比宽缓起伏消失得快。要算清这个差别，可以把水平图样分解成 Fourier 模态，在每个模态中求竖直方向的 Poisson 方程，并用薄层处的跳跃条件定下外部场的系数。

## 1.1　归一化的薄层模型

水平坐标取 $x=(x_1,x_2)\in\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$，以归一化测度 $dx/(2\pi)^2$ 作积分；$z$ 是向上的坐标。给定深度 $d>0$，面密度异常 $\sigma$ 放在 $z=-d$。它可以有正有负，并具有零水平平均值。取 $\sigma\in L^2_0(\mathbb T^2)$，下标 $0$ 表示零平均。长度与位势均用固定尺度归一，把引力常数吸收在源的系数中，取

$$
(\partial_z^2+\Delta_x)U=\sigma(x)\delta(z+d).
\tag{1.1}
$$

这里的符号对应加速度 $-\nabla U$。观测区域取 $z\ge0$，定义归一化数据 $y(z)=2\partial_z U(\cdot,z)$，即向下加速度分量的两倍。各水平 Fourier 模态记为

$$
\widehat f(k)=\int_{\mathbb T^2}f(x)e^{-ik\cdot x}\,\frac{dx}{(2\pi)^2},
\qquad k\in\mathbb Z^2,\qquad q_k=|k|=\sqrt{k_1^2+k_2^2}.
$$

这里用的是角波数。Parseval 等式将 $\|f\|_2^2$ 写成 $\sum_k|\widehat f(k)|^2$。零平均使 $\widehat\sigma(0)=0$，并取位势的零模为零。

## 1.2　薄层处匹配位势，并让法向导数跳跃

**定理 1.1（薄层的外部 Fourier 模态）。** 要求每个非零水平模态在两个竖直无穷远处衰减，则 (1.1) 有唯一满足上述零模约定的解。对 $k\ne0$，

$$
\widehat U(k,z)=-\frac{\widehat\sigma(k)}{2q_k}\,e^{-q_k|z+d|},
\qquad
\widehat{y(z)}(k)=e^{-q_k(z+d)}\widehat\sigma(k)\quad(z\ge0).
\tag{1.2}
$$

**证明。** 在 Fourier 模态 $k$ 上，$\Delta_x$ 乘以 $-q_k^2$，故所求竖直系数 $u_k$ 满足

$$
u_k''-q_k^2u_k=\widehat\sigma(k)\delta(z+d).
$$

两侧离开薄层且衰减的解分别是 $C_+e^{-q_k(z+d)}$ 与 $C_-e^{q_k(z+d)}$。如果位势跳跃，$u_k''$ 将含有值为 $[u_k]\delta'(z+d)$ 的一项。右侧只含 $\delta$，所以 $C_+=C_-=C$。剩余的 Dirac 项就是导数从下侧到上侧的跳跃 $[u_k']=-2q_k C$，等于 $\widehat\sigma(k)$。这确定 $C$，也证明了逐模唯一性。对上侧解求导并乘二，得到数据公式。

对于一般的 $L^2_0$ 源，可以先取有限 Fourier 和再取极限。式 (1.2) 的位势乘子大小至多 $1/2$，故有限和按水平 $L^2$ 在所有 $z$ 上一致收敛；两侧的导数迹在 $L^2$ 中分别为 $\sigma/2$ 与 $-\sigma/2$。因而有限和的分布恒等式在与紧支测试函数配对后可以取极限，仍为 (1.1)。$\square$

零平均条件有具体作用：如果源的零模为 $\widehat\sigma(0)\ne0$，位势零模满足 $u_0''=\widehat\sigma(0)\delta(z+d)$。两侧分别有恒定斜率，若要求在两个无穷远都保持有界，就得令两个斜率均为零，却无法产生所需跳跃。

## 1.3　高度延拓是一个谱乘子

对 $a\ge0$，定义 $A_a$ 的 Fourier 乘子为 $e^{-a q_k}$（$k\ne0$）。于是 $y(z)=A_{z+d}\sigma$，并且对任意加高 $h\ge0$，

$$
y(z+h)=A_h y(z),\qquad A_{a+h}=A_hA_a,\qquad
\|A_h f\|_2\le e^{-h}\|f\|_2 .
\tag{1.3}
$$

最后一项用到了所有非零波数都满足 $q_k\ge1$。例如 $\sigma=2\cos x_1+\cos(2x_2)$ 时，

$$
y(z)=2e^{-(z+d)}\cos x_1+e^{-2(z+d)}\cos(2x_2).
$$

再提高 $h$，短波相对于长波的振幅比乘以 $e^{-h}$。位势与其各偏导数在外部也遵从同一高度乘子，因为求导只是在每个已知的外部模态上再乘一个常数。[UC San Diego，重力势场讲义，第 3 页](https://topex.ucsd.edu/geodynamics/15gravity2_1.pdf#page=3)

[第二章](02_exact_single_sheet_and_equivalent_sources.md)会由这个乘子讨论两类困难：在深度已知时精确反算会放大误差，而深度未知时连完整的无噪声外部场也可来自不同的薄层源。

## 习题

<div data-mb-exercise="single-five-wave-number-jump">

**1.1　检验一个斜向条纹的导数跳跃。** 取 $d=1$、$\sigma(x)=C\cos(3x_1+4x_2)$。求 $U$、薄层处的两侧 $\partial_zU$ 迹以及高度 $z=2$ 的数据。

</div>

<div data-mb-exercise="nonzero-zero-mode-affine-potential">

**1.2　非零平均需要哪种竖直背景。** 单独考虑 $u_0''=c\,\delta(z+d)$，$c\ne0$。求出一个特解及其上侧导数，再证明不存在两端都保持有界的解。

</div>

<div data-mb-exercise="two-mode-upward-continuation">

**1.3　比较两个波数的衰减。** 若 $y(0)=\cos x_1+3\sin(2x_2)$，求 $y(\log2)$ 的两项振幅和 $L^2$ 范数平方。

</div>

<div data-mb-exercise="sharp-upward-continuation-norm">

**1.4　上延的不等式能否更强。** 固定 $h>0$，说明 (1.3) 中的常数 $e^{-h}$ 是最优的，并刻画非零函数什么时候取等。

</div>

<div data-mb-exercise="horizontal-and-vertical-field-norms">

**1.5　同一高度的两种导数范数。** 在任意 $z\ge0$，用 Fourier 系数证明 $\|\nabla_x U(\cdot,z)\|_2=\|\partial_z U(\cdot,z)\|_2$。再用只含 $\cos x_1$ 的源说明这两个场的大小在同一点上未必相同。

</div>

[查看习题解答](SOLUTIONS.md#第一章)
