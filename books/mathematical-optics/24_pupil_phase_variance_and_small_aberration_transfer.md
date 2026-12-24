# 第二十四章　光瞳相位差方差与小像差时的传递函数

圆孔或圆环的面积重叠只能计算光瞳振幅均匀且没有相位变化时的特征。一旦光瞳上各位置携带不同的相位，重叠区内的贡献就需要按复数相加，某些部分可能抵消另一些部分。上一章的几何面积仍然有用，因为它能给出具有同一振幅支持的传递上界；但在面积之外，一个自然的量是重叠内部相位差的离散程度。本章在理想标量非相干摄影成像模型内，推导这一量怎样出现在小相位扰动的调制传递中，并区别于中心点强度的相位方差。

## 24.1 固定振幅，只让相位变化

设无相位光瞳振幅 $W(\boldsymbol x)\ge0$、$W\in L^2(\mathbb R^2)$ 非零且具有紧支撑。令 $\varphi$ 为该支撑上的有界实相位函数，定义

$$
P_\varepsilon(\boldsymbol x)=W(\boldsymbol x)e^{\mathrm i\varepsilon\varphi(\boldsymbol x)},
\qquad \varepsilon\in\mathbb R.
$$

相位以弧度为单位，$\varepsilon$ 表示数学上的扰动尺度。在第七章的符号约定下，令 $\boldsymbol d=\Gamma\boldsymbol\nu$，得到

$$
H_\varepsilon(\boldsymbol d)
=\frac{\int W(\boldsymbol x)W(\boldsymbol x+\boldsymbol d)
e^{\mathrm i\varepsilon[\varphi(\boldsymbol x)-\varphi(\boldsymbol x+\boldsymbol d)]}\,d\boldsymbol x}
{\int W^2}.
$$

分母与 $\varepsilon$ 无关，因为改变相位不改变 $L^2$ 模平方。无相位时令 $H_0(\boldsymbol d)$ 表示同一振幅支持的传递函数，必非负。若 $H_0(\boldsymbol d)=0$，重叠加权积分为零，因振幅权非负，被积振幅乘积几乎处处为零，故 $H_\varepsilon(\boldsymbol d)=0$ 对所有 $\varepsilon$ 成立。后面只讨论 $H_0(\boldsymbol d)>0$ 的位移。

在这种位移下可定义重叠概率测度

$$
d\mu_{\boldsymbol d}(\boldsymbol x)
=\frac{W(\boldsymbol x)W(\boldsymbol x+\boldsymbol d)\,d\boldsymbol x}
{\int W(\boldsymbol z)W(\boldsymbol z+\boldsymbol d)\,d\boldsymbol z},
\qquad
D_{\boldsymbol d}(\boldsymbol x)=
\varphi(\boldsymbol x)-\varphi(\boldsymbol x+\boldsymbol d).
$$

于是归一化比值具有简明的期望形式

$$
\frac{H_\varepsilon(\boldsymbol d)}{H_0(\boldsymbol d)}
=\mathbb E_{\mu_{\boldsymbol d}}e^{\mathrm i\varepsilon D_{\boldsymbol d}}.
$$

当振幅是某区域的指标函数时，$\mu_{\boldsymbol d}$ 就是在几何重叠区上取均匀概率；非均匀振幅时它却不是简单的面积平均。权重由两个移位振幅的乘积确定。

## 24.2 三角不等式和精确取等条件

**命题 24.1（固定振幅的调制传递上界）。** 对任意 $\varepsilon,\boldsymbol d$，有

$$
|H_\varepsilon(\boldsymbol d)|\le H_0(\boldsymbol d).
$$

若 $H_0(\boldsymbol d)>0$，上界取等当且仅当
$e^{\mathrm i\varepsilon D_{\boldsymbol d}}$ 在 $\mu_{\boldsymbol d}$ 下几乎处处为同一个单位模复数。

**证明。** 由上一节的期望表示，被积复数模恒为一，故期望的模不大于一。为了严格判断等号，令 $Z=e^{\mathrm i\varepsilon D_{\boldsymbol d}}$，有

$$
\mathbb E|Z-\mathbb EZ|^2
=\mathbb E|Z|^2-|\mathbb EZ|^2=1-|\mathbb EZ|^2.
$$

因此期望模为一等价于左端非负积分为零，即 $Z$ 几乎处处等于其期望，且该期望单位模。反向结论直接成立。无重叠时两边都为零。$\square$

例如光瞳相位为 $\varphi(\boldsymbol x)=c+\boldsymbol b\cdot\boldsymbol x$ 时，相移差恒为 $-\boldsymbol b\cdot\boldsymbol d$，故

$$
H_\varepsilon(\boldsymbol d)=H_0(\boldsymbol d)
e^{-\mathrm i\varepsilon\boldsymbol b\cdot\boldsymbol d}.
$$

反差不变，但条纹相位发生线性变化；从 Fourier 平移公式看，点扩散图像的形状保持，只是位置平移。这与第七章对线性相位的计算一致。常数相位 $c$ 更会在相关中完全相消。因而只知道相位函数自身的最大变化并不能直接判断所有频率的 MTF 亏量。

## 24.3 小相位差时的方差展开

继续固定一个重叠为正的位移 $\boldsymbol d$，记

$$
m(\boldsymbol d)=\mathbb E_{\mu_{\boldsymbol d}}D_{\boldsymbol d},
\qquad
V(\boldsymbol d)=\operatorname{Var}_{\mu_{\boldsymbol d}}(D_{\boldsymbol d}).
$$

**定理 24.2（小相位扰动的调制传递）。** 当 $\varepsilon\to0$ 时，

$$
\frac{|H_\varepsilon(\boldsymbol d)|}{H_0(\boldsymbol d)}
=1-\frac{\varepsilon^2}{2}V(\boldsymbol d)+O(\varepsilon^4).
$$

并且复传递比可写成

$$
\frac{H_\varepsilon(\boldsymbol d)}{H_0(\boldsymbol d)}
=e^{\mathrm i\varepsilon m(\boldsymbol d)}
\left[1-\frac{\varepsilon^2}{2}V(\boldsymbol d)+O(\varepsilon^3)\right].
$$

在有界相位假设下，两个大 $O$ 常数都可选得与所有具有正重叠的位移无关。

**证明。** 将 $D$ 表示为重叠测度下随机变量 $D_{\boldsymbol d}$，令 $D'$ 为其独立同分布拷贝。则

$$
|\mathbb E e^{\mathrm i\varepsilon D}|^2
=\mathbb E e^{\mathrm i\varepsilon(D-D')}
=\mathbb E\cos(\varepsilon(D-D')).
$$

后一式成立是因为交换 $D,D'$ 会改变差的符号，正弦期望相消。利用 $\cos z=1-z^2/2+O(z^4)$ 以及
$\mathbb E(D-D')^2=2V(\boldsymbol d)$，得到

$$
|\mathbb E e^{\mathrm i\varepsilon D}|^2
=1-\varepsilon^2 V(\boldsymbol d)+O(\varepsilon^4).
$$

开平方并使用 $\sqrt{1+x}=1+x/2+O(x^2)$，得 MTF 的展开。另一方面将 $D$ 写成 $m+(D-m)$，对中心化随机变量的复指数展开；一次项的期望为零，二次项为 $-\varepsilon^2 V/2$，便得复值形式。因 $|D|\le2\|\varphi\|_\infty$，所有相关矩和 Taylor 余项均受固定常数控制，故所得误差估计关于位移一致。$\square$

平均的相位差主要出现在复数相位因子中；相位差的方差则决定反差的首个非零二阶损失。这是两种不同的影响。若 $V(\boldsymbol d)=0$，相位差在该重叠测度下为常数，事实上 MTF 对所有扰动幅度都严格不变，而不仅是二阶项消失。

## 24.4 一个可直接核对的矩形相位例子

取均匀矩形瞳孔，横向宽度为 $L$，纵向宽度为 $B$。考虑沿横轴的位移 $0<d<L$，相位函数取 $\varphi(x,y)=\beta x^2$，瞳孔的横向坐标为 $-L/2\le x\le L/2$。由于平移后的重叠区横向是 $[-L/2,L/2-d]$，重叠测度的横向边缘均匀，中心为 $-d/2$、宽度为 $L-d$。

相位差为

$$
D_d(x)=\beta x^2-\beta(x+d)^2=-2\beta d(x+d/2).
$$

由均匀分布方差，$m(d)=0$ 且

$$
V(d)=4\beta^2d^2\frac{(L-d)^2}{12}
=\frac{\beta^2d^2(L-d)^2}{3}.
$$

令 $\operatorname{sinc}(z)=\sin z/z$，且在零点取一。直接对均匀变量积分，还可得到完整的复传递比：

$$
\frac{H_\varepsilon(d)}{H_0(d)}
=\frac1{L-d}\int_{-(L-d)/2}^{(L-d)/2}
e^{-2\mathrm i\varepsilon\beta d u}\,du
=\operatorname{sinc}\big(\varepsilon\beta d(L-d)\big).
$$

当 $\varepsilon$ 小时，这个比值为实数且接近一；由 $\operatorname{sinc}(z)=1-z^2/6+O(z^4)$ 得到的二阶亏量正是
$\varepsilon^2\beta^2d^2(L-d)^2/6$，与方差定理一致。这里的可计算相位函数只为检验数学展开，不用于建立真实镜头的像差模型。

## 24.5 单个点的中心强度是另一种相位平均

第七章的归一化点扩散函数为像面振幅模平方除以固定光瞳平方范数，像面坐标原点对应 Fourier 变换在零频率的取值。若只比较原点亮度与相同振幅无相位点像的原点亮度，令

$$
S_{\rm ctr}(\varepsilon)=\frac{p_\varepsilon(0)}{p_0(0)}
=\left|\frac{\int W(\boldsymbol x)e^{\mathrm i\varepsilon\varphi(\boldsymbol x)}
d\boldsymbol x}{\int W(\boldsymbol x)\,d\boldsymbol x}\right|^2.
$$

分母 $\int W>0$，因为 $W$ 非负、非零、紧支撑并平方可积。定义整光瞳的振幅概率测度 $d\nu=W\,d\boldsymbol x/\int W$，则由同样的独立拷贝展开

$$
S_{\rm ctr}(\varepsilon)=1-\varepsilon^2\operatorname{Var}_{\nu}(\varphi)+O(\varepsilon^4).
$$

这里的权重是单个光瞳振幅 $W$，所平均的是光瞳相位 $\varphi$ 及其方差，并不是前面 MTF 的重叠振幅乘积权重与相位差。这种归一化中心强度比与通常所讨论的 Strehl 型峰值比相关，但若点扩散图形发生平移，中心强度就不一定是实际峰值。例如线性相位使真实点扩散形状仅平移，MTF 完全保持，原点强度却可能降低。要比较实际峰值时还需在相同归一化下找到峰的位置。两种可测量的量各有所指，不应相互替代。

## 习题

<div data-mb-exercise="ch24-ex01">

令 $\varphi(x,y)=c+b_1x+b_2y$。求任意位移处的相位差及传递比；说明该模型如何实现 MTF 不变但复传递相位改变。

</div>

<div data-mb-exercise="ch24-ex02">

假定某一固定非零重叠位移上，重叠测度下的相位差 $D$ 以相同概率取值 $-a,a$（$a>0$）。求精确 MTF 比值及二阶展开，并给出一个该比值为零的扰动幅度。

</div>

<div data-mb-exercise="ch24-ex03">

在第24.4节的矩形例子中令 $L=2,d=1,\beta=1$。求相位差分布的方差、精确 MTF 比值及其在 $\varepsilon=0$ 附近的二阶表达式。

</div>

<div data-mb-exercise="ch24-ex04">

均匀矩形瞳孔横向宽度为 $L$，相位函数 $\varphi(x,y)=\beta x^2$，横向坐标对称于零。计算整光瞳振幅测度下的相位均值、方差，求中心强度比的二阶展开。

</div>

<div data-mb-exercise="ch24-ex05">

对一个振幅光瞳，两个相位区域在整光瞳振幅测度下的质量分别为 $3/4,1/4$，相位值分别为零和 $\pi$，取 $\varepsilon=1$。求中心点强度比。说明若只统计两区域的几何面积，能否在不知道振幅权重时得到这一精确值。

</div>
