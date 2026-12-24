# 第二十四章　未分辨随机星源的点扩散图像与亮度协方差

一个远处星群的每颗恒星未必都能在照片里分开。即使假设相机没有额外的光子噪声，图像也未必是完全光滑的面亮度，因为有限个不同亮度的点源经过了点扩散函数的叠加。在分析这样的随机图像时，平均亮度与空间亮度关联是两个不同的统计量。下面从一个有限周期视场上的独立随机星源模型出发，推导图像或像素的精确均值、协方差及 Fourier 功率，并区分光学点扩散对不同观测尺度的影响。

## 24.1 有限视场中的随机星源

将视场建模为边长分别为 $a,b>0$ 的二维周期矩形 $\mathbb T=[0,a)\times[0,b)$，面积 $A=ab$，所有坐标差在周期意义下理解。这一假设仅为避免边缘截断，并不假定实际星群或探测器是周期的。

设视场内星源总数 $N$ 服从均值 $\lambda A$ 的 Poisson 分布，其中 $\lambda>0$ 是单位面积的平均星源数。给定 $N=n$，取独立均匀位置 $X_1,\ldots,X_n\in\mathbb T$，及相互独立且与位置、总数独立的非负星源通量 $L_1,\ldots,L_n$。设

$$
m_1=\mathbb E L_1,\qquad m_2=\mathbb E L_1^2<\infty.
$$

为避免把亮度和物理距离混为一谈，这里的 $L_i$ 仅指抵达视场的未扩散总通量。每颗星源的点扩散函数（PSF）设为同一个非负函数 $h\in L^2(\mathbb T)$，且 $\int_\mathbb T h(x)\,dx=1$。定义随机亮度场

$$
I(x)=\sum_{i=1}^N L_i h(x-X_i).
$$

若 $N=0$，和按零计算。对可测像素区域 $D\subseteq\mathbb T$，记录的积分通量可写成

$$
J_D=\int_D I(x)\,dx=\sum_{i=1}^N L_i f_D(X_i),
\qquad
f_D(u)=\int_D h(x-u)\,dx.
$$

这里 $f_D(u)$ 是位于 $u$ 的星源经过扩散后落入该像素区域的通量比例。归一化保证 $0\le f_D\le1$，也保证整个视场积分等于 $\sum_iL_i$。

## 24.2 Poisson 随机和的一二阶量

先处理一般的受星源位置影响的响应函数。

**定理 24.1（随机星源的均值与协方差）。** 对实函数 $f,g\in L^2(\mathbb T)$，令 $J_f=\sum_i L_i f(X_i)$。则

$$
\mathbb EJ_f=\lambda m_1\int_\mathbb T f(u)\,du,\qquad
\operatorname{Cov}(J_f,J_g)=\lambda m_2\int_\mathbb T f(u)g(u)\,du.
$$

**证明。** 条件于 $N$，各个求和项独立同分布，单项均值为 $m_1 A^{-1}\int f$。再求 $N$ 的期望，得到第一式。对于乘积 $J_fJ_g$，展开并区分同一个星源的对角项和不同星源的非对角项。对角项的期望为

$$
\mathbb E[N]\frac{m_2}{A}\int fg=\lambda m_2\int fg.
$$

非对角项的期望为

$$
\mathbb E[N(N-1)]\frac{m_1^2}{A^2}\left(\int f\right)\left(\int g\right)
=\lambda^2m_1^2\left(\int f\right)\left(\int g\right),
$$

这里利用 Poisson 变量的二阶阶乘矩 $\mathbb E[N(N-1)]=(\lambda A)^2$，可直接由概率质量函数求和得到。后一个量恰等于两均值的乘积，减去即可得协方差。有限二阶矩和 Cauchy–Schwarz 保证诸积分存在。$\square$

协方差中的通量矩为 $m_2$，不是通量方差 $m_2-m_1^2$。即使星源通量全都相同，只要随机数目与位置仍然波动，图像也仍有空间涨落。

对像素区域 $D$，使用平移不改变周期积分，可得

$$
\int_\mathbb T f_D(u)\,du
=\int_D\int_\mathbb T h(x-u)\,du\,dx=|D|.
$$

因此

$$
\mathbb E J_D=\lambda m_1|D|,\qquad
\operatorname{Cov}(J_D,J_E)=\lambda m_2\int_\mathbb T f_D(u)f_E(u)\,du.
$$

即使两个像素区域 $D,E$ 没有空间重叠，只要同一星源的点扩散光斑可能同时向两边贡献，$f_Df_E$ 仍然可以为正，两个像素积分就可能正相关。

## 24.3 平移不变的亮度相关函数

对于固定图像位置 $x$，采用响应 $f(u)=h(x-u)$。由定理24.1，

$$
\mathbb EI(x)=\lambda m_1,
$$

而相隔 $\xi$ 的亮度值的协方差是

$$
C_I(\xi)=\operatorname{Cov}(I(x),I(x+\xi))
=\lambda m_2\int_\mathbb T h(v)h(v+\xi)\,dv.
$$

右边只依赖位移 $\xi$，说明随机图像的二阶统计平移不变。注意这是对不同随机星源实现的统计；一张固定星野图案通常不会在反复曝光之间不断重抽星源位置。

特别地，

$$
C_I(0)=\lambda m_2\|h\|_2^2,\qquad
\int_\mathbb T C_I(\xi)\,d\xi=\lambda m_2.
$$

第一式说明点扩散越分散，局部二阶量通常越小；最后一个积分则不因归一化点扩散的形状改变。如果 $h$ 完全均匀，$h=1/A$，亮度场处处相同，协方差仍为常数 $\lambda m_2/A$；这是所有点共同受到视场总通量涨落的结果，不是每个位置都有独立的噪声。

对于像素积分，上式也可重写为

$$
\operatorname{Cov}(J_D,J_E)=\int_D\int_E C_I(y-x)\,dy\,dx.
$$

其与响应函数形式等价，由 Tonelli 定理交换非负三重积分即得。这就把星源点扩散和像素区域积分这两种不同的模糊作用分离出来。

## 24.4 Fourier 模的协方差

用整数频率 $k=(k_1,k_2)\in\mathbb Z^2$ 记字符

$$
e_k(x)=\exp(2\pi\mathrm i(k_1x_1/a+k_2x_2/b)),
\qquad
\widehat f(k)=\frac1A\int_\mathbb T f(x)\overline{e_k(x)}\,dx.
$$

于是每颗移位星源在该模态的贡献为 $L_i\widehat h(k)\overline{e_k(X_i)}$，总和为

$$
\widehat I(k)=\widehat h(k)\sum_{i=1}^N L_i\overline{e_k(X_i)}.
$$

这里 $\widehat h(0)=1/A$，从而 $\widehat I(0)=\sum_iL_i/A$，正是整个视场平均亮度。

**定理 24.2（星源涨落的 Fourier 功率）。** 用复协方差定义
$\operatorname{Cov}_{\mathbb C}(Z,W)=\mathbb E[(Z-\mathbb EZ)\overline{(W-\mathbb EW)}]$，有

$$
\operatorname{Cov}_{\mathbb C}(\widehat I(k),\widehat I(l))
=\lambda A m_2\,|\widehat h(k)|^2\,\mathbf1_{\{k=l\}}.
$$

其中 $k=0$ 时也包括对视场平均值的涨落；非零模的均值为零。

**证明。** 对复响应采用定理24.1 的同样对角项与非对角项展开，但第二个变量取共轭。由周期字符正交性，

$$
\int_\mathbb T \overline{e_k(x)}e_l(x)\,dx=A\mathbf1_{\{k=l\}}.
$$

乘上 $\widehat h(k)\overline{\widehat h(l)}$ 和 $\lambda m_2$，得所述协方差。均值则使用 $\int e_k=0$（$k\ne0$）；零模的均值由总通量或前述常量亮度给出。$\square$

这里模之间的复协方差为零，并不意味着在有限星源数的非 Gaussian 场中这些复随机量彼此独立。特别是亮度场为实数时，$\widehat I(-k)=\overline{\widehat I(k)}$，两个相反模有完全确定的共轭关系。若另有独立探测噪声，它应作为独立的观测随机过程加入，而不应混在此处的星源场协方差里。下一章将明确加入光子计数层。

## 习题

<div data-mb-exercise="ch24-ex01">

有限周期视场面积 $A=8$，星源数的面密度 $\lambda=2$，每颗星源通量固定为三。计算视场总通量的均值、方差以及视场平均亮度的方差。

</div>

<div data-mb-exercise="ch24-ex02">

设星源通量以相同概率取值一和三，面密度 $\lambda=5$，点扩散函数在面积为 $1/2$ 的某个区域内均匀、区域外为零。求 $m_1,m_2$、点亮度的均值和方差，并说明用通量本身的方差替代 $m_2$ 将产生怎样的结果。

</div>

<div data-mb-exercise="ch24-ex03">

在足够大的周期视场上，考虑归一化的单位正方形均匀点扩散函数。对于位移 $\xi=(1/4,1/2)$，求 $\int h(v)h(v+\xi)\,dv$ 和亮度协方差（假设平移后无额外周期绕回重叠）。

</div>

<div data-mb-exercise="ch24-ex04">

若 $h=1/A$ 在整个视场均匀，求所有 Fourier 模的二阶功率。若取任何两个不相交且面积分别为 $d,e$ 的像素区域，计算它们的积分通量协方差。

</div>

<div data-mb-exercise="ch24-ex05">

两个响应函数 $f,g$ 为各自区域的指标函数，两区域面积为 $u,v$、交集面积为 $w$。求星源通量读数的协方差矩阵与相关系数（假定 $\lambda m_2>0$ 且 $u,v>0$）。当 $w=0$ 时，为什么在本题的 Poisson 星源模型中这两个读数实际上独立？

</div>
