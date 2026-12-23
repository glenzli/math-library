# 第十四章　把红移当距离，为什么密度图只沿视线变形

在红移巡天里，方向常由天空上的角位置给出，深度却要借背景膨胀关系从红移推出来。如果一颗星系正在朝我们移动，即使它的真实位置没变，也可能被画到更靠前的一层；若邻居们的速度变化有规律，图上的某一层就会被挤薄或拉长。不同方向的波纹因而受到不一样的改动。这里把这一效应拆成两步：先核对沿视线重标坐标时的数目守恒，再用线性增长方程把速度差写回密度差。

## 14.1 平行视线近似与精确 Jacobian

取一个共动小区域，令每条视线平行于 $\mathbf e_3$，且背景的 $a>0,H>0$ 在这个比较中视为给定。设 $\mathbf u$ 为扣掉背景 Hubble 流后的物理特殊速度，记 $u_\parallel=\mathbf u\cdot\mathbf e_3$。低速一阶 Doppler 修正是 $\Delta z\simeq(1+z)u_\parallel/c$，由[第二章](02_redshift_and_cosmological_distance_measures.md)的 $d\chi/dz=c/H(z)$ 和 $a=1/(1+z)$，得到径向共动位置改变 $u_\parallel/(aH)$。把这个一阶运动学模型当作本章的坐标映射，定义
$$
\mathbf s=\mathbf x+\epsilon q(\mathbf x)\mathbf e_3,\qquad q=U_\parallel/(aH),\qquad
\mathbf u=\epsilon\mathbf U .
$$
这里 $\mathbf x$ 是实空间的共动位置，$\mathbf s$ 是用红移推出来的位置，$\epsilon$ 标记扰动量级；不把该坐标关系说成所有观测修正的精确式。

**命题 14.1（模型内的数目守恒）。** 在边长 $L$ 的周期盒，若 $q$ 光滑且 $1+\epsilon\partial_3q>0$，此映射可逆。设实空间的示踪者密度相对偏差为 $\epsilon d_{\rm g}(\mathbf x)$，则红移空间偏差 $\delta_{\rm s,\epsilon}$ 满足
$$
1+\delta_{\rm s,\epsilon}(\mathbf s)
=\frac{1+\epsilon d_{\rm g}(\mathbf x)}
       {1+\epsilon\partial_3q(\mathbf x)},\qquad \mathbf x=\mathbf x(\mathbf s).
$$
若 $q,d_{\rm g}$ 光滑固定，则
$$
\delta_{\rm s,\epsilon}(\mathbf s)
=\epsilon[d_{\rm g}(\mathbf s)-\partial_3q(\mathbf s)]+O(\epsilon^2)
$$
在盒中一致成立。

**证明。** 前两坐标不变；固定它们以后，$\mathbf x\mapsto\mathbf s$ 在第三坐标上提升成严格递增的实直线映射，且把 $x_3+L$ 送到 $s_3+L$，故每条周期纤维上可逆。Jacobi 矩阵的前两行与恒等矩阵相同，行列式为 $1+\epsilon\partial_3q$。由同一小体积内示踪者数目守恒，且总数及体积不变，按同一平均密度归一化可得精确公式。令 $\epsilon$ 足够小，分母至少为 $1/2$。展开它的倒数，先得 $\epsilon(d_{\rm g}-\partial_3q)(\mathbf x)+O(\epsilon^2)$；再因 $\mathbf x-\mathbf s=O(\epsilon)$ 且括号内 Lipschitz，把变量换到 $\mathbf s$ 也只改 $O(\epsilon^2)$。若 Jacobi 行列式可到零或翻符号，就不能用该一一映射的论证。

## 14.2 线性增长给速度的 Fourier 方向

在[第六章](06_comoving_dust_and_linear_growth.md)的无压线性模型里，令物质偏差为 $\epsilon d$，只考虑纯增长支 $d(t,\mathbf x)=D_+(t)d_*(\mathbf x)$。定义增长率 $f=d\log D_+/d\log a$。在固定时刻，线性连续性方程给
$$
\nabla\cdot\mathbf U=-aH f d.
$$
假设示踪者无速度偏差，且真实空间有确定性的线性密度偏差 $d_{\rm g}=b\,d$，$b$ 为常数。再假设 $\nabla\times\mathbf U=0$，这是恢复速度方向所需要的；只给散度，不足以确定沿视线速度。

**定理 14.2（线性 Kaiser 映射）。** 以 $d_{\rm s}=d_{\rm g}-\partial_3 q$ 记红移空间的一阶密度系数。按[第九章](09_density_power_spectra_and_smoothing.md)的 Fourier 约定，对非零波矢 $\mathbf k$，
$$
\widehat d_{\rm s}(\mathbf k)=
\big[b+f\mu^2\big]\widehat d(\mathbf k),\qquad
\mu=\frac{\mathbf k\cdot\mathbf e_3}{|\mathbf k|}.
$$

**证明。** 无旋性在非零频率上令 $\widehat{\mathbf U}$ 平行于 $\mathbf k$。再由 $i\mathbf k\cdot\widehat{\mathbf U}=-aH f\,\widehat d$，
$$
\widehat{\mathbf U}(\mathbf k)=i aH f\frac{\mathbf k}{|\mathbf k|^2}\,\widehat d(\mathbf k).
$$
故 $\widehat{\partial_3 q}= -f(k_3^2/|\mathbf k|^2)\widehat d$。代入一阶数目守恒式即得。零模态由均值约定另外处理，不代 $\mu$ 的公式；若给 $\mathbf U$ 加常速度，它只将坐标整体平移，不改一阶局部压缩项。

**例 14.3（同一个增长模态不同朝向）。** 若波矢垂直视线，$\mu=0$，该模态的红移一阶振幅只有示踪者的偏差倍率 $b$；若平行视线，倍率为 $b+f$。取 $b,f>0$，沿视线的密度波被增强，不是因为重力在那一方向更强，而是示踪者在红移坐标里的位置被压缩到更窄的区间。这个结论只覆盖线性、平行视线、无速度偏差的模型。真实巡天还可能有选择函数、广角几何或非线性速度分散；[Kaiser 的原论文](https://doi.org/10.1093/mnras/227.1.1)讨论了红移聚类与特殊速度的联系，这里的推导不把这些扩展合并进同一个倍率。

## 习题

<div data-mb-exercise="ch14-ex01">

**习题 14.1。** 从命题 14.1 的精确公式出发，证明若实空间偏差的周期盒积分为零，红移空间偏差的盒积分仍为零，不用作小扰动展开。

</div>

<div data-mb-exercise="ch14-ex02">

**习题 14.2。** 取 $d(\mathbf x)=\cos(kx_3)$、$q(\mathbf x)=-(f/k)\sin(kx_3)$，其中 $kL/(2\pi)$ 为非零整数。直接求映射的行列式与可逆的一个简单充分条件，并核对密度的线性项。

</div>

<div data-mb-exercise="ch14-ex03">

**习题 14.3。** 取 $k_1,k_3\ne0$，构造一个只含波矢 $\mathbf k=(k_1,0,k_3)$ 及其负向的无散速度场，使 $\partial_3 q\ne0$。说明若只保留连续性方程而去掉无旋条件，Kaiser 映射何处不再成立。

</div>

<div data-mb-exercise="ch14-ex04">

**习题 14.4。** 在纯物质线性增长 $D_+\propto a$ 的例子中，取 $b=2$，算 $\mu=0,\ 1/\sqrt 3,\ 1$ 三个方向的振幅倍率，以及轴向功率与横向功率之比。假定实空间物质功率各向同性、且在该波数非零。

</div>

<div data-mb-exercise="ch14-ex05">

**习题 14.5。** 若 $q=q_0$ 为常数，而实空间示踪者具有任意周期偏差场，求精确红移偏差的 Fourier 系数。说明振幅相位和模平方为何有不同表现。

</div>
