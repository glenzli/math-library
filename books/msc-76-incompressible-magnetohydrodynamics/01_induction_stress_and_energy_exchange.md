# 第一章　无散感应、磁应力与能量收支

一支流可以改变原来磁场的方向和幅度，被改变的磁场又可能对流体做功。要把这两件事放进同一组方程，感应方程里的伸长项和动量方程里的磁张力必须配对。只有配对正确，才会得到一份闭合的动能和磁能收支。

周期域提供了一个可以逐项核对的情形。没有边界通量可以补偿符号错误，体内的交换项在两份能量账里必须互为相反数。

## 1.1 感应方程怎样保持无散

取三维周期域 $\mathbb T^3=(\mathbb R/(2\pi\mathbb Z))^3$。空间坐标写作 $(x_1,x_2,x_3)$，$\mathbf e_i$ 是第 $i$ 个标准坐标向量。时间 $t$ 在给定的有限区间上。取光滑实周期流速 $u$、磁场 $b$ 与标量压力 $p$，用恒密度和恒磁导率约定把 $b$ 归一化到和 $u$ 相同的速度尺度。全书各参数无量纲。常数 $\nu\ge0$、$\eta\ge0$ 分别表示动量扩散和磁扩散系数。

在无外力、不可压缩条件下，模型采用
$$
\begin{aligned}
\partial_t u+(u\cdot\nabla)u&=-\nabla p+(\nabla\times b)\times b+\nu\Delta u,\\
\partial_t b&=\nabla\times(u\times b)+\eta\Delta b,\\
\nabla\cdot u&=0,\qquad \nabla\cdot b=0.
\end{aligned}
$$
这里 $\Delta$ 逐分量作用。第一式中的磁力改变流速，第二式使磁场随流动演化。若 $\nu=\eta=0$，称为本书的理想系统。

**命题 1.1（磁散度的传播）。** 对满足上述旋度形式感应方程的光滑周期 $u,b$，暂不假设 $\nabla\cdot b=0$。令 $d=\nabla\cdot b$，则 $\partial_t d=\eta\Delta d$。若初始 $d=0$，它在解的整个存在区间内为零。

**证明。** 散度与 Laplace 算子可交换，而旋度的散度为零，所以对感应方程取散度即得热方程。将该方程乘以 $d$ 并在周期域上积分分部，
$$
\frac{\mathrm d}{\mathrm dt}\left(\frac12\int_{\mathbb T^3}d^2\,\mathrm dx\right)
=-\eta\int_{\mathbb T^3}|\nabla d|^2\,\mathrm dx\le0.
$$
若初始积分为零，其非负性与单调性使它始终为零。由连续性得 $d$ 处处为零。$\square$

## 1.2 磁压和磁张力如何分开

记 $(a\otimes b)_{ij}=a_i b_j$，张量的散度按 $(\nabla\cdot M)_i=\sum_j\partial_j M_{ij}$ 计算。记 $\epsilon_{ijk}$ 为三维反对称排列符号，$\delta_{ij}$ 为 Kronecker 符号。将叉积和旋度写成分量后，对重复指标 $j$ 应用 $\sum_j\epsilon_{ijk}\epsilon_{j\ell m}=\delta_{im}\delta_{k\ell}-\delta_{i\ell}\delta_{km}$，得到
$$
[(\nabla\times b)\times b]_i
=\sum_j b_j\partial_j b_i-\sum_j b_j\partial_i b_j.
$$
第二项是 $-\partial_i(|b|^2/2)$。当 $\nabla\cdot b=0$ 时，第一项等于 $[\nabla\cdot(b\otimes b)]_i$，因为两者之差只涉及 $b_i\sum_j\partial_j b_j$。因此在无散条件下，
$$
(\nabla\times b)\times b
=(b\cdot\nabla)b-\nabla\left(\frac{|b|^2}{2}\right)
=\nabla\cdot\left(b\otimes b-\frac{|b|^2}{2}I\right).
$$
这里 $I$ 是单位矩阵。第一项为磁张力，梯度项来自磁压。还可用叉积展开式
$$
[\nabla\times(u\times b)]_i=\sum_j\partial_j(u_i b_j-b_i u_j)
$$
得出，当 $u,b$ 都无散时，感应项是 $(b\cdot\nabla)u-(u\cdot\nabla)b$。将磁压并入总压力 $P=p+|b|^2/2$ 后，系统写成
$$
\begin{aligned}
\partial_t u+(u\cdot\nabla)u&=-\nabla P+(b\cdot\nabla)b+\nu\Delta u,\\
\partial_t b+(u\cdot\nabla)b&=(b\cdot\nabla)u+\eta\Delta b.
\end{aligned}
$$
在这套形式中，磁张力改变速度，而沿磁场方向的速度梯度改变磁场。对 $P$ 加一个仅随时间变化的常数不影响方程，可在每个时刻选其空间平均为零。

## 1.3 交换项在总能量中消去

**定理 1.2（周期 MHD 的能量收支）。** 对上述系统的任意光滑周期无散解，令
$$
\mathcal K=\frac12\int_{\mathbb T^3}|u|^2\,\mathrm dx,\quad
\mathcal M=\frac12\int_{\mathbb T^3}|b|^2\,\mathrm dx,\quad
J=\int_{\mathbb T^3}u\cdot(b\cdot\nabla)b\,\mathrm dx.
$$
则
$$
\mathcal K'=J-\nu\int_{\mathbb T^3}|\nabla u|^2\,\mathrm dx,\qquad
\mathcal M'=-J-\eta\int_{\mathbb T^3}|\nabla b|^2\,\mathrm dx.
$$
这里 $|\nabla u|^2$ 与 $|\nabla b|^2$ 均为各矩阵元平方之和。理想系统的 $\mathcal K+\mathcal M$ 守恒。

**证明。** 将两式分别与 $u,b$ 作内积再积分。由于 $u$ 无散，$\int u\cdot(u\cdot\nabla)u$、$\int b\cdot(u\cdot\nabla)b$ 分别是 $u$ 对 $|u|^2/2,|b|^2/2$ 的输运积分，周期积分分部使二者为零。压力功 $\int u\cdot\nabla P=-\int P\nabla\cdot u=0$。两项扩散分别给出 $-\nu\int|\nabla u|^2$、$-\eta\int|\nabla b|^2$。再用 $\nabla\cdot b=0$，
$$
\int_{\mathbb T^3}(b\cdot\nabla)(u\cdot b)\,\mathrm dx
=\int_{\mathbb T^3}\big[u\cdot(b\cdot\nabla)b+b\cdot(b\cdot\nabla)u\big]\,\mathrm dx=0.
$$
因此后一个磁伸长积分为 $-J$，得到所述两式。$\square$

在坐标 $(x,y,z)=(x_1,x_2,x_3)$ 中，考察某个时刻的无散状态
$$
b=(\cos y,\cos2x,0),\qquad
u=(-\cos2x\sin y,\ 2\sin2x\cos y,0).
$$
$u$ 的头两个对角导数互相抵消。磁张力为 $(-\cos2x\sin y,-2\sin2x\cos y,0)$。其与 $u$ 的内积在空间积分后给出 $J=(1-4)\pi^2(2\pi)=-6\pi^3$。若理想光滑解经过这组数据，当时动能正在下降，磁能以相同速率上升。总能量守恒允许两部分能量各自改变。

## 练习

<div data-mb-exercise="mhd-stress-divergence-condition">

**练习 1.1.** 不预设 $\nabla\cdot b=0$，计算 $\nabla\cdot(b\otimes b-|b|^2I/2)-(\nabla\times b)\times b$。用 $b=\sin x_1\,\mathbf e_1$ 计算两项，验证无散条件在张量公式中的作用。

</div>

<div data-mb-exercise="mhd-divergence-heat-mode">

**练习 1.2.** 对命题 1.1 的辅助量 $d$，取初值 $d(0,x)=a\cos(kx_1)$，其中 $a\in\mathbb R$、$k$ 是正整数。求任意 $\eta\ge0$ 时的解，并解释为什么在理想感应中，非零散度偏差不会因演化自行消失。

</div>

<div data-mb-exercise="mhd-diffusing-shear-energy">

**练习 1.3.** 给定 $u=0$、$b(t,x)=\mathrm e^{-\eta t}\cos x_2\,\mathbf e_1$，取 $\eta\ge0$。确定一个使动量方程成立的压力，并核对感应方程。求总能量及其变化率，与定理 1.2 对照。

</div>

<div data-mb-exercise="mhd-total-pressure-reconstruction">

**练习 1.4.** 对总压力形式的动量方程取散度，推导 $-\Delta P$ 与 $u,b$ 的一阶导数乘积之间的关系。用 $u=(\sin x_2,\sin x_1,0)$、$b=(\cos x_2,\cos2x_1,0)$ 求一个时刻的零平均总压力。

</div>

<div data-mb-exercise="mhd-mean-free-energy-decay">

**练习 1.5.** 证明任意光滑周期解的空间平均 $\langle u\rangle,\langle b\rangle$ 都随时间恒定，其中平均为体积积分除以 $(2\pi)^3$。若 $\nu,\eta$ 均为正，令 $\mathcal E_0(t)=\tfrac12\int(|u-\langle u\rangle|^2+|b-\langle b\rangle|^2)\,\mathrm dx$。用周期非零 Fourier 模满足 $|k|\ge1$，给出 $\mathcal E_0(t)$ 的指数上界。

</div>
