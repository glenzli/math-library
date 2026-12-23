# 第十七章　用白噪声驱动空间方程，平滑度从哪里出来

一张温度异常图既可能有大片连续的冷暖变化，也可能夹着许多细小起伏。用协方差描述这张图时，相关距离和这些细节的粗糙程度不是一个旋钮。本章让空间白噪声通过一个椭圆算子的逆：白噪声给所有频率相同的起点，算子的幂次决定高频究竟被压掉多少。这样既能算出 Matérn 协方差的归一化常数，也能直接看出在什么参数下才有有限方差的点值，或能在均方意义下对空间坐标求导。

## 17.1 白噪声是一组积分，不是一张逐点有值的图

在 $\mathbb R^d$ 上取实的高斯白噪声 $\mathcal W$：对每个 $f\in L^2$ 有中心高斯变量 $\mathcal W(f)$，映射在平方均值下线性，并满足
$$
\mathbb E\mathcal W(f)\mathcal W(g)=\int f(x)g(x)\,dx .
$$
规定傅里叶变换为 $\hat f(\xi)=\int e^{-i\xi\cdot x}f(x)\,dx$，于是 Plancherel 内积带因子 $(2\pi)^{-d}$。令 $\kappa,\tau,\alpha>0$，取 $A=\kappa^2-\Delta$，其傅里叶乘子为 $\kappa^2+\|\xi\|^2$。将
$$
A^{\alpha/2}X=\tau^{-1}\mathcal W
$$
理解为测试函数上的等式：$X(f)=\tau^{-1}\mathcal W(A^{-\alpha/2}f)$，所以 $X(A^{\alpha/2}f)=\tau^{-1}\mathcal W(f)$。在光滑快速衰减的测试函数上这些运算可由乘子定义。不将白噪声在某一点的值当作普通随机变量。

## 17.2 平方乘子决定协方差谱

若在位置 $x$ 处用于卷积的核 $g_x$ 的傅里叶变换为 $e^{-i\xi\cdot x}(\kappa^2+\|\xi\|^2)^{-\alpha/2}$，那么 $\tau^{-1}\mathcal W(g_x)$ 可作点值的条件是该核在 $L^2$ 内。于是高频处需积分 $\|\xi\|^{-2\alpha}$；极坐标下这等价于 $\alpha>d/2$。低频端因 $\kappa>0$ 不产生奇点。

**定理 17.1（谱、方差与尺度）。** 设 $\nu=\alpha-d/2>0$。点值构成中心平稳高斯场，并在位移 $h$ 处有协方差
$$
C(h)=\frac{\tau^{-2}}{(2\pi)^d}\int_{\mathbb R^d}e^{i\xi\cdot h}(\kappa^2+\|\xi\|^2)^{-\alpha}\,d\xi
=\frac{\tau^{-2}}{(4\pi)^{d/2}\Gamma(\alpha)}
 \int_0^\infty t^{\nu-1}\exp\!\left(-\kappa^2t-\frac{\|h\|^2}{4t}\right)\,dt.
$$
特别地，$C(0)=\Gamma(\nu)/[(4\pi)^{d/2}\Gamma(\alpha)\tau^2\kappa^{2\nu}]$。

**证明。** 白噪声积分的协方差是核的 $L^2$ 内积；代入 Fourier 乘子，由 Plancherel 得到第一个积分。其虚部因 $\xi$ 与 $-\xi$ 对称而抵消。再用 $b^{-\alpha}=\Gamma(\alpha)^{-1}\int_0^\infty t^{\alpha-1}e^{-tb}\,dt$，并对 $\xi$ 使用高斯 Fourier 积分。换序合法，因为把复指数取模后，积分恰由 $\alpha>d/2$ 的可积谱控制。代入 $h=0$、作换元 $s=\kappa^2t$ 得方差。$\square$

热核积分等价于 Matérn 协方差。若用第二类修正贝塞尔函数 $K_\nu$ 表示，标准化相关为 $2^{1-\nu}(\kappa\|h\|)^\nu K_\nu(\kappa\|h\|)/\Gamma(\nu)$；这也可直接视为上面已给出的积分函数。其参数对应和空间高斯马尔可夫表示见 [Lindgren、Rue 与 Lindström](https://doi.org/10.1111/j.1467-9868.2011.00777.x)。当 $\kappa$ 改变、$\tau$ 保持固定时，实际方差也会改变，因此比较相关尺度时不能忘记标准化。

## 17.3 均方导数检查的是频率尾部

对固定坐标方向 $e_j$，令 $\Delta_h$ 为空间平移 $h e_j$ 的前向差分。$h^{-m}\Delta_h^m X$ 的乘子为 $[(e^{ih\xi_j}-1)/h]^m$。当 $h\to0$，该乘子趋于 $(i\xi_j)^m$，并被 $|\xi_j|^m$ 控制。因此当
$$
\int_{\mathbb R^d}|\xi_j|^{2m}(\kappa^2+\|\xi\|^2)^{-\alpha}\,d\xi<\infty
$$
时，等距关系和支配收敛给出 $m$ 次差分商的均方极限。反之，若该积分无限，Fatou 引理说明差分商的均方大小不能保持有界，也就没有这样的均方导数。极坐标下，在球面区域 $|\xi_j|/\|\xi\|$ 有正下界处检查必要性，得到条件 $\alpha>d/2+m$，即 $\nu>m$。这比只检查点方差更严格，且不直接等于逐路径连续可导的断言。

## 习题

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 取 $d=2,\alpha=2,\kappa=2,\tau=1$。求点方差，并判断沿坐标方向是否存在一次均方导数。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 取 $d=1,\alpha=1$，用 $e^{-\kappa|x|}$ 的 Fourier 变换写出 $C(h)$。说明 $\kappa$ 改变时相关尺度和方差怎么变。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 在 $d=3,\alpha=3/2$ 的临界下，说明高频部分导致点方差以什么方式发散；为什么仍然可以对快速衰减的测试函数定义 $X(f)$？

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 在 $d=2,\alpha=5/2$ 时，分别判断一阶和二阶均方导数是否存在，并写出相应的高频径向积分幂次。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 固定 $\alpha,d,\tau$，用谱积分换元证明 $C_\kappa(h)=\kappa^{-2\nu}C_1(\kappa h)$，其中 $C_1$ 使用 $\kappa=1$。由此说明保持方差不变时 $\tau$ 应如何随 $\kappa$ 调整。

</div>

[查看本章题解](SOLUTIONS.md#第十七章)
