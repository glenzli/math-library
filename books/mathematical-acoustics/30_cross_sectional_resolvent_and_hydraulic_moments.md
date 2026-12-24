# 第三十章　换一个截面，哪些横向模态会进入管道阻抗

测量细管两端的压力差和体积流量，得不到截面上每一点的速度，却能读出哪些横向振型允许常值压力梯度把空气推起来。一根方管和一根圆管即使截面积相同，也不能用同一个半径替换所有公式。把平缝的壁面方向当作一般横截面的 Dirichlet 问题以后，可以把阻抗、压缩率与耗散写成同一组带权分式，再从静态 Poisson 解提取两个低频系数。这样可以先算清截面几何如何进入响应，再判断什么时候可以忽略横向细节。

## 30.1　轴向给力，横向解方程

令 $\Omega\subset\mathbb R^2$ 是有界连通 Lipschitz 横截面，面积 $A=|\Omega|>0$。管壁沿轴向 $z$ 平移，记截面均值为 $\langle h\rangle=A^{-1}\int_\Omega h$。沿用时间因子 $e^{-\mathrm i\omega t}$，$\omega>0$，并采用前两章的长波约化：压力振幅 $P(z)$ 在同一截面内不变，动量和热方程在横向保留扩散，壁面不漏气、无滑移且保持平衡温度。取动黏度 $\nu=\mu/\rho_0$，热扩散率 $\alpha=k_{\rm th}/(\rho_0 c_p)$。

记 $L=-\Delta_\perp$ 为 $L^2(\Omega)$ 上的 Dirichlet 拉普拉斯，$d>0$ 为所用扩散率。用一个单位体源、零壁值的横向方程同时定义速度与温度响应：
$$
(dL-\mathrm i\omega)v_d=1,\qquad
M_d=\langle v_d\rangle,\qquad
F_d=-\mathrm i\omega M_d,\qquad f_d=1-F_d .
\tag{30.1}
$$
若 $G=-P_z$，速度是 $u=(G/\rho_0)v_\nu$，故截面均速 $U=(G/\rho_0)M_\nu$。线性焓平衡给归一化温度场 $(-\mathrm i\omega)v_\alpha$，即 $\Theta=(P/(\rho_0 c_p))(-\mathrm i\omega)v_\alpha$。代入理想气体状态方程，得到
$$
Z=\frac{G}{U}=\frac{\rho_0}{M_\nu},\qquad
\rho_{\rm eff}=\frac{\rho_0}{F_\nu},\qquad
C_{\rm eff}=\frac{1+(\gamma-1)f_\alpha}{\gamma P_0}.
\tag{30.2}
$$
这里 $Z$ 用平均速度定义，若改用体积流量 $AU$，阻抗需再除以 $A$。横向截面如何选形的问题，不必改变轴向的平均连续方程。用 (29.3) 中的消元仍得到 $k^2=\omega^2\rho_{\rm eff}C_{\rm eff}$。

## 30.2　横向本征值之外，还要知道常数源的权重

**外部输入。** 有界 Lipschitz 域上，Dirichlet 能量空间 $H^1_0(\Omega)$ 紧嵌入 $L^2(\Omega)$，并满足 Poincaré 不等式。由紧自伴谱定理，$L$ 有一组实的 $L^2$ 标准正交本征函数 $\phi_j$，对应特征值 $0<\lambda_1\leq\lambda_2\leq\cdots$，重复计重数，$\lambda_j\to\infty$。

**命题 30.1（同一个几何谱权重控制两种扩散）。** 令 $w_j=A^{-1}|\int_\Omega\phi_j|^2$。则 $w_j\geq0$、$\sum_j w_j=1$，且
$$
M_d=\sum_j\frac{w_j}{d\lambda_j-\mathrm i\omega},\qquad
F_d=\sum_j w_j\frac{-\mathrm i\omega}{d\lambda_j-\mathrm i\omega},\qquad
f_d=\sum_j w_j\frac{d\lambda_j}{d\lambda_j-\mathrm i\omega}.
\tag{30.3}
$$
每个重特征值的总权重独立于该特征空间的基底。$\operatorname{Re}M_d,\operatorname{Im}M_d$ 严格为正，$\operatorname{Re}F_d>0$、$\operatorname{Im}F_d<0$，$\operatorname{Re}f_d,\operatorname{Im}f_d$ 严格为正。

**证明。** 将常数 $1$ 投影到谱基；Parseval 等式给系数模平方和等于 $A$。预解算子在第 $j$ 个分量乘 $(d\lambda_j-\mathrm i\omega)^{-1}$，再与常数配对便得到第一式。其余两式由 (30.1) 得到，级数绝对收敛：后两式的分式模都不超过一，第一式则至多为 $1/(d\lambda_1)$。对每个有权重项取实部和虚部，符号如上；重特征值的外观虽可随基底换位，总权重等于 $1$ 在该子空间的投影范数平方除以 $A$，不依赖所选坐标。也可把横向方程乘 $\overline{v_d}$、分部积分后共轭，直接得到
$$
M_d=d\langle |\nabla v_d|^2\rangle+\mathrm i\omega\langle |v_d|^2\rangle .
$$
这里没有边界功率项，因为 $v_d$ 的迹为零。证毕。

因而 $Z$ 的实部正、虚部负，而 $\rho_{\rm eff}$ 与 $C_{\rm eff}$ 的实、虚部正；$k^2$ 在上半平面，第一象限的唯一平方根给衰减的正向波。注意三种复数的符号并不全相同。对称截面的一些高低特征值可能根本不进入 (30.3)：在某个保持 $\Omega$ 的反射下呈奇对称的模态，其积分恰为零。这不是说该模态不能存在，而是均匀驱动与均匀读出都不与它耦合。

**例 30.1（正方形的单模近似怎样给误差）。** 边长 $\ell$ 的正方形有正弦乘积本征函数，$\lambda_{mn}=\pi^2(m^2+n^2)/\ell^2$。只有 $m,n$ 都奇时 $w_{mn}=64/(\pi^4m^2n^2)$，其余为零。仅留 $(m,n)=(1,1)$ 时，下一个可能有贡献的特征值为 $10\pi^2/\ell^2$，所以对任意 $\omega>0$，
$$
\left|M_d-\frac{w_{11}}{d\lambda_{11}-\mathrm i\omega}\right|
\leq\frac{1-w_{11}}{\sqrt{(10d\pi^2/\ell^2)^2+\omega^2}} .
$$
这是绝对误差界。若 $\omega$ 很高，常数源不可用一个未经说明的有效特征值替代；各模态的分母最后都对齐到 $-\mathrm i\omega$，高频的主项需要完整的权重和。

## 30.3　静态流量和惯性修正是两个矩

令 $h=L^{-1}1$，即 $-\Delta_\perp h=1$、$h|_{\partial\Omega}=0$ 的弱解。定义
$$
m_1=\langle h\rangle=\sum_j\frac{w_j}{\lambda_j},
\qquad
m_2=\langle h^2\rangle=\sum_j\frac{w_j}{\lambda_j^2}.
$$
这两个量的长度量纲是二次和四次；前者也等于 $\langle|\nabla h|^2\rangle$（弱方程以 $h$ 作试验）。于是直接计算截面的 Poisson 解，不必找齐所有本征函数。

**命题 30.2（静态阻力与首个惯性校正）。** 固定 $\Omega$、$\nu$、$\alpha$，当 $\omega\to0^+$，
$$
M_d=\frac{m_1}{d}+\frac{\mathrm i\omega m_2}{d^2}+O(\omega^2),\qquad
Z=\frac{\mu}{m_1}-\mathrm i\omega\rho_0\frac{m_2}{m_1^2}+O(\omega^2).
\tag{30.4}
$$
惯性系数严格大于 $\rho_0$。若 $\gamma>1$，$k^2\sim\mathrm i\omega\mu/(P_0m_1)$，压力扩散系数 $D=P_0 m_1/\mu$。

**证明。** 写 $y=\omega/(d\lambda_j)$，恒等式 $(1-\mathrm i y)^{-1}=1+\mathrm i y-y^2/(1-\mathrm i y)$ 把第一式的余项绝对值控制在 $\omega^2/(d^3\lambda_1^3)$ 内。以正数 $m_1/d$ 展开倒数即得 $Z$。$\langle(h-m_1)^2\rangle=m_2-m_1^2$；若为零，则 $h$ 截面几乎处处等于常数，其零迹又把该常数逼为零，与 $Lh=1$ 冲突。最后 $F_\nu\sim-\mathrm i\omega m_1/\nu$，$f_\alpha\to1$，代入 (30.2) 与传播式得所述 $k^2$。时域上也可取 $G=(\mu/m_1)U$ 与 $U_z=-P_t/P_0$，消去 $U$ 得 $P_t=D P_{zz}$。证毕。

**例 30.2（没有 Poisson 显式解时先给通量下界）。** 对任意非零 $\psi\in H^1_0(\Omega)$，弱形式和 Cauchy–Schwarz 不等式给
$$
\frac{|\langle\psi\rangle|^2}{\langle|\nabla\psi|^2\rangle}\leq m_1\leq \lambda_1^{-1}.
$$
右端来自权重和一；左端在 $\psi=h$ 时等号成立。取正方形上 $\psi=x(\ell-x)y(\ell-y)$，得 $\langle\psi\rangle=\ell^4/36$、$\langle|\nabla\psi|^2\rangle=\ell^6/45$，故 $m_1\geq5\ell^2/144$。这个廉价的下界给低频阻力一个上界，方向不能读反。

## 习题

[查看本章题解](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1（矩形中哪些模态真的可见）。** 对 $\Omega=(0,a)\times(0,b)$，归一化正弦乘积本征函数并求 $w_{mn}$。在正方形时，利用第一模和遗漏权重给静态 $m_1$ 的上下界。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2（截面整体放大）。** 将截面作相似放大 $\Omega\mapsto s\Omega$，$s>0$，材料参数不动。写出新截面 $M_d$ 与原 $M_d$ 的精确关系，并比较按均速和按体积流量定义的静态阻抗。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3（不是原有的质量密度）。** 证明 $1<m_2/m_1^2\leq1/(\lambda_1m_1)$。在人工截断模型中取两个非零权重，$\lambda$、$4\lambda$ 分别有权重 $3/4$、$1/4$，计算相应的惯性比。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4（两个小管为什么先加导纳）。** 两根并联的相似细管有同一单位长度轴向压力梯度，第二根的线性尺度为第一根的两倍，流体相同且两截面之间无侧向流动。由 (30.4) 求低频时两管体积流量之比，并比较两根合并后按总流量定义的阻抗与第一根单独的阻抗。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5（扩散区里的一波长）。** 取低频近似 $k=(1+\mathrm i)\sqrt{\omega/(2D)}$、$D=P_0m_1/\mu$。求在相位前进 $2\pi$ 的距离上振幅的衰减比，并解释这种“波长”是否适合当作近乎无损的传播尺度。

</div>
