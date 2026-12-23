# 第十三章　两个驻点合并时，Airy 尺度从哪里来

把相位 $x^3/3-x$ 中的那条直线缓缓抬平，两个驻点会同时向原点靠拢。若仍把每个点单独近似成二次曲线，计算出的两个系数反而越来越大；但原积分并没有在那个参数值发散。发生变化的是近似所用的刻度：两个互不相干的二次邻域，变成了共享同一片空间的三次邻域。本章把频率增大和参数趋零放在同一个极限里，证明统一的 Airy 公式，并解释它可以替代哪些旧近似、不能替代哪些旧近似。

## 13.1 两侧的固定参数结论

取 $a\in C_c^\infty(\mathbb R;\mathbb C)$，研究
$$
I(\lambda,s)=\int_{\mathbb R}a(x)
e^{i\lambda(x^3/3-sx)}\,dx,\qquad \lambda>0,\quad s\in\mathbb R.
$$
相位的一、二阶导数是 $x^2-s$、$2x$。若 $s<0$ 固定，无驻点，[第十二章](12_one_dimensional_stationary_phase_and_fresnel_factor.md)命题 12.1 给出任意阶衰减。若 $s>0$ 固定，两驻点是 $\pm\sqrt{s}$，二阶导数是 $\pm2\sqrt{s}$。设相位 $\phi_s(x)=x^3/3-sx$，则 $\phi_s(\sqrt{s})=-(2/3)s^{3/2}$、$\phi_s(-\sqrt{s})=(2/3)s^{3/2}$。定理 12.3 给出
$$
I(\lambda,s)=
\sqrt{\frac{\pi}{\lambda\sqrt{s}}}\left[
 a(\sqrt{s})e^{-i(2/3)\lambda s^{3/2}+i\pi/4}
+a(-\sqrt{s})e^{i(2/3)\lambda s^{3/2}-i\pi/4}
\right]+O_s(\lambda^{-3/2}).
$$
某个驻点在振幅支撑外时，其对应的 $a$ 值为零。$O_s$ 特意保留对固定 $s$ 的依赖；不能在这式里令 $s=0$。要让三次项 $\lambda x^3$ 和线性项 $\lambda sx$ 都保持数量级一，应取 $x$ 的尺度为 $\lambda^{-1/3}$，$s$ 的尺度为 $\lambda^{-2/3}$。

## 13.2 三次振荡的尾部

令 $\psi_z(u)=u^3/3-zu$。缩放后，振幅的支撑会跟着变宽，因此不能只在有限区间上逐点取极限；还须证明远处振荡统一抵消。

**引理 13.1（有增长的振幅也可凭三次振荡收敛）。** 固定 $M\ge0$，取 $R\ge2\sqrt{M}+1$。设 $B\in C^1(\mathbb R;\mathbb C)$，在 $|u|\ge R$ 满足 $|B(u)|\le K|u|^d$、$|B'(u)|\le K|u|^{d-1}$，其中 $0\le d<2$。对所有 $|z|\le M$，两个半轴上的尾积分分别存在，且
$$
\left|\int_R^\infty e^{i\psi_z(u)}B(u)\,du\right|
+\left|\int_{-\infty}^{-R}e^{i\psi_z(u)}B(u)\,du\right|
\le C_d K R^{d-2}.
$$

**证明。** 在正、负两段上都有 $|\psi_z'(u)|=|u^2-z|\ge u^2/2$ 和 $|\psi_z''(u)|=2|u|$。各在有限区间上用
$$
\int_v^w e^{i\psi_z}B\,du
=\left[\frac{e^{i\psi_z}B}{i\psi_z'}\right]_v^w
-\int_v^w e^{i\psi_z}\Big(\frac{B}{i\psi_z'}\Big)'du .
$$
端点项的绝对值至多为 $2K|u|^{d-2}$，所以远端趋零。导数在尾部绝对值不超过 $10K|u|^{d-3}$，积分到无穷远得 $10K R^{d-2}/(2-d)$。两侧的界相加即可，常数不依赖于 $z$。

取 $B=1$，由此可以对 $v\in\mathbb R$ 定义
$$
\operatorname{Ai}(v)=\frac{1}{2\pi}
\lim_{R\to\infty}\int_{-R}^R e^{i(u^3/3+vu)}\,du .
$$
两边的半轴极限各自存在，这一定义不是靠正负偶然抵消才成立。$u\mapsto-u$ 把被积函数变成共轭，因此它也等于 $(1/\pi)\int_0^\infty\cos(u^3/3+vu)\,du$；这与 [NIST DLMF 9.5.1](https://dlmf.nist.gov/9.5.E1) 的实积分表示一致。该积分是反常积分，不是 Lebesgue 绝对可积积分。

## 13.3 有界过渡参数上的统一首项

**定理 13.2（Airy 过渡）。** 对每个固定的 $M$，当 $|z|\le M$ 且 $\lambda\to+\infty$ 时，
$$
I(\lambda,z\lambda^{-2/3})
=2\pi \lambda^{-1/3}a(0)\operatorname{Ai}(-z)+O_{a,M}(\lambda^{-2/3}),
$$
其中余项常数不随 $z$ 改变。

**证明。** 置 $\delta=\lambda^{-1/3}$，替换 $x=\delta u$，则
$$
\delta^{-1}I(\lambda,z\lambda^{-2/3})
=\int_{\mathbb R} a(\delta u)e^{i\psi_z(u)}\,du.
$$
从右端减去 $2\pi a(0)\operatorname{Ai}(-z)$，差是振幅 $B_\delta(u)=a(\delta u)-a(0)$ 的反常积分。均值估计给 $|B_\delta(u)|\le\delta\|a'\|_\infty |u|$、$|B_\delta'(u)|\le\delta\|a'\|_\infty$。在固定 $[-R,R]$ 上直接积分得上界 $\delta\|a'\|_\infty R^2$；在两尾用引理 13.1，取 $d=1$，得一致上界 $C_1\delta\|a'\|_\infty/R$。选定任一满足条件的 $R$，两部分合计 $O_{a,M}(\delta)$；乘回 $\delta$ 即得结论。

**例 13.3（碰撞那一刻）。** 若 $a(0)=1$，取 $s=0$，主项变成 $2\pi\operatorname{Ai}(0)\lambda^{-1/3}$，习题 13.1 将算出常数非零。增长较慢的振荡相位在原点附近留下更宽的有效区域，于是衰减从 $\lambda^{-1/2}$ 改为 $\lambda^{-1/3}$。在 $s>0$ 固定而频率继续变大的情形，$z=\lambda^{2/3}s$ 并不落在固定紧区间，不能把本定理中的 $O_{a,M}$ 当作这一情形的一致余项。两种计算描述的是不同的频率与参数区间。

## 习题

<div data-mb-exercise="ch13-ex01">

**习题 13.1。** 用替换 $r=u^3/3$ 和 Gamma 积分计算 $\operatorname{Ai}(0)$，证明它为正。若给积分加了指数阻尼，解释为何可去掉该阻尼。

</div>

<div data-mb-exercise="ch13-ex02">

**习题 13.2。** 若 $a$ 是偶函数、$s>0$ 固定，将 13.1 节中的两个驻点贡献写成一个余弦。说明在带符号相位的哪一步会读出 $\pi/4$ 的方向。

</div>

<div data-mb-exercise="ch13-ex03">

**习题 13.3。** 对 $z=0$、振幅 $B(u)=u^2$，显式算出 $\int_{-R}^R B(u)e^{i\psi_0(u)}\,du$。判断反常极限，并解释引理 13.1 的 $d<2$ 为何不能换成 $d\le2$。

</div>

<div data-mb-exercise="ch13-ex04">

**习题 13.4。** 在正参数 $s$ 的每个驻点附近，把相位二次项乘 $\lambda$ 后取数量级一，由此定义对应的二次宽度。与驻点间距 $2\sqrt{s}$ 比较，找出两者同阶时 $s$ 随 $\lambda$ 变化的尺度。解释这个几何比较能提示什么，不能证明什么。

</div>

<div data-mb-exercise="ch13-ex05">

**习题 13.5。** 若 $a(0)=0$，证明
$$
\lambda^{2/3}I(\lambda,z\lambda^{-2/3})
\longrightarrow -2\pi i\,a'(0)\operatorname{Ai}'(-z)
$$
在 $z$ 的每个紧区间上一致成立；同时解释为何可以对 Airy 的截尾积分求导后取极限。

</div>
