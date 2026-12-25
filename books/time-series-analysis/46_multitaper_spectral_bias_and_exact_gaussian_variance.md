# 第四十六章　多条窗平均以后，漏进来的频率和随机误差各剩多少

上一章给出多条正交而聚焦同一频带的窗。现在用这些窗去估一个平稳序列的谱：比较容易犯的错误，一是把窗的输出都当成目标频率本身，忘了平滑必然发生；二是把正交当成任何色噪声下的统计独立。通过分别算平均和方差，可以看清何时两种误差都会小下去，什么时候多窗只是重复看到了同一段频率的信息。

## 46.1　均值是谱密度经平均谱窗平滑的结果

设中心平稳过程 $X_t$ 的协方差为 $\mathbb E[X_t\overline{X_s}]=\int_{-1/2}^{1/2}e^{2\pi i (t-s)\xi}f(\xi)\,d\xi$，$f$ 非负且有界，先允许复值过程。用[上一章](45_time_band_concentration_and_discrete_slepian_tapers.md)前 $m$ 个实单位窗 $v_j$，计算

$$
Y_j(\omega)=\sum_{t=0}^{n-1}v_{j,t}X_t e^{-2\pi i t\omega},
\qquad
\widehat f_m(\omega)=\frac1m\sum_{j=1}^m|Y_j(\omega)|^2.
$$

直接代协方差并交换有限和与积分，知其均值为

$$
\mathbb E\widehat f_m(\omega)=\int f(\omega-u)\,A_m(u)\,du,\qquad
A_m(u)=\frac1m\sum_j|F_{v_j}(u)|^2,
$$

其中积分在频率圆周上。$A_m$ 非负、全频积分为一，且频带 $[-W,W]$ 外的质量为 $\bar L_m$。对固定 $\omega$，若对 $|u|\le W$ 有 $|f(\omega-u)-f(\omega)|\le L |u|^\gamma$，其中 $0<\gamma\le1$，且谱振幅 $\operatorname{osc}(f)=\sup f-\inf f$ 有限，那么

$$
|\mathbb E\widehat f_m(\omega)-f(\omega)|
\le L W^\gamma+\operatorname{osc}(f)\,\bar L_m.
$$

第一项只是带内频率不完全一样，第二项才是带外漏量。增加窗数未必降低偏差：多纳入带内系数较低的窗，$\bar L_m$ 反而可能上升。

## 46.2　圆对称复高斯下，精确方差由输出协方差决定

设过程联合圆对称复高斯，即除了常见协方差外 $\mathbb E[X_t X_s]=0$。令 $C=\mathbb E[YY^*]$ 为窗输出的协方差矩阵。对单位系数向量 $a$，$a^*C a$ 是谱密度 $f$ 对组合窗的平方频谱积分；组合窗总能量为 $\|a\|^2$，所以 $0\le C\le\|f\|_\infty I_m$。将 $C$ 酉对角化，平方范数 $\|Y\|^2$ 的分布为 $\sum_{j=1}^m c_j E_j$，其中 $c_j$ 是 $C$ 的特征值，$E_j$ 独立服从均值一的指数分布。因此

$$
\operatorname{Var}(\widehat f_m(\omega))
=\frac{\operatorname{tr}(C^2)}{m^2}
\le \frac{\|f\|_\infty^2}{m}.
$$

在圆对称复白噪声中，$f=f_0$ 为常数，由窗正交性 $C=f_0 I_m$，不同窗的输出独立，$m\widehat f_m/f_0$ 是形状 $m$、率一的伽马量。谱有颜色时，正交的是输入窗，不是经 $f$ 重新加权后的相关矩阵：精确方差仍用 $\operatorname{tr}(C^2)$，不能把 $\operatorname{tr}C$ 的平方当成这个量。

## 46.3　实序列还要计算一项非共轭协方差

若 $X_t$ 是实高斯序列，即使 $Y_j(\omega)$ 表面上是复数，也未必圆对称。除 $C$ 之外，令 $P=\mathbb E[YY^\top]$。用实高斯四阶矩拆出三个配对：对 $\mathbb E[Y_i\overline{Y_i}Y_j\overline{Y_j}]$ 减去两个平方模的期望乘积后，剩 $|C_{ij}|^2+|P_{ij}|^2$，故

$$
\operatorname{Var}(\widehat f_m(\omega))
=\frac{\|C\|_{\mathrm F}^2+\|P\|_{\mathrm F}^2}{m^2}.
$$

对任意单位向量 $a,b$，$|a^*P\overline b|=|\mathbb E[(a^*Y)(b^*Y)]|\le (a^*Ca)^{1/2}(b^*Cb)^{1/2}$，所以 $\|P\|_{\mathrm{op}}\le\|f\|_\infty$，给出生效的上界 $2\|f\|_\infty^2/m$。例如实白噪声在零频时输出全是实独立正态，$P=C=f_0I$，方差恰为复模式的两倍。不能因为使用复指数做变换，就自动套圆对称的白噪声枢轴。

## 46.4　何时能同时降低偏差与方差

选择带宽 $W_n\to0$ 且 $nW_n/\log n\to\infty$，窗数 $m_n=\lfloor2nW_n\rfloor$。上一章给出 $\bar L_{m_n}=O(\log n/m_n)$，故在局部连续点，带内变化和带外漏量都趋零；方差上界也因 $m_n\to\infty$ 而趋零。于是固定频率处的估计均方一致。若 $f$ 在该处满足前述局部 Hölder 条件，则可进一步平衡 $W_n^{2\gamma}$ 与 $1/(nW_n)$，但所得是该固定频率的均方风险上界，不是全谱同时置信带。选窗设计、估计误差和同时推断是三件要分开核对的事。

## 习题

<div data-mb-exercise="ch46-ex01">

在圆对称复白噪声中，用 $\widehat f_m$ 写出常数谱水平 $f_0$ 的精确双侧 $1-\delta$ 置信区间。说明所用的自由度。

</div>

<div data-mb-exercise="ch46-ex02">

改为实白噪声并取 $\omega=0$。求 $\widehat f_m$ 的精确分布与方差，与上一题比较。为什么只因为两套数据都做过傅里叶变换，不能就用同一自由度？

</div>

<div data-mb-exercise="ch46-ex03">

若 $f(\xi)=a+b\cos(2\pi\xi)$，$a>|b|$，用本章偏差式给出对所有频率成立的上界。取 $W_n=n^{-1/3}$（只考虑足够大的 $n$）和本章建议的窗数，说明均方误差的数量级上界。

</div>

<div data-mb-exercise="ch46-ex04">

在圆对称复高斯、谱 $f(\xi)=a+b\cos(2\pi\xi)$ 的情形，考虑 $n=m=2$、两个窗分别只取第零和第一时刻。算估计方差，用这个例子说明正交窗输出仍可相关。

</div>

<div data-mb-exercise="ch46-ex05">

当 $f$ 在某一固定频率局部满足指数 $\gamma\in(0,1]$ 的 Hölder 条件，选择 $W_n\asymp n^{-1/(2\gamma+1)}$。证明漏量对应的偏差项是低阶，给出本章方法的均方误差上界。

</div>
