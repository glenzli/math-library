# 第十六章　不断加宽滞后窗以后，怎样给单个频点配误差条

第十四章的方法用固定几条频线，区间不会随着记录增长而收紧；第十五章的滞后窗逐渐纳入更多项，平均误差确实能下降。但要报告区间，还得知道缩放后的误差长什么样，而不只是它的方差趋零。本章先把一条高斯记录的谱估计写成互相独立的平方项，再计算指定频点的方差常数。这样能看出，何时用均方最优的带宽反而会留下不可忽略的中心偏差，以及何时可把区间直接对准真实谱值。

## 16.1 先把相关样本的二次型搬到独立坐标

设零均值实平稳高斯序列的自协方差绝对可和，$f(\omega)=\sum_h\gamma(h)e^{-ih\omega}$，采用[第十五章](15_second_order_lag_windows_and_bias.md)的滞后窗估计。以下只要求窗 $w$ 偶、Lipschitz、支撑在 $[-1,1]$、且 $w(0)=1$；它未必是二阶窗。令 $\Gamma_n=[\gamma(i-j)]$ 是样本协方差矩阵，
$$
(A_n)_{ij}=\frac1n w((i-j)/M)\cos((i-j)\omega),\qquad
B_n=\Gamma_n^{1/2}A_n\Gamma_n^{1/2}.
$$
写样本为 $\Gamma_n^{1/2}G$，其中 $G$ 为标准正态向量；即使 $\Gamma_n$ 奇异，这仍给正确的高斯分布。将实对称 $B_n$ 正交对角化，记特征值为 $\lambda_{n,j}$。于是
$$
\widehat f_{n,M}(\omega)-\mathbb E\widehat f_{n,M}(\omega)
\ \stackrel{d}{=}\ \sum_j\lambda_{n,j}(G_j^2-1),\qquad
\operatorname{Var}(\widehat f_{n,M})=2\|B_n\|_F^2 .
$$
这里的独立性是高斯经过正交变换而来的，不是把原时间点或一整排周期图格点硬当成独立。

## 16.2 大样本里，局部振荡在协方差下近似只乘一个常数

**命题 16.1（方差常数）。** 对固定 $0<\omega<\pi$，若 $M\to\infty,M/n\to0$，记 $V_w=\int_{-1}^1w(u)^2\,du$，则
$$
\frac nM\operatorname{Var}(\widehat f_{n,M}(\omega))
\longrightarrow f(\omega)^2 V_w .
$$

**证明。** 先用复矩阵 $C_{ij}=w((i-j)/M)e^{i(i-j)\omega}$，所以 $A_n=\operatorname{Re}C/n$。令 $S_h$ 是截断的行平移，$(S_h C)_{ij}=C_{i-h,j}$ 若该行存在，否则为零，则 $\Gamma_n C=\sum_h\gamma(h)S_h C$。对固定 $h$，在没有截断的行内，$S_h C-e^{-ih\omega}C$ 的每项模至多为 $L_w|h|/M$，且每行只有 $O(M+|h|)$ 个可能非零项。边缘失掉至多 $|h|$ 行，各至多 $2M+1$ 项。因此其 Frobenius 范数平方是 $O_h(n/M+M)$，相对 $\|C\|_F$ 的尺度 $\sqrt{nM}$ 可以忽略。$S_hC$ 与 $e^{-ih\omega}C$ 的 Frobenius 范数都至多为 $\|C\|_F=O(\sqrt{nM})$，故先只加有限个 $h$，再用 $\sum_h|\gamma(h)|<\infty$ 控制尾部，可得
$$
\|\Gamma_n C-f(\omega)C\|_F=o(\sqrt{nM}).
$$
取实部、除以 $n$，得到 $\|\Gamma_n A_n-f(\omega)A_n\|_F=o(\sqrt{M/n})$。因 $\|A_n\|_F=O(\sqrt{M/n})$，在
$\|B_n\|_F^2=\operatorname{tr}(\Gamma_n A_n\Gamma_n A_n)$ 中代入上述近似，并用 $|\operatorname{tr}(UV)|\le\|U\|_F\|V\|_F$，得到 $\|B_n\|_F^2=f(\omega)^2\|A_n\|_F^2+o(M/n)$。

最后
$$
\frac nM\|A_n\|_F^2
 =\frac1M\sum_{|h|\le M}(1-|h|/n)w(h/M)^2\cos^2(h\omega).
$$
写 $\cos^2(h\omega)=(1+\cos(2h\omega))/2$。常数部分按 Riemann 和趋于 $V_w/2$；因为固定频率不在端点，$\sum e^{2ih\omega}$ 的任意连续部分和有统一界，靠分部求和，乘上总变差有统一界的权重序列 $(1-|h|/n)w(h/M)^2$ 后，振荡部分除以 $M$ 趋零。再乘高斯方差公式的二即得。 $\square$

在 $\omega=0$ 或 $\pi$ 时，最后的 $\cos^2(h\omega)$ 恒为一，方差常数会变成 $2 f(\omega)^2 V_w$；不能用内部频点的系数。命题处理固定位置，没有同时考虑 $\omega$ 随 $n$ 向端点靠近的过渡区域。更一般的谱估计渐近分布见 [Brillinger 的原论文](https://doi.org/10.1093/biomet/56.2.375)。

## 16.3 先对准期望，再判断能否对准真实谱

**定理 16.2（固定频率的高斯极限）。** 在命题 16.1 条件下，若 $f(\omega)>0$，
$$
\sqrt{n/M}\,\bigl(\widehat f_{n,M}(\omega)-\mathbb E\widehat f_{n,M}(\omega)\bigr)
\Rightarrow N(0,f(\omega)^2 V_w).
$$

**证明。** 样本协方差矩阵的算子范数至多 $\sum_h|\gamma(h)|$，而 $A_n$ 的最大绝对行和为 $O(M/n)$，故 $\|B_n\|_{\mathrm{op}}=O(M/n)$。将第 16.1 节的每项系数乘 $\sqrt{n/M}$，得到 $b_{n,j}=\sqrt{n/M}\lambda_{n,j}$，其最大绝对值是 $O(\sqrt{M/n})\to0$。命题 16.1 给 $2\sum_j b_{n,j}^2\to f(\omega)^2V_w>0$。因 $G_j^2-1$ 有有限三阶绝对矩，Lyapunov 和至多是一固定常数乘 $\max_j|b_{n,j}|\sum_j b_{n,j}^2$，趋于零；独立三角阵中心极限定理给结论。若 $f(\omega)=0$，方差命题仍成立，按此尺度的中心化差趋向零，而没有非退化的区间。 $\square$

这个证明不提供对频点统一的相对误差界。即使固定的谱值为正，若它接近零，有限记录的端点误差对方差常数的相对影响仍可能很大。

若窗满足第十五章的二阶条件，并有 $\sum_h h^2|\gamma(h)|<\infty$，则当 $M\sim c n^{1/5}$、$c>0$ 时，中心改成 $f(\omega)$ 会平移极限均值 $\kappa f''(\omega)/c^{5/2}$。若想直接忽略偏差，可取 $M/n^{1/5}\to\infty$ 且 $M/n\to0$：此时 $\sqrt{n/M}\,(M^{-2}+n^{-1})\to0$。因估计一致，且目标频点谱值为正，可用 $\widehat f_{n,M}(\omega)$ 代入标准误部分；由 Slutsky 定理，只获得该固定频点的渐近置信区间，不是整条曲线的置信带。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 计算 Hann 窗的 $V_w$；再计算三角窗 $w(u)=(1-|u|)_+$ 的 $V_w$。两者若用同样的 $M$，内部频点的方差常数为何不同？

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 对方差 $\sigma^2$ 的高斯白噪声，取 Hann 窗、$M=2$ 和 $\omega=\pi/3$。不用渐近公式，直接算有限 $n>2$ 的 $n\operatorname{Var}(\widehat f_{n,2})$。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 在 $\omega=0$，重新计算矩阵范数里的 Riemann 和，并给仍以 $\sqrt{n/M}$ 缩放的中心极限方差。说明中心极限定理证明是否需要用周期图的端点分布。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 方差为一的高斯白噪声经过滤波 $X_t=\xi_t+\xi_{t-1}/2$，取 Hann 窗，$\omega=\pi/3$，且 $M\sim c n^{1/5}$。以真谱值居中时，求极限正态的均值与方差。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 在二阶窗条件和固定内点 $f(\omega)>0$ 下，取 Hann 窗及 $M=\lfloor n^{1/4}\rfloor$。说明为什么偏差相对标准误消失，并写出一个名义 95% 的逐频点区间。

</div>
