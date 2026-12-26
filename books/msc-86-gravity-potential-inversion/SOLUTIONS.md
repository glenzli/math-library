# 习题解答

以下的 $L^2$ 范数均以归一化的环面测度计算。特别地，$\|\cos(nx_1)\|_2^2=\|\sin(nx_1)\|_2^2=1/2$，而实模态 $\varphi_n=\sqrt2\cos(nx_1)$ 的范数为 $1$。

## 第一章

<div data-mb-solution="single-five-wave-number-jump-answer" data-mb-for="single-five-wave-number-jump">

**1.1** $\cos(3x_1+4x_2)$ 对应波数 $(3,4)$ 与 $(-3,-4)$，两者的模都为 $5$。因此

$$
U(x,z)=-\frac{C}{10}e^{-5|z+1|}\cos(3x_1+4x_2).
$$

薄层上侧的导数迹为 $(C/2)\cos(3x_1+4x_2)$，下侧为 $-(C/2)\cos(3x_1+4x_2)$，所以差恰是 $\sigma$。当 $z=2$ 时，$y(2)=Ce^{-15}\cos(3x_1+4x_2)$。

</div>

<div data-mb-solution="nonzero-zero-mode-affine-potential-answer" data-mb-for="nonzero-zero-mode-affine-potential">

**1.2** 取 $u_0(z)=c|z+d|/2$。它连续，上侧导数为 $c/2$，下侧导数为 $-c/2$，所以二阶分布导数为 $c\,\delta(z+d)$。任何解的两侧都是仿射函数，若两端有界，两个斜率都必须为零，然而它们之差应为 $c\ne0$，矛盾。

</div>

<div data-mb-solution="two-mode-upward-continuation-answer" data-mb-for="two-mode-upward-continuation">

**1.3** 两个波数模分别为 $1$ 和 $2$。抬高 $\log2$ 后乘子分别是 $1/2$ 与 $1/4$，所以 $y(\log2)=\frac12\cos x_1+\frac34\sin(2x_2)$。两项正交，故范数平方为 $\frac12[(1/2)^2+(3/4)^2]=13/32$。

</div>

<div data-mb-solution="sharp-upward-continuation-norm-answer" data-mb-for="sharp-upward-continuation-norm">

**1.4** 取 $f=\cos x_1$，便有 $A_h f=e^{-h}f$，所以常数不能变小。一般地，Parseval 给

$$
e^{-2h}\|f\|_2^2-\|A_hf\|_2^2
=\sum_{k\ne0}(e^{-2h}-e^{-2hq_k})\,|\widehat f(k)|^2.
$$

每项都非负，且 $q_k>1$ 时括号严格为正。等号因此恰好要求所有 $q_k>1$ 的系数为零。

</div>

<div data-mb-solution="horizontal-and-vertical-field-norms-answer" data-mb-for="horizontal-and-vertical-field-norms">

**1.5** 对每个非零波数，水平梯度的向量系数是 $ik\,\widehat U(k,z)$，总平方大小为 $q_k^2|\widehat U(k,z)|^2$。在上方，$\widehat{\partial_z U}(k,z)=-q_k\widehat U(k,z)$，平方大小相同。对 $k$ 求和便得范数等式。

若 $\sigma=\cos x_1$，则上方 $U=-e^{-(z+d)}\cos x_1/2$。在 $x_1=0$，水平梯度为零，而 $\partial_z U=e^{-(z+d)}/2>0$。两种导数的范数相同并不会给出逐点的大小关系。

</div>

## 第二章

<div data-mb-solution="exponential-data-range-criterion-answer" data-mb-for="exponential-data-range-criterion">

**2.1** 给定的源若存在，它的 $\varphi_n$ 系数必须为 $e^{-(\beta-d)n}$。平方和 $\sum_{n\ge1}e^{-2(\beta-d)n}$ 在且仅在 $\beta>d$ 时收敛。所以 $y_\beta$ 在像空间中当且仅当 $\beta>d$。取 $\beta=d$ 时，每个有限部分和都在像里，部分和在 $L^2$ 中收敛到 $y_d$，但是 $y_d$ 不在像里；故像空间不闭。

</div>

<div data-mb-solution="exact-inverse-norm-on-finite-modes-answer" data-mb-for="exact-inverse-norm-on-finite-modes">

**2.2** 在 $0<q_k\le N$ 的子空间中，各逆乘子都不超过 $e^{dN}$，故 Parseval 给出这个上界。取数据 $y=\varphi_N$，其波数模正好为 $N$，逆像是 $e^{dN}\varphi_N$，达到上界。$d=\log2$ 时逆像即为 $2^N\varphi_N$。

</div>

<div data-mb-solution="same-exterior-field-at-two-sheet-depths-answer" data-mb-for="same-exterior-field-at-two-sheet-depths">

**2.3** 原数据为 $e^{-2(z+1)}\cos(2x_1)$。若在深度 $2$ 使用振幅 $B$，则数据为 $Be^{-2(z+2)}\cos(2x_1)$，要在各 $z$ 相等须 $B=e^2$。公共位势为

$$
U=-\frac14 e^{-2(z+1)}\cos(2x_1),\qquad z\ge0,
$$

因为数据是 $2U_z$ 且每一项内的竖直指数导数是 $-2$。

</div>

<div data-mb-solution="two-layer-silent-pair-answer" data-mb-for="two-layer-silent-pair">

**2.4** 由 (2.4) 取浅层密度为

$$
-A_{\log2}w=-\tfrac12\cos x_1+\tfrac14\sin(2x_2).
$$

深层各项上延到浅层深度时正好变成 $\tfrac12\cos x_1-\tfrac14\sin(2x_2)$。浅层和这张等效密度图相加为零，再上延到任何 $z\ge0$ 仍为零。

</div>

<div data-mb-solution="two-sided-data-independence-answer" data-mb-for="two-sided-data-independence">

**2.5** 记 $q=q_k$。上侧数据在波数 $k$ 的系数为 $e^{-qd_1}\widehat\sigma_1+e^{-qd_2}\widehat\sigma_2$。从薄层下方求 $-2U_z$，由 (1.2) 得下侧系数为 $e^{-q(H-d_1)}\widehat\sigma_1+e^{-q(H-d_2)}\widehat\sigma_2$。系数矩阵行列式是

$$
e^{-q(H+d_1-d_2)}-e^{-q(H+d_2-d_1)}
=2e^{-qH}\sinh(q(d_2-d_1))>0 .
$$

因此在每个非零波数上都可唯一区分两层的系数。零模本来已固定为零，故来自模型的这组精确数据确定两张源图。

</div>

## 第三章

<div data-mb-solution="single-mode-noise-saturates-gain-answer" data-mb-for="single-mode-noise-saturates-gain">

**3.1** 取 $\eta=\delta\varphi_N$，其范数为 $\delta$。真正的源为零，所以输出误差恰是 $\delta e^{dN}\varphi_N$，范数为 $\delta e^{dN}$。若截止设为 $N+1$，同样取噪声集中在模式 $\varphi_{N+1}$，得到新的最坏放大 $\delta e^{d(N+1)}$。由 (3.1) 两值也都是对应的上界，因此恰好相差一倍因子 $e^d$。

</div>

<div data-mb-solution="first-discarded-mode-bias-answer" data-mb-for="first-discarded-mode-bias">

**3.2** 该源的全部数据集中在波数 $N+1$，截止 $N$ 后输出为零。实际误差为 $R(1+(N+1)^2)^{-s/2}$，而 (3.1) 的尾项范数上界为 $R(1+N^2)^{-s/2}$。实际值与上界的比是 $\bigl[(1+N^2)/(1+(N+1)^2)\bigr]^{s/2}$，趋于 $1$。

</div>

<div data-mb-solution="numerical-cutoff-upper-and-lower-errors-answer" data-mb-for="numerical-cutoff-upper-and-lower-errors">

**3.3** 对 $N=8$，$e^{dN}\delta=2^{8-16}=1/256$，而 $R(1+N^2)^{-s/2}=1/65$。所以 (3.1) 给出的误差范数上界为 $\sqrt{256^{-2}+65^{-2}}$。取 $\sigma_\pm=\pm\varphi_{16}/257$，它们均满足 $H^2$ 范数为 $1$。其数据范数为 $2^{-16}/257$，小于允许噪声。分别加上相反噪声可得到相同零数据，而两源相距 $2/257$，所以任意规则的最坏误差至少为 $1/257$。

</div>

<div data-mb-solution="l2-prior-without-uniform-convergence-answer" data-mb-for="l2-prior-without-uniform-convergence">

**3.4** 给定 $\delta>0$，取足够大的 $n$ 使 $Re^{-dn}\le\delta$，设两个源为 $\pm R\varphi_n$。它们的 $L^2$ 范数都为 $R$，其数据可以分别用允许的相反噪声消掉。零数据的共同输出到两源之一的距离至少为 $R$。始终输出零的规则对任一允许源的误差不超过 $R$，故最坏误差的最优值恰为 $R$。

</div>

<div data-mb-solution="fractional-log-cutoff-and-aggressive-limit-answer" data-mb-for="fractional-log-cutoff-and-aggressive-limit">

**3.5** 当 $\vartheta L/d\ge2$，所选 $N$ 至少为 $\vartheta L/(2d)$，所以尾项范数不超过 $R(2d/\vartheta)^sL^{-s}$。噪声项满足 $\delta e^{dN}\le R e^{-(1-\vartheta)L}$。固定 $0<\vartheta<1$ 时这个指数同样由常数乘 $L^{-s}$ 控制。若 $\vartheta=1$，取一组 $\delta_n=Re^{-dn}$，此时 $L=dn$、$N=n$。令 $\sigma=0$，$\eta_n=\delta_n\varphi_n$，则 $\delta_n\to0$ 而反算误差始终为 $e^{dn}\delta_n=R$。

</div>
