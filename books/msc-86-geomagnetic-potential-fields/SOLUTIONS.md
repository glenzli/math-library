# 习题解答

## 第一章

<div data-mb-solution="geomagnetic-uniform-field-answer" data-mb-for="geomagnetic-uniform-field">

**练习 1.1 解。** 取 $\Phi(x)=-cx_3$，则 $-\nabla\Phi=c\mathbf e_3$。在球面上，
$$
B_r=c\omega_3,\qquad
\mathbf B_{\mathrm{tan}}=c(\mathbf e_3-\omega_3\omega).
$$
径向分量为角向奇函数，故 $r^2\int_{\mathbb S^2}c\omega_3\,\mathrm d\omega=0$。磁场也可在整个球内保持常值和无散，因此由散度定理同样得到零磁通。

</div>

<div data-mb-solution="geomagnetic-radial-flux-mode-answer" data-mb-for="geomagnetic-radial-flux-mode">

**练习 1.2 解。** 写 $\mathbf B=(f(r)/r)x$，由乘积法则，
$$
\nabla\cdot\mathbf B=r\frac{\mathrm d}{\mathrm dr}\frac{f(r)}r+3\frac{f(r)}r
=f'(r)+\frac{2f(r)}r=\frac{(r^2f(r))'}{r^2}.
$$
因此无散等价于 $r^2f(r)$ 恒定。球面的面积是 $4\pi r^2$，故 $f(r)=Q/(4\pi r^2)$。由 $-\partial_r\Phi=f(r)$ 得 $\Phi=Q/(4\pi r)+\mathrm{const}$。若存在所围球内的光滑无散延拓，整球的散度积分为零，其边界磁通也是零，故只能取 $Q=0$。

</div>

<div data-mb-solution="geomagnetic-dipole-axes-answer" data-mb-for="geomagnetic-dipole-axes">

**练习 1.3 解。** 在 $x=2\mathbf e_1$，$m\cdot\omega=1$，偶极场为 $(3\mathbf e_1-\mathbf e_1)/8=\mathbf e_1/4$，径向分量为 $1/4$。在 $x=2\mathbf e_3$，$m\cdot\omega=0$，偶极场为 $-\mathbf e_1/8$，其径向分量为零。半径变到 $4$ 后，两个场均乘以 $(2/4)^3=1/8$，分别成为 $\mathbf e_1/32$ 与 $-\mathbf e_1/64$。第二个方向的径向分量保持为零。

</div>

<div data-mb-solution="geomagnetic-shell-boundary-orientation-answer" data-mb-for="geomagnetic-shell-boundary-orientation">

**练习 1.4 解。** 按远离球心的方向，两球通量分别为 $4\pi\cdot1^2\cdot2=8\pi$ 和 $4\pi\cdot2^2\cdot(1/2)=8\pi$。把它们作为壳边界时，内球外法向指向球心，因此壳的净流出为 $8\pi-8\pi=0$，符合散度定理。取 $\mathbf B=2\omega/r^2=-\nabla(2/r)$，在壳内无旋且无散，满足两边界读数。若同时要求零总磁通，给定边界数据中的 $8\pi$ 通量无法改变，所以无解。

</div>

<div data-mb-solution="geomagnetic-dipole-shell-energy-answer" data-mb-for="geomagnetic-dipole-shell-energy">

**练习 1.5 解。** 球面对换坐标的对称性使 $\int\omega_i^2$ 对三个坐标相同，而 $\sum_i\omega_i^2=1$，故每个积分为 $4\pi/3$。对 $i\ne j$，反射第 $i$ 坐标表明 $\int\omega_i\omega_j=0$。展开即可得所给的角向积分。又由偶极场的向量式，
$$
|\mathbf B|^2=\frac{|m|^2+3(m\cdot\omega)^2}{r^6}.
$$
乘以体积元中的 $r^2$，再作角向和径向积分，得到
$$
\frac12\int_{a<|x|<b}|\mathbf B|^2\,\mathrm dx
=4\pi |m|^2\int_a^b r^{-4}\,\mathrm dr
=\frac{4\pi}{3}|m|^2(a^{-3}-b^{-3}).
$$

</div>

## 第二章

<div data-mb-solution="geomagnetic-degree-zero-branch-answer" data-mb-for="geomagnetic-degree-zero-branch">

**练习 2.1 解。** 次数零方程是 $(r^2 f_{00}')'=0$，积分两次写成 $f_{00}=A_{00}+C_{00}/r$。故径向系数为 $g_{00}=-f_{00}'=C_{00}/r^2$。在半径 $R$ 的径向平均数据能给出 $C_{00}=R^2g_{00}(R)$，而 $A_{00}$ 是常数势的系数，任何磁场分量对它都不敏感。因 $\int Y_{00}\,\mathrm d\omega=\sqrt{4\pi}$，零总磁通迫使 $C_{00}=0$，$A_{00}$ 可自由选定。

</div>

<div data-mb-solution="geomagnetic-one-radius-null-mode-answer" data-mb-for="geomagnetic-one-radius-null-mode">

**练习 2.2 解。** 对势作径向负导数得
$$
B_r=(-2+2r^{-3})Y.
$$
所以 $r=1$ 的径向场为零，而 $r=2$ 的径向场为 $-7Y/4$。在 $r=1$，势的角向部分为 $3Y$，故切向场是 $-3\nabla_{\mathbb S^2}Y$。次数一的非零球谐不是常函数，其切向梯度不恒为零。仅用 $r=1$ 的径向数据无法区分这个场和零场，加上 $r=2$ 的径向数据或 $r=1$ 的切向数据均能区分。

</div>

<div data-mb-solution="geomagnetic-two-radii-degree-one-answer" data-mb-for="geomagnetic-two-radii-degree-one">

**练习 2.3 解。** 次数一的内源径向倍率在这两个半径之间为 $2^{-3}=1/8$，外源倍率为 $2^0=1$。两式是 $I+E=10$、$I/8+E=3$，相减得 $I=8$，继而 $E=2$。在 $R_1=1$ 有 $I=2C$、$E=-A$，所以 $C=4,A=-2$。径向函数为 $g(r)=2+8r^{-3}$，代入 $r=1,2$ 分别得到 $10,3$。

</div>

<div data-mb-solution="geomagnetic-single-radius-full-vector-answer" data-mb-for="geomagnetic-single-radius-full-vector">

**练习 2.4 解。** 在 $R=1$，势与径向方程分别为
$$
A+C=5,\qquad -2A+3C=1.
$$
用 $2$ 倍第一式加到第二式，得 $5C=11$，所以 $C=11/5$、$A=14/5$。若只有径向系数，保留下来的是 $-2A+3C=1$ 一条方程。解集为一条仿射直线，仍有一个实自由度。

</div>

<div data-mb-solution="geomagnetic-two-radii-nearby-conditioning-answer" data-mb-for="geomagnetic-two-radii-nearby-conditioning">

**练习 2.5 解。** 写分母为 $D=(1+\varepsilon)^{\ell-1}-(1+\varepsilon)^{-\ell-2}$，固定 $\ell$ 后在 $\varepsilon=0$ 作一次 Taylor 展开，
$$
D=(2\ell+1)\varepsilon+O(\varepsilon^2).
$$
定理 2.2 的公式中，$g_2$ 增加 $\delta$ 使 $I$ 改变 $-\delta/D$、使 $E$ 改变 $\delta/D$。当两半径趋近时，$D$ 按一阶趋零，所以固定的非零外球面误差会在两支中被放大，放大倍数渐近于 $1/[(2\ell+1)\varepsilon]$。这两个误差在内球面的总和 $I+E$ 中仍然抵消。

</div>

## 第三章

<div data-mb-solution="geomagnetic-continuation-two-modes-answer" data-mb-for="geomagnetic-continuation-two-modes">

**练习 3.1 解。** $q=2/3$。次数一的倍率为 $(2/3)^3=8/27$，次数二的倍率为 $(2/3)^4=16/81$，故外球径向场为
$$
g=\tfrac89Y_{10}-\tfrac{32}{81}Y_{20}.
$$
在零平均 $L^2$ 上，所有倍率至多为次数一的 $8/27$，且对任何次数一的归一化球谐取到。算子范数因此为 $8/27$。

</div>

<div data-mb-solution="geomagnetic-downward-indistinguishable-noise-answer" data-mb-for="geomagnetic-downward-indistinguishable-noise">

**练习 3.2 解。** 因 $q^{\ell+2}\to0$，取足够大的 $\ell$ 使它至多为 $\delta$。第一种情形取 $f=0,\epsilon=0$。第二种取 $f=Y_{\ell0}$、$\epsilon=-q^{\ell+2}Y_{\ell0}$。两者都满足观测噪声约束，且 $y=T_qf+\epsilon=0$。两真实场的 $L^2$ 距离为 $1$。任何确定性重建在数据零时输出同一个元素 $z$。由三角不等式，$\|z\|_2+\|z-Y_{\ell0}\|_2\ge1$，所以两误差中至少有一个不小于 $1/2$。

</div>

<div data-mb-solution="geomagnetic-external-branch-multiplier-answer" data-mb-for="geomagnetic-external-branch-multiplier">

**练习 3.3 解。** 径向场为 $B_r=-2rY_{20}$，所以半径 $1,2$ 上的系数依次为 $-2,-4$。若错误地按纯内源型从半径 $2$ 下延到 $1$，会把系数乘以 $(2/1)^{2+2}=16$，得到 $-64$。正确的外源型下延倍率是 $1/2$，因为这一个径向模式与 $r$ 成正比。

</div>

<div data-mb-solution="geomagnetic-truncation-bound-equality-answer" data-mb-for="geomagnetic-truncation-bound-equality">

**练习 3.4 解。** 取
$$
f=\frac{M_s}{[1+(L+1)(L+2)]^{s/2}}Y_{L+1,0},
\qquad \epsilon=\delta Y_{L,0}.
$$
真实场的谱先验平方和恰为 $M_s^2$，由于只含舍去的首个次数。噪声范数恰为 $\delta$，并且放在保留区间中放大率最大的次数。反算误差的两个分量正交，其平方范数为
$$
q^{-2(L+2)}\delta^2+\frac{M_s^2}{[1+(L+1)(L+2)]^s},
$$
故定理的上界取等号。两种场都只涉及有限球谐系数，计算不依赖级数在边界的收敛行为。

</div>

<div data-mb-solution="geomagnetic-cutoff-convergence-answer" data-mb-for="geomagnetic-cutoff-convergence">

**练习 3.5 解。** 代入 $q=1/2$、$\delta=2^{-2n}$、$L=n$，噪声项为 $2^{2(n+2)}2^{-4n}=2^{4-2n}$。先验项用 $s=1$、$M_1^2=4$ 后为 $4/[1+(n+1)(n+2)]$。平方误差满足
$$
\|f_n(y)-f\|_2^2\le 2^{4-2n}+\frac{4}{1+(n+1)(n+2)}\longrightarrow 0.
$$
第一项指数衰减，第二项因分母二次增长趋零，所以原误差的范数也趋零。

</div>
