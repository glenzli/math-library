# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

这是临界阻尼，$g(t)=te^{-2t}$，$g'(t)=e^{-2t}(1-2t)$。取 $t=0$ 得 $g(0)=0,g'(0)=1$。再求导得 $g''(t)=e^{-2t}(-4+4t)$，故 $g''(0)=-4$，也等于脉冲方程给出的 $-2\gamma g'(0)-\omega_0^2g(0)$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

当 $t=\pi/\nu$，有 $\sin(\nu t)=0$，故 $g(t)=0$，从命题 1.2 得协方差为零。两个方差都是在 $[0,t]$ 上积平方所得。因为 $g'(0)=1$、$g(s)>0$ 在足够小的正 $s$ 上成立，所以两个积分都严格为正。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

因为随机积分的均值为零，均值位移满足齐次二阶振子方程。$g$ 与 $g'$ 都满足该常系数齐次方程，因而 $a(t)=g'(t)+2\gamma g(t)$ 也满足。它的初值为 $a(0)=1$，且 $a'(0)=g''(0)+2\gamma g'(0)=0$。因此 $q_0a(t)+v_0g(t)$ 满足所求的初位移与初速度，由唯一性得到结论。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

$g(0)=0,g'(0)=1$ 给出 $g(t)/t\to1$。所以
$$
\frac{\operatorname{Cov}(q_t,v_t)}{t^2}
=\frac{\sigma^2}{2}\left(\frac{g(t)}t\right)^2\longrightarrow\frac{\sigma^2}{2}.
$$
两个方差和协方差都含因子 $\sigma^2$，因此 $\sigma$ 加倍时三者均乘以 $4$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

$\mu=\sqrt{(5/2)^2-2^2}=3/2$。把双曲正弦拆成两个指数，
$$
g(t)=\frac{e^{-(\gamma-\mu)t}-e^{-(\gamma+\mu)t}}{2\mu}
=\frac{e^{-t}-e^{-4t}}{3}.
$$
两项都衰减，其中 $e^{-t}/3$ 的指数模较小，故控制长时尾部。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

平稳速度方差为 $36/(4\cdot2)=9/2$，位移方差为 $(9/2)/9=1/2$，协方差为零。两种平均能量都为 $9/4$，所以平均总机械能为 $9/2$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

暂态协方差为 $\Sigma(t)=\sigma^2\int_0^t e^{sA}bb^\top e^{sA^\top}\,\mathrm ds$，所以
$$
\Sigma'(0)=\sigma^2bb^\top
=\begin{pmatrix}0&0\\0&\sigma^2\end{pmatrix}.
$$
位移方差的初始斜率是零，因为随机冲量先进入速度，位移需对速度积分。速度方差的初始斜率是 $\sigma^2$，对应布朗增量方差正比于时间。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

固定 $\sigma$ 时，位移方差为 $\sigma^2/(4\gamma\omega_0^2)$，加倍 $\gamma$ 使比值为 $1/2$。固定 $T$ 时必须把 $\sigma^2$ 同时加倍，位移方差仍为 $T/\omega_0^2$，比值为 $1$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

能量公式在 $\gamma=0$ 时给出 $\langle\mathcal E_t\rangle=\langle\mathcal E_0\rangle+(\sigma^2/2)t$。若存在具有有限二阶矩的不变分布，从它出发这项平均应随时间恒定；但 $\sigma>0$ 使它严格上升，得到矛盾。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

平稳时令 $X=v_t/\sqrt T$、$Y=\omega_0q_t/\sqrt T$，两者独立、均服从标准正态。则 $\mathcal E_t=T(X^2+Y^2)/2$。在二维正态密度中积半径 $r>\sqrt{2E_0/T}$ 的区域，
$$
\mathbb P(\mathcal E_t>E_0)
=\int_{\sqrt{2E_0/T}}^\infty r e^{-r^2/2}\,\mathrm dr
=e^{-E_0/T}.
$$
角向积分的 $2\pi$ 正好抵消二维密度的归一常数。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

有 $\omega_0^2-2\gamma^2=4-2=2$，故峰值角频率为 $\pm\sqrt2$。代入谱公式，
$$
S_q(\pm\sqrt2)=\frac4{(4-2)^2+4\cdot 2}=\frac13,\qquad
S_q(0)=\frac4{16}=\frac14 .
$$

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

欠阻尼要求 $\gamma<\omega_0$，位移谱没有非零峰值则要求 $\omega_0^2\le2\gamma^2$。因为 $\gamma>0$，两条件交集为 $[\omega_0/\sqrt2,\omega_0)$。$\gamma=3\omega_0/4$ 满足 $1/2<9/16<1$，所以属于这个区间。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

对 $t\ge0$，$g'(t)+2\gamma g(t)=e^{-\gamma t}(1-\gamma t+2\gamma t)=e^{-\gamma t}(1+\gamma t)$。将相关作偶延拓，得到 $R_q(t)=P e^{-\gamma|t|}(1+\gamma|t|)$。右侧导数在零处为 $P(-\gamma+\gamma)=0$，偶性使左导数也为零，所以一阶导数存在且等于零。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

速度的响应核为 $g'$。与位移谱证明相同，对其相关函数取 Fourier 变换得到 $S_v=\sigma^2|\widehat{g'}|^2$。分部积分由 $g(0)=0$、$g(\infty)=0$ 得 $\widehat{g'}=i\Omega\widehat g$，所以 $S_v=\Omega^2S_q$。$\Omega=0$ 时速度谱为零；在 $\Omega\ne0$ 时将分子与分母同除以 $\Omega^2$，
$$
S_v(\Omega)=\frac{\sigma^2}{4\gamma^2+(\omega_0^2-\Omega^2)^2/\Omega^2}.
$$
分母在 $\Omega^2=\omega_0^2$ 取最小值 $4\gamma^2$，所以两个峰位于 $\pm\omega_0$，峰值为 $\sigma^2/(4\gamma^2)$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

位移谱分母除以 $\Omega^4$ 后趋于 $1$，故 $\Omega^4 S_q(\Omega)\to\sigma^2$。又 $\Omega^2 S_v(\Omega)=\Omega^4S_q(\Omega)$，第二极限也是 $\sigma^2$。相应尾部由常数乘 $|\Omega|^{-4}$ 和 $|\Omega|^{-2}$ 控制，所以双边高频尾积分都有限。

</div>
