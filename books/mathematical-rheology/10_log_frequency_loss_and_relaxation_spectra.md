# 第十章　在对数频率上，损耗曲线怎样叠成一张谱

把一个 Maxwell 支路的松弛速率乘十，损耗峰也向频率更高处移动十倍。用普通频率作横轴，两处峰的宽度不同；若横轴改成频率的对数，两个峰形其实一样。本章把这个事实写成卷积，先求出峰宽、面积和两端的斜率，再证明一条完全精确的损耗曲线能够唯一决定哪一份松弛谱。这里的「精确」不是说从几个数据点也能辨认，噪声会怎样改变问题留到下一章。

## 10.1 从单一支路的周期解到对数卷积

沿用第八章的非零有限非负谱 $\mu$，它放在松弛速率 $a>0$ 的轴上。每个单位权重支路满足 $\dot\sigma_a+a\sigma_a=\dot\varepsilon$，总应力为 $G_\infty\varepsilon+\int\sigma_a\,d\mu(a)$。若应变为 $A\cos(\omega t)$、$\omega>0$，支路的周期响应是 $\operatorname{Re}[A i\omega e^{i\omega t}/(a+i\omega)]$。若先恒持初始应变使支路初态为零，再开始余弦加载，周期解与实际解之差是一项振幅不超过 $|A|$ 的 $e^{-at}$；逐个 $a$ 趋零，有限谱下支配收敛表明总瞬态趋零。这不要求最低速率远离零，也不意味着总瞬态按统一指数衰减。于是复模量的实部 $E'(\omega)$ 与虚部 $E''(\omega)$ 满足
$$
E'(\omega)-G_\infty=\int\frac{\omega^2}{a^2+\omega^2}\,d\mu(a),\qquad
E''(\omega)=\int\frac{a\omega}{a^2+\omega^2}\,d\mu(a).
\tag{10.1}
$$
这里保持第七章以 $e^{i\omega t}$ 为约定的正损耗符号。

取同一参考速率 $\omega_\circ>0$，使对数的自变量无量纲。记 $\ell=\log(\omega/\omega_\circ)$、$u=\log(a/\omega_\circ)$，把 $\mu$ 通过 $a\mapsto u$ 搬成实轴上的测度 $\nu$。记 $H(\ell)=E''(\omega_\circ e^\ell)$、$S(\ell)=E'(\omega_\circ e^\ell)-G_\infty$。化简 (10.1) 给
$$
H(\ell)=\int K(\ell-u)\,d\nu(u),\qquad
S(\ell)=\int L(\ell-u)\,d\nu(u),\qquad
K(x)=\frac{1}{2\cosh x},\quad L(x)=\frac{1}{1+e^{-2x}} .
\tag{10.2}
$$
这些是核与测度的卷积；$\nu$ 可以有点质量，也可以有密度。令 $m_0=\nu(\mathbb R)$。因 $K\ge0$ 且 $\int_\mathbb R K(x)\,dx=\int_0^\infty(1+s^2)^{-1}\,ds=\pi/2$（置 $s=e^x$），Tonelli 定理给 $\int H(\ell)\,d\ell=(\pi/2)m_0$。这把第七章的有限损耗面积结论推广到连续有限谱。$S$ 的两端值是 $0,m_0$，由 $0<L<1$ 和支配收敛直接得到。对数轴上的两种卷积也见 [连续松弛谱的导数谱方法论文](https://www.sciencedirect.com/science/article/pii/S0377025716000318)。

**例 10.1（同形并不等于同速率）。** 若 $\nu=g\delta_{u_0}$，其峰为 $(g/2)\operatorname{sech}(\ell-u_0)$，最高值 $g/2$ 在 $\ell=u_0$。半高的两点距峰顶在对数轴上都为 $\log(2+\sqrt3)$，因为 $\cosh(\ell-u_0)=2$。对应的两条真实频率相差比 $(2+\sqrt3)^2$。多个支路叠起来时，相邻峰可以融合，因而不能把曲线每处凸起直接数成一个支路。

## 10.2 为什么一条无噪声的损耗曲线有唯一谱

设 Fourier 变换为 $\widehat h(\xi)=\int e^{-i\xi x}h(x)\,dx$；对有限测度改用 $d\nu(x)$。这里 $\xi$ 是对数横轴上的 Fourier 变量，不是机械实验中的角频率 $\omega$。

**命题 10.2（核的非零乘子）。** 对每个实数 $\xi$，
$$
\widehat H(\xi)=\widehat K(\xi)\widehat\nu(\xi),\qquad
\widehat K(\xi)=\frac{\pi}{2\cosh(\pi\xi/2)} .
\tag{10.3}
$$

**证明。** $K$ 可积且 $\nu$ 有限，所以可用 Fubini 交换 Fourier 积分与 $\nu$ 积分，得第一个式子。对第二个，把 $e^{-i\xi z}/(2\cosh z)$ 沿高度为 $\pi$、左右实部为 $\pm R$ 的矩形逆时针积分。竖边因 $|\cosh(\pm R+iy)|\ge|\sinh R|$，积分在 $R\to\infty$ 时消失。上沿移回实轴时，$\cosh(z+i\pi)=-\cosh z$，指数多出 $e^{\pi\xi}$，再计入上沿反向，因此上下边总贡献 $(1+e^{\pi\xi})\widehat K(\xi)$。唯一的极点为 $i\pi/2$，留数是 $e^{\pi\xi/2}/(2i)$。留数定理给总积分 $\pi e^{\pi\xi/2}$，除开便是 (10.3)。

**定理 10.3（精确数据的辨认范围）。** 在有限松弛谱模型下，完整的 $H$ 唯一决定 $\nu$。即使只在一个非空开区间上知道 $H$ 的所有精确函数值，结论也一样。不过 $G_\infty$ 不在损耗曲线内，不能从 $H$ 确定。

**证明。** 若两条损耗曲线在整条实轴相同，由 (10.3) 及 $\widehat K>0$，两谱之差 $\eta$ 的 Fourier 变换恒为零。为说明为何这足够，取任意宽度 $\sigma>0$ 的归一化高斯核 $\phi_\sigma$，其 Fourier 变换为 $e^{-\sigma^2\xi^2/2}$。用高斯的 Fourier 逆变换并交换可积的频率积分与有限测度积分，得 $\phi_\sigma*\eta=0$。因此每个连续紧支撑测试函数 $f$ 满足 $\int (f*\phi_\sigma)\,d\eta=0$。随着 $\sigma\downarrow0$，$f*\phi_\sigma$ 一致趋于 $f$（将卷积分为小位移与高斯尾两段），故 $\int f\,d\eta=0$，从而有限测度 $\eta=0$。

若只在一个实开区间相同，分别用 (10.2) 延拓到复带 $|\operatorname{Im}\ell|<\pi/2$。每个 $K(\ell-u)$ 在该带全纯，任一较窄闭子带内，由 $|\cosh(x+iy)|^2=\sinh^2 x+\cos^2 y$ 得一致有界；结合 $\nu$ 有限，可交换局部闭路积分与 $\nu$ 积分，Morera 定理给 $H$ 全纯。全纯恒等定理于是给整条实轴上的相同，再归到上一段的论证。最后，(10.1) 中 $G_\infty$ 只加入实部；只要允许改它，就有不同材料给同一损耗曲线。这些结论没有给出从有限个带噪声数据恢复谱的稳定性。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 一个支路的权重为 $3$、速率为 $2\omega_\circ$。给出损耗峰的真实频率、峰值、两个半高频率，以及全对数频率轴上的损耗面积。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 把所有松弛速率同时乘 $\lambda>0$，权重和 $G_\infty$ 不变。求新 $H,S$ 与原曲线的关系，并说明哪些量仍可通过总面积校验。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 设对数速率谱为 $g(\delta_{-s}+\delta_s)$，其中 $g>0,s>0$。说明 $\ell=0$ 是损耗曲线的驻点，算出 $H''(0)$ 的符号随 $s$ 的变化。该驻点测试能否直接数出所有峰？

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 对 (10.2) 的 $S$ 在 $\ell$ 求导，证明导数严格为正，并求 $\int_{\mathbb R}S'(\ell)d\ell$；将它与损耗面积相比较。说明这些面积为什么不能区分同总质量但速率不同的两种谱。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 直接从 (10.1) 计算 $\lim_{\omega\downarrow0}E''(\omega)/\omega$ 和 $\lim_{\omega\uparrow\infty}\omega E''(\omega)$。不假设相应速率矩有限，注明所用的收敛定理。

</div>
