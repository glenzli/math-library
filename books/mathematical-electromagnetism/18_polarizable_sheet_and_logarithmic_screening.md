# 第十八章　可极化介电片上的点电荷：近处为什么是对数势

如果把一片介电材料压到零厚，却仍让它沿平面极化，那么远处的电场可以像普通三维库仑场，贴近表面的电势却不再按距离倒数增长。这不是把静电问题整个改成二维 Poisson 方程；电通量仍往片的两侧流，只是片内新出现的极化电荷同时参与了边界条件。下面直接从通量跳跃导出有效波数乘子，用一个正积分展示近处、远处以及两者之间的连续过渡。

## 18.1　面极化进入通量跳跃

令平面 $z=0$ 上下两侧的介电率分别为 $\varepsilon_+,\varepsilon_->0$。面上有自由电荷分布 $\sigma$；用电势迹 $\varphi(x_\parallel)=\Phi(x_\parallel,0)$，假定各向同性的面内极化为 $P_s=-\chi_s\nabla_\parallel\varphi$，其中 $\chi_s\geq0$ 是面极化率。片没有法向偶极层，故电势连续；面束缚电荷为 $-\nabla_\parallel\cdot P_s=\chi_s\Delta_\parallel\varphi$。这是一张面内线性介电片，不包含自由载流子重排，也不适用于任意原子尺度。

用第十七章的二维 Fourier 约定，令 $k=|\xi|>0$。两半空间中衰减的同频解是 $\widehat\Phi(\xi,z)=\widehat\varphi(\xi)e^{-k|z|}$。将法向取为从下往上，$D_z(0^+)-D_z(0^-)=\sigma-\nabla_\parallel\cdot P_s$。因此
$$
\widehat\varphi(\xi)=\frac{\widehat\sigma(\xi)}
 {S k+\chi_s k^2},\qquad S=\varepsilon_++\varepsilon_-,\qquad r_0=\frac{\chi_s}{S}.
\tag{18.1}
$$
$S k$ 是两侧半空间流出的通量贡献，$\chi_s k^2$ 是片内极化贡献。对 $k>0$，两项同号，所以没有凭空出现某个静态共振。若写成相对于无片界面的响应，不同空间频率乘 $1/(1+r_0k)$；不能用一个与频率无关的有效介电率代替。二维绝缘片的这类屏蔽可对照 [Cudazzo、Tokatly 与 Rubio 的原始分析](https://doi.org/10.1103/PhysRevB.84.085406)。

## 18.2　点源的波数积分怎样变成正核

取自由点电荷 $Q$ 在原点的片上位置，设 $r=|x_\parallel|>0$。若 $\chi_s>0$，定义 $I(a)=\int_0^\infty e^{-t}(t^2+a^2)^{-1/2}dt$，$a>0$。

**命题 18.1（介电片的 Rytova–Keldysh 型核）。** 电势可写为
$$
\varphi(r)=\frac{Q}{2\pi S}\int_0^\infty
                     \frac{J_0(kr)}{1+r_0k}\,dk
=\frac{Q}{2\pi S}\int_0^\infty
                 \frac{e^{-t}}{\sqrt{r^2+r_0^2t^2}}\,dt
=\frac{Q}{2\pi\chi_s} I(r/r_0).
\tag{18.2}
$$
首个积分可按 Abel 极限读；$\chi_s=0$ 时仍可用中间式，得到 $Q/(2\pi S r)$。

**证明。** 二维逆变换的角平均是 $J_0$，径向测度为 $k\,dk$，它约去 (18.1) 的一个 $k$。加入 $e^{-\delta k}$、$\delta>0$，用 $(1+r_0k)^{-1}=\int_0^\infty e^{-t-r_0kt}dt$，此时可以绝对换序。对 $b>0$，$\int_0^\infty e^{-bk}J_0(kr)\,dk=(b^2+r^2)^{-1/2}$：由 $J_0$ 的角平均，先把 $k$ 积掉成 $(b-\mathrm ir\cos\theta)^{-1}$；取实部后，一段四分之一圆周上以 $\tan\theta$ 换元就得到该式。取 $b=\delta+r_0t$ 并令 $\delta\downarrow0$，新的核由 $e^{-t}/r$ 支配，得到中间式。最后取出 $r_0$ 即得 $I$ 的表示。证毕。

可把中间式理解为加权的三维库仑核，纵向距离连续分布而非另一个真实电荷；它也直接证明对 $Q>0$ 势正、随 $r$ 严格递减，并严格小于无介电片的势。

## 18.3　对数区和库仑区不共用一个衰减幂次

**命题 18.2（同一核的两端）。** 固定 $\chi_s>0$，$\gamma_{\rm E}$ 表示 Euler 常数。则
$$
\begin{aligned}
\varphi(r)&=\frac{Q}{2\pi\chi_s}
 \left[\log(2r_0/r)-\gamma_{\rm E}+O(r/r_0)\right],&& r/r_0\downarrow0,\\
\varphi(r)&=\frac{Q}{2\pi S r}
 \left[1-\frac{r_0^2}{r^2}+O\left(\frac{r_0^4}{r^4}\right)\right],
 &&r/r_0\to\infty.
\end{aligned}
\tag{18.3}
$$

**证明。** 在 $I(a)$ 中把 $e^{-t}$ 拆成 $\mathbf1_{0<t<1}$ 和剩余 $g(t)$。第一项精确为 $\operatorname{arsinh}(1/a)=\log(2/a)+O(a^2)$。$g(t)$ 在零附近为 $O(t)$；把其积分的分母从 $\sqrt{t^2+a^2}$ 换成 $t$ 时，在 $0<t<a$ 的绝对误差为 $O(a)$，在 $t\geq a$ 用 $(1/t)-(t^2+a^2)^{-1/2}\leq a^2/(2t^3)$ 也给 $O(a)$。极限常数 $\int_0^\infty g(t)\,dt/t=-\gamma_{\rm E}$ 可由 $\Gamma(s)-1/s$ 在 $s\downarrow0$ 的常数项得到。远处则从 (18.2) 中提出 $1/r$，用 $(1+x)^{-1/2}=1-x/2+O(x^2)$（余项对 $x\geq0$ 可统一取常数）逐项积分；$\int_0^\infty e^{-t}t^2dt=2$ 且四次矩有限。证毕。

$-d\varphi/dr$ 在近处从 $1/r$ 量级开始，远处才恢复为 $1/r^2$。这些说法长在这个理想片模型中；若真实薄膜仍有非零厚度，三维近场最终如何恢复，下一章再用厚膜的解与薄片极限比较。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**练习 18.1（没有面极化时的介电界面）。** 令 $\chi_s=0$，直接算片上的点源势，并解释同一种介质上下夹住点源时为什么恢复 $1/(4\pi\varepsilon r)$ 的系数。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2（两种格距，哪一种极化更强）。** 对两条水平正弦电荷条纹取相同幅度，波数分别为 $k$ 与 $2k$。求介电片相对于无片界面的振幅缩减；当 $k r_0=1$ 时具体比较这两个数，不把无片的原始响应混进去。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3（远处再留一项）。** 由正核求 (18.3) 远距离展开中 $r^{-5}$ 项，并给一个能控制换序的误差界。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4（力的近远关系不靠正式求导级数）。** 从 (18.2) 在任意固定 $r>0$ 处对 $r$ 求负导数。证明 $\chi_s>0$ 时径向场在近处的首项为 $Q/(2\pi\chi_s r)$，并求远处首阶。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5（片内有两个主轴）。** 若 $P_s=-C\nabla_\parallel\varphi$，其中 $C=\operatorname{diag}(\chi_1,\chi_2)$、$\chi_i>0$，求 (18.1) 的替代式，比较沿两个坐标轴的屏蔽长度。什么时候还能用一个与方向无关的标量 $r_0$？

</div>
