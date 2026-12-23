# 第十五章　沿视线的功率变强了，哪些角模态能读出增长

上一章发现，同一个波数若朝向不同，就会得到不同的密度振幅。真正拿一幅密度图量功率时，不会为每个朝向各报一个数；把角度依赖分成少数正交的成分，既能比较数据，也能看清是哪项产生了差别。本章从线性红移模型算出最低三个偶多极，说明它们可以读出怎样的增长与偏差比，却不能凭空给出绝对功率。最后把这些波数空间的结果换到两点相关函数，区分各多极所用的径向核。

## 15.1 线性模型只给零、二、四阶角分量

设实空间的线性物质场统计均匀且各向同性，在连续波数模型的功率谱为 $P_{\rm m}(k)$，$k=|\mathbf k|$。线性示踪、平行视线及线性速度假设与[第十四章](14_linear_redshift_space_and_kaiser_mapping.md)相同。定义 $\mu=\widehat{\mathbf k}\cdot\mathbf e_3$，谱的归一沿用[第九章](09_density_power_spectra_and_smoothing.md)。对无扰动量级记号的一阶场，第十四章给
$$
P_{\rm s}(k,\mu)=(b+f\mu^2)^2P_{\rm m}(k).
$$
这里取了 Fourier 振幅的模平方，而不是把原倍率原封不动抄成谱倍率。

把 Legendre 多项式记为 $L_\ell$，规范为 $L_\ell(1)=1$。谱多极的定义是
$$
P_\ell(k)=\frac{2\ell+1}{2}\int_{-1}^1 P_{\rm s}(k,\mu)L_\ell(\mu)\,d\mu .
$$
这里的测度是对 $\mu$ 均匀，不是对极角均匀；后者还需角度的 Jacobian。

**命题 15.1（线性谱多极）。** 唯一可能非零的阶是 $0,2,4$，且
$$
\begin{aligned}
P_0 &= \left(b^2+\frac23 bf+\frac15 f^2\right)P_{\rm m},\\
P_2 &= \left(\frac43 bf+\frac47 f^2\right)P_{\rm m},\\
P_4 &= \frac8{35}f^2 P_{\rm m}.
\end{aligned}
$$

**证明。** 直接由 $L_2=(3\mu^2-1)/2$ 与 $L_4=(35\mu^4-30\mu^2+3)/8$ 求得
$$
\mu^2=\frac13+\frac23 L_2,\qquad
\mu^4=\frac15+\frac47 L_2+\frac8{35}L_4 .
$$
将它们代入谱倍率的平方展开，整理每阶系数即可。按 Legendre 正交性，这些系数就是上述规范的投影；高于四阶是因为倍率只是四次多项式而被排除，所有奇阶因 $\mu\mapsto-\mu$ 对称消失。

## 15.2 从比值识别能识别的量

**定理 15.2（线性四极与单极之比）。** 假定 $b>0,\ f\ge0$ 且 $P_{\rm m}(k)>0$。记 $\beta=f/b$。则在本模型内
$$
\frac{P_2}{P_0}=
\frac{\tfrac43\beta+\tfrac47\beta^2}
     {1+\tfrac23\beta+\tfrac15\beta^2}
$$
在 $\beta\ge0$ 严格递增，值域为 $[0,20/7)$。因此精确比值确定唯一的 $\beta$，但不分别确定 $b,f,P_{\rm m}$。

**证明。** 分子除以分母后的导数，以同一分母的平方去乘，得到 $4/3+(8/7)\beta+(4/35)\beta^2>0$。在 $\beta=0$ 值为零，在 $\beta\to\infty$ 时取首项之比得到极限 $20/7$，而有限 $\beta$ 下由严格递增达不到上界。若对某个 $c>0$ 将 $(b,f,P_{\rm m})$ 改成 $(cb,cf,c^{-2}P_{\rm m})$，所有谱方向和多极都保持不变；这给出分别识别失败的明确实例。观测中若有噪声、错置的背景几何或非线性项，测得的比值可能出范围，不能据此硬套这个反演。

## 15.3 变换到实空间的相关多极

在 $P_{\rm s}$ 可积的连续谱模型中，令
$$
\xi_{\rm s}(\mathbf r)
=\int_{\mathbb R^3}\frac{d^3\mathbf k}{(2\pi)^3}\,
 e^{i\mathbf k\cdot\mathbf r}P_{\rm s}(k,\mu).
$$
记 $r=|\mathbf r|$、$\nu_r=\widehat{\mathbf r}\cdot\mathbf e_3$，以及[第十二章](12_all_sky_radial_windows_and_spherical_bessel_spectra.md)定义的球 Bessel 函数 $j_\ell$。

**命题 15.3（各相关多极的径向核）。** 假设 $\int_0^\infty k^2 P_{\rm m}(k)\,dk<\infty$。对 $r>0$，
$$
\xi_{\rm s}(\mathbf r)=\sum_{\ell=0,2,4}\xi_\ell(r)L_\ell(\nu_r),
\qquad
\xi_\ell(r)=\frac{i^\ell}{2\pi^2}\int_0^\infty k^2 P_\ell(k)j_\ell(kr)\,dk.
$$
偶阶均为实数；特别地二阶项带 $i^2=-1$，不能把各谱多极的正负直接当成相关多极的正负。

**证明。** 由第十二章的平面波球谐积分公式和球谐加法公式，
$$
\int_{S^2}e^{ikr\,\widehat{\mathbf k}\cdot\widehat{\mathbf r}}
      L_\ell(\widehat{\mathbf k}\cdot\mathbf e_3)\,d\Omega(\widehat{\mathbf k})
=4\pi i^\ell j_\ell(kr)L_\ell(\nu_r).
$$
具体来说，先将左端的 Legendre 多项式写成同阶球谐的加法求和，逐项用球谐平面波公式，再把其在 $\widehat{\mathbf r}$ 与 $\mathbf e_3$ 的组合并回 $L_\ell(\nu_r)$。在相关积分中使用这一恒等式并写 $d^3\mathbf k=k^2 dk\,d\Omega$，由绝对可积性可先作角积分，系数 $4\pi/(2\pi)^3=1/(2\pi^2)$，即得结果。注意这里固定的是共同视线；[第十二章](12_all_sky_radial_windows_and_spherical_bessel_spectra.md)则是许多发散视线积分到天球上，因此两种多极不是同一观测量。

早期用配置空间的红移多极估计线性参数，可参读 [Hamilton 的原论文](https://ntrs.nasa.gov/citations/19920038792)。本章仅证明无窗口、线性平行视线模型中的变换，不把这些读数直接当作真实巡天的无偏估计量。

## 习题

<div data-mb-exercise="ch15-ex01">

**习题 15.1。** 取 $b=2,f=1$，用 $P_{\rm m}$ 为单位算三个偶多极，并在 $\mu=1$ 将它们重新相加，检查恢复的功率。

</div>

<div data-mb-exercise="ch15-ex02">

**习题 15.2。** 在定理 15.2 的参数条件下，若只知道同一波数的轴向功率 $P_{\rm s}(k,1)$ 和横向功率 $P_{\rm s}(k,0)$，证明也能识别 $\beta$；解释为何仍不能分别识别 $b$ 与 $f$。

</div>

<div data-mb-exercise="ch15-ex03">

**习题 15.3。** 承认角谱是 $\mu^2$ 的二次多项式。用 $\mu=0,\ 1/\sqrt 2,\ 1$ 三个方向的功率反解三个单项式系数，再写成三份 Legendre 多极。为什么真实角谱有更高次项时该反解可能失效？

</div>

<div data-mb-exercise="ch15-ex04">

**习题 15.4。** 取 $f=0$，把命题 15.3 简化成实空间各向同性相关公式；再对一般 $f$ 说明当 $r\to0$ 时只有哪个多极留下。

</div>

<div data-mb-exercise="ch15-ex05">

**习题 15.5。** 假设谱中额外出现一项 $A(k)\mu^6$。求这一项在第六多极上的系数，并说明测到 $P_6\ne0$ 对本章模型意味着什么、又不意味着什么。

</div>
