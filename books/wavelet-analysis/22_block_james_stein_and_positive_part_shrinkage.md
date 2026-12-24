# 第二十二章　整组小波系数一起收缩，为什么能降低风险

坐标阈值逐个取舍：同一处边缘产生的一组系数，尺度相近时也可能有的保住、有的被截掉。另一种办法是按照预先固定的分组，观察一组的总能量，再给这一组系数乘同一个因子。高斯模型下有一条意外的结论：当组维数至少为三，适当的径向收缩在每个真实均值上都能降低总平方风险，哪怕组里并不全是小信号。

## 22.1 从一个固定倍率，到由本组长度决定的倍率

考虑一组 $d$ 个正交系数，$Y\sim N(\theta,\sigma^2 I_d)$，记 $r=\|Y\|_2$。如果知道 $\|\theta\|_2^2$，固定倍率 $cY$ 的风险就是
$$
 (1-c)^2\|\theta\|_2^2+c^2d\sigma^2.
$$
最小的倍率 $c=\|\theta\|_2^2/(\|\theta\|_2^2+d\sigma^2)$ 依赖未知参数，不能直接用于观测。令 $a>0$，试用
$$
 \delta_a(Y)=\left(1-\frac{a}{r^2}\right)Y
 \tag{22.1}
$$
（$Y=0$ 时可赋值零，事件概率为零）。不需要先从数据估计每个真实系数，而是直接让较大的组长度倾向于获得较少的收缩。下面的常数不靠把 $r^2$ 生硬地当作 $\|\theta\|^2$ 得到，而是从风险等式算出。

**定理 22.1（James–Stein 风险恒等式）。** 若 $d\ge3$，则
$$
 R(\theta,\delta_a)=d\sigma^2+
   \bigl(a^2-2a\sigma^2(d-2)\bigr)\mathbb E_\theta[r^{-2}].
 \tag{22.2}
$$
所以任意 $0<a<2(d-2)\sigma^2$ 都在每个 $\theta$ 上严格优于估计 $Y$；在 (22.1) 的常数族中，最优 $a=(d-2)\sigma^2$。

**证明。** 对 $y\ne0$，置 $g(y)=-a y/\|y\|_2^2$，则
$$
 \|g(y)\|_2^2=a^2/\|y\|_2^2,\qquad
 \operatorname{div}g(y)=-a(d-2)/\|y\|_2^2 .
$$
第二式逐坐标求导：每项为 $-a/\|y\|^2+2ay_i^2/\|y\|^4$，求和就剩 $d-2$。在原点附近 $r^{-2}$ 的积分由有界密度与 $\int_0^1 r^{d-3}\mathrm dr<\infty$ 控制。为合法使用高斯分部积分，把 $g$ 乘光滑径向截断 $\chi(r/\varepsilon)$，它在 $r\le\varepsilon$ 为零、在 $r\ge2\varepsilon$ 等于一且导数有界。截断改变的导数项在小环上大小为 $O(\varepsilon^{-2})$、概率为 $O(\varepsilon^d)$，所以期望差趋零；平方项由 $r^{-2}$ 控制也收敛。对截断规则应用[上一章](21_stein_risk_for_wavelet_thresholds.md)的风险展开，再送 $\varepsilon$ 到零，即得 (22.2)。其二次系数关于 $a$ 的最小点给出断言。$\square$

经典多维正态均值现象来自 [James 与 Stein 的二次损失论文](https://projecteuclid.org/ebooks/berkeley-symposium-on-mathematical-statistics-and-probability/Proceedings-of-the-Fourth-Berkeley-Symposium-on-Mathematical-Statistics-and/chapter/Estimation-with-Quadratic-Loss/bsmsp/1200512173)。风险改善是块平方和的结论，不逐坐标保证。收缩允许偏差变大，换来更小的合计平方损失。

## 22.2 把负倍率截成零，为什么进一步变好

**命题 22.2（取正部严格改善）。** 对 $a>0$、$d\ge3$，令 $\delta_a^+(Y)=(1-a/r^2)_+Y$。则对每个 $\theta$，$R(\theta,\delta_a^+)<R(\theta,\delta_a)$。

**证明。** 只需比较 $r^2<a$ 的部分；在外面两个规则完全相同。固定 $r>0$，令 $U=Y/r$。由高斯密度及极坐标，在半径给定后 $U$ 在单位球面上的密度正比于 $\exp(r\langle\theta,U\rangle/\sigma^2)$。令 $t=\langle\theta,U\rangle$，把 $U$ 与 $-U$ 配对，关于方向的均值分子是 $t\sinh(rt/\sigma^2)$ 的积分（乘同一个正比例因子）；被积量非负，所以 $\mathbb E_\theta[\langle\theta,Y\rangle\mid r]\ge0$。

在 $r^2<a$ 时，旧倍率 $c=1-a/r^2<0$，新规则取零。于是旧风险减去新风险的条件差是
$$
 c^2r^2-2c\,\mathbb E_\theta[\langle\theta,Y\rangle\mid r]>0.
$$
球内有正概率，且上一节已给可积性，故取期望后仍严格。$\square$

## 22.3 块风险也能估计，但块本身要先固定

正部规则在 $r^2=a$ 两边连续，在原点附近恒为零。内侧散度为零，外侧散度为 $d-a(d-2)/r^2$；顺着坐标切片它连续且分段光滑，满足 Stein 等式所需条件。因而其风险读数为
$$
 \operatorname{SURE}(\delta_a^+;Y)=
 \begin{cases}
 r^2-d\sigma^2,&r^2\le a,\\[2mm]
 d\sigma^2+\bigl(a^2-2a\sigma^2(d-2)\bigr)/r^2,&r^2>a .
 \end{cases}
 \tag{22.3}
$$
在球面上怎么给这个读数赋值不影响固定规则的期望。那里规则本身没有跳，所以不用加上上一章硬阈值的边界项。

把正交小波系数预先按尺度和位置分组后，对维数至少三的块应用这个规则，各块平方风险直接求和。一大一小两个系数放在同组时，大数可能让整组留得更多；若它们属于并不相关的结构，分组未必符合重建的目标。上面的风险比较针对同一个固定分组与不收缩的观测；它没有证明这个分组比所有其他分组好，也不认证用同一份数据不断挑选组和参数后的风险。冗余小波框架的系数通常不具有这里的独立同方差结构，不能直接复制这份校准。

## 习题

<div data-mb-exercise="ch22-ex01">

**22.1　选择多大的收缩常数。** 由 (22.2) 求使风险严格下降的全部 $a>0$，并找出这个族中关于 $a$ 的最优点和风险改进量。

</div>

<div data-mb-exercise="ch22-ex02">

**22.2　原来全是噪声时，风险还剩多少。** 对 $\theta=0$、$d\ge3$，由 $\chi_d^2$ 的密度计算 $\mathbb E[r^{-2}]$，并求未截正部的标准 James–Stein 规则的风险。

</div>

<div data-mb-exercise="ch22-ex03">

**22.3　把两组数字送进正部规则。** 取 $d=4$、$\sigma=1$，用 $a=(d-2)\sigma^2$。分别对 $Y=(3,1,0,0)$ 与 $Y=(1,0,0,0)$ 求 $\delta_a^+(Y)$ 与 (22.3) 的风险读数。

</div>

<div data-mb-exercise="ch22-ex04">

**22.4　去掉维数条件并不只是少了一个因子。** 证明在 $d=1,2$ 时，对任意 $\theta$，$\mathbb E_\theta[r^{-2}]=\infty$。进一步证明对任意 $a>0$，未截正部的 (22.1) 的平方风险无穷大。

</div>

<div data-mb-exercise="ch22-ex05">

**22.5　块之间相关还可以相加么。** 假设不同固定组间的噪声可能相关，但每个块的边际分布仍是 $N(\theta_b,\sigma^2 I_{d_b})$。对 $d_b\ge3$ 的块取正部 James–Stein，其余块不动。证明若至少有一块被收缩，总欧氏平方风险严格低于直接使用所有观测。解释为什么这个论证不能认证数据驱动分组。

</div>
