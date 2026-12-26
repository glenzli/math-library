# 第二章　多组分的扩散平衡

两种气体处于相同温度时，单个粒子平均具有相同量级的热能。若粒子质量不同，升高同样距离所需增加的重力势能也不同。即使两种组分在底部数量相等，往上走时轻组分也会逐渐占据更大的比例。

要计算这种分层，需要知道每个组分的分压怎样随高度变化。把总压相加时，又会得到一个随高度变化的平均粒子质量。本章导出这些关系，并用同一个两组分气柱说明为什么只给总静力平衡还无法确定组分剖面。

## 2.1 各组分的静力条件

考虑有限种理想气体。第 $i$ 种粒子质量为 $m_i>0$，其数密度和分压记作 $n_i>0$ 与 $p_i=\vartheta n_i$。各组分共享同一个常量 $\vartheta>0$ 与外加势 $\Phi(z)$，其中 $g(z)=\Phi'(z)>0$。总压与总质量密度为
$$
p=\sum_i p_i,\qquad \rho=\sum_i m_i n_i .
$$
本章所谓扩散平衡，是该理想混合物中每个组分独立满足
$$
p_i'(z)=-m_i g(z)n_i(z).
$$
这里把每个组分的平均垂直流与组分间驱动都取零，采用局部等温气体的分压。把各式相加便得 $p'=-g\rho$。

**命题 2.1（组分尺度与丰度比）。** 给定 $z_0$ 处各组分的正数密度。记 $\Delta\Phi(z)=\Phi(z)-\Phi(z_0)$，则
$$
n_i(z)=n_i(z_0)\mathrm e^{-m_i\Delta\Phi(z)/\vartheta},\qquad
\frac{n_i(z)}{n_j(z)}
=\frac{n_i(z_0)}{n_j(z_0)}
  \mathrm e^{-(m_i-m_j)\Delta\Phi(z)/\vartheta}.
$$
若 $g(z)=g_0$ 为常量，第 $i$ 种气体的尺度高度为 $H_i=\vartheta/(m_i g_0)$。

**证明。** 将 $p_i=\vartheta n_i$ 和常温假设代入分压平衡，得 $n_i'+(m_i g/\vartheta)n_i=0$。乘以积分因子 $\exp(m_i\Phi/\vartheta)$ 并积分，便得唯一解。取两组解的比值得第二式。常重力时，指数中的 $z-z_0$ 的系数为 $-m_i g_0/\vartheta$。$\square$

只要 $\Phi$ 随高度上升，重组分对轻组分的数密度比就下降。若势差可以无界增长，所有质量严格大于最小质量的组分数密度，相对于任一个最轻组分都趋零。若势差趋于有限值，两组分可保留有限正比值，正如第一章球形外域的等温解。

## 2.2 总压的局部尺度高度

令 $N=\sum_i n_i$，定义数分数 $x_i=n_i/N$ 与平均粒子质量 $\bar m=\sum_i x_i m_i$。因为 $p=\vartheta N$、$\rho=N\bar m$，总压的局部尺度高度和平均质量的导数满足
$$
H_{\mathrm{loc}}(z)=-\frac{1}{(\log p)'(z)}
=\frac{\vartheta}{g(z)\bar m(z)},\qquad
\bar m'(z)=-\frac{g(z)}{\vartheta}\sum_i x_i(z)(m_i-\bar m(z))^2 .
$$
局部尺度 $H_{\mathrm{loc}}$ 取自对数压力曲线在该点的斜率。若多组分的比例随高度改变，一个固定尺度高度通常无法描述全柱。

**证明。** 由分压公式，
$$
\frac{N'}{N}=\sum_i x_i\frac{n_i'}{n_i}
=-\frac{g}{\vartheta}\bar m .
$$
又有 $x_i'=-(g/\vartheta)x_i(m_i-\bar m)$。两侧乘 $m_i$ 再求和，
$$
\bar m'=-\frac{g}{\vartheta}\left(\sum_i x_i m_i^2-\bar m^2\right),
$$
括号内化为所写的方差。若 $g=g_0$ 为常量，再微分 $\log p$，得
$$
(\log p)''=\frac{g_0^2}{\vartheta^2}\sum_i x_i(m_i-\bar m)^2 .
$$
因此常重力下 $\log p$ 凸，只要有两种质量不同且数密度为正的组分，凸性就是严格的。$\square$

## 2.3 两组分的手算与总平衡反例

取 $\vartheta=g_0=1$，两个质量为 $m_1=1,m_2=2$，基准数密度分别为 $1,4$。于是
$$
n_1(z)=\mathrm e^{-z},\qquad n_2(z)=4\mathrm e^{-2z},\qquad
p(z)=\mathrm e^{-z}+4\mathrm e^{-2z}.
$$
两组分在 $z=\log4$ 数密度相等，且各为 $1/4$。此时 $p=1/2$，$\bar m=3/2$，$H_{\mathrm{loc}}=2/3$，$(\log p)''=1/4$。底部的重组分占多数，平均质量为 $9/5$，局部尺度高度只有 $5/9$。当 $z\to\infty$，轻组分占比趋于一，局部尺度高度趋向 $1$。

保持相同的基准数密度，也可以写出另一组具有总静力平衡的剖面
$$
n_1^*(z)=\mathrm e^{-(9/5)z},\qquad
n_2^*(z)=4\mathrm e^{-(9/5)z}.
$$
其 $p^*=5\mathrm e^{-(9/5)z}$、$\rho^*=9\mathrm e^{-(9/5)z}$，确有 $(p^*)'=-g_0\rho^*$。然而第一组分的分压导数是 $-(9/5)n_1^*$，与其独立静力条件给出的 $-n_1^*$ 不同。总方程只约束分压导数之和，允许单组分的偏差相互抵消。

## 练习

<div data-mb-exercise="planetary-diffusive-abundance-crossing">

**练习 2.1.** 取 $\vartheta=2$、$g_0=1$、$m_1=1$、$m_2=3$，基准数密度为 $n_1(0)=1$、$n_2(0)=4$。求两组分各自的尺度高度、数密度相等的高度、该处的总压和总质量密度。

</div>

<div data-mb-exercise="planetary-diffusive-mean-mass-curvature">

**练习 2.2.** 令 $\vartheta=g_0=1$，三组分的质量依次为 $1,2,4$，并在某一高度各占总数的三分之一。求该处 $\bar m,\bar m'$、$H_{\mathrm{loc}}$ 和 $(\log p)''$。

</div>

<div data-mb-exercise="planetary-diffusive-total-pressure-inverse">

**练习 2.3.** 两个质量为 $1,2$ 的组分处于恒重力扩散平衡，且 $\vartheta=g_0=1$。给定 $p(0)=5$、$p(\log2)=3/2$，求两组分的基准数密度和 $p(2\log2)$。说明这些基准数密度是否唯一。

</div>

<div data-mb-exercise="planetary-diffusive-column-composition">

**练习 2.4.** 对常重力双组分等温柱，取 $\vartheta=g_0=1$、$m_1=1$、$m_2=2$，底部均有 $n_i(0)=1$。求整柱里两组分的单位面积粒子数，以及轻组分在整柱粒子总数中的比例。核对整柱的质量与底部气压的关系。

</div>

<div data-mb-exercise="planetary-diffusive-finite-potential-ratio">

**练习 2.5.** 在 $r\ge1$ 取 $\Phi(r)=-1/r$、$\vartheta=1$，质量 $m_1=1$、$m_2=3$ 的两组分在底部数密度相同。求 $n_2/n_1$ 随 $r$ 的表达式及其极限。求总压力极限和基准压力的比值，并与 $\Phi(z)=z$ 的无界势比较数密度比的远端行为。

</div>
