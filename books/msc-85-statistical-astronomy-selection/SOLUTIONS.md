# 习题解答

## 第一章

<div data-mb-solution="flux-depth-scaling-and-solid-angle-answer" data-mb-for="flux-depth-scaling-and-solid-angle">

**1.1　同时改变阈值和天区。** $r_{\max}\propto f_{\mathrm{lim}}^{-1/2}$，所以阈值变成 $1/4$ 时，最远距离乘 $2$。入选体积按半径立方乘 $8$，但天区立体角再乘 $1/2$，所以期望计数乘 $4$。对每个光度都是同一个倍数，故加总总体的结果也相同。

</div>

<div data-mb-solution="two-luminosity-class-selection-answer" data-mb-for="two-luminosity-class-selection">

**1.2　两个等密度群的入选比例。** 由 $V_{\max}\propto L^{3/2}$，亮群的可见体积是暗群的 $4^{3/2}=8$ 倍。两群真实数密度相同，故亮群与暗群的期望目录计数之比为 $8:1$，亮群占期望总数的 $8/9$。

</div>

<div data-mb-solution="finite-count-slope-break-answer" data-mb-for="finite-count-slope-break">

**1.3　有限标准烛光群的转折。** 在本题的单位中 $r_{\max}=\sqrt{36/f_{\mathrm{lim}}}$。令 $r_{\max}=3$，得 $f_\star=4$。阈值是 $16$ 时，半径为 $3/2$，覆盖体积的比例为 $(1/2)^3=1/8$。阈值是 $1$ 时，半径可到 $6$，已超过 $R=3$，所以比例为 $1$。在 $f_{\mathrm{lim}}>4$ 处对数斜率为 $-3/2$，在 $0<f_{\mathrm{lim}}<4$ 处为 $0$。在转折点，左右导数不同。

</div>

<div data-mb-solution="radial-window-effective-volume-answer" data-mb-for="radial-window-effective-volume">

**1.4　去掉中心的距离窗。** 记 $r_{\mathrm{up}}=\min(R,r_{\max})$。若 $r_{\mathrm{up}}>r_{\min}$，体积是 $\Delta\Omega\int_{r_{\min}}^{r_{\mathrm{up}}}r^2\,\mathrm dr$，否则为零。合写为

$$
V_{\max}=\frac{\Delta\Omega}{3}\bigl[r_{\mathrm{up}}^3-r_{\min}^3\bigr]_+,
\qquad [u]_+=\max(u,0).
$$

因为 $R>r_{\min}$，可见体积为零恰当且仅当 $r_{\max}\le r_{\min}$，即 $L\le4\pi f_{\mathrm{lim}} r_{\min}^2$。等号只允许物体在距离窗起始的球面上入选，该球面的三维体积为零。

</div>

<div data-mb-solution="magnitude-reach-and-spatial-cap-answer" data-mb-for="magnitude-reach-and-spatial-cap">

**1.5　相差五星等的两个天体。** 对 $M=-1$，最远距离为 $r_0\,10^{(9+1)/5}=100r_0$；对 $M=4$，则为 $r_0\,10^{(9-4)/5}=10r_0$。距离比为 $10$，体积比为 $10^3=1000$。若有外界 $R=30r_0$，亮天体的可见半径改为 $30r_0$，暗天体仍是 $10r_0$，故体积比为 $27$。

</div>

## 第二章

<div data-mb-solution="recover-target-normal-mean-answer" data-mb-for="recover-target-normal-mean">

**2.1　从入选均值反推总体均值。** 定理 2.1 给 $\mathbb E_{\mathrm{obs}}M=M_0-a\sigma^2$，其中 $a=\tfrac35\ln10$。所以目标均值为

$$
M_0=-18.4+\tfrac35\ln10\approx-17.0184\ \mathrm{mag}.
$$

视星等上限改变所有绝对星等共同乘上的可见体积因子，在把计数归一化为分布时该因子消去。

</div>

<div data-mb-solution="normal-mixture-volume-reweighting-answer" data-mb-for="normal-mixture-volume-reweighting">

**2.2　两个正态群的相对权重。** 对均值 $\mu$、方差 $\sigma^2$ 的一个组，其入选权重乘总体中的比例，再乘 $\mathbb E[e^{-aM}]=e^{-a\mu+a^2\sigma^2/2}$。对本题第一组，这个乘数为 $e^{0.02a^2}$；第二组为 $e^{-a+0.32a^2}$。相除得第一组和第二组的入选比例之比为 $e^{a-0.30a^2}:1$。在每个组内，各自按 (2.3) 平移，所以入选后的均值为 $-0.04a$ 和 $1-0.64a$。

</div>

<div data-mb-solution="normal-half-truncation-at-fixed-distance-answer" data-mb-for="normal-half-truncation-at-fixed-distance">

**2.3　截在总体的均值处。** 由 $\phi_{\rm N}(0)=1/\sqrt{2\pi}$、$\Phi_{\rm N}(0)=1/2$，条件均值为 $M_0-\sigma\sqrt{2/\pi}$。若 $U=(M-M_0)/\sigma$，则 $U^2$ 是偶函数，标准正态的一半二阶矩落在 $U\le0$ 上。因此 $\mathbb E[U^2\mid U\le0]=1$，而条件均值为 $-\sqrt{2/\pi}$。所得条件方差为 $\sigma^2(1-2/\pi)$。

</div>

<div data-mb-solution="finite-volume-bright-fraction-answer" data-mb-for="finite-volume-bright-fraction">

**2.4　带外边界时的亮端比例。** 亮端权重为 $1$，未归一的亮端质量为

$$
A=\Phi_{\rm N}\left(\frac{M_c-M_0}{\sigma}\right).
$$

暗端由 $\exp[-a(M-M_c)]$ 加权。利用定理 2.1 的配方，未归一质量为

$$
B=e^{a(M_c-M_0)+a^2\sigma^2/2}
\left[1-\Phi_{\rm N}\left(\frac{M_c-M_0+a\sigma^2}{\sigma}\right)\right].
$$

因权重在亮端不变，归一化后的亮端比例恰为 $A/(A+B)$。

</div>

<div data-mb-solution="volume-tilt-luminosity-mean-ratio-answer" data-mb-for="volume-tilt-luminosity-mean-ratio">

**2.5　按光度而不是星等报告均值。** 记 $b=(2/5)\ln 10$，则 $L=L_{\mathrm{ref}}e^{bM_{\mathrm{ref}}} e^{-bM}$。若 $M\sim N(\mu,\sigma^2)$，对 $e^{-bM}$ 使用正态矩母函数，得到平均光度为 $L_{\mathrm{ref}}e^{bM_{\mathrm{ref}}}e^{-b\mu+b^2\sigma^2/2}$。入选和目标的方差相同，均值相差 $-a\sigma^2$。因此平均光度之比为

$$
\frac{\mathbb E_{\mathrm{obs}}L}{\mathbb E_{\mathrm{target}}L}
=e^{a b\sigma^2}
=\exp\!\left(\frac6{25}(\ln10)^2\sigma^2\right).
$$

</div>

## 第三章

<div data-mb-solution="inverse-volume-count-and-variance-answer" data-mb-for="inverse-volume-count-and-variance">

**3.1　由一份合成目录估计总密度。** 两个群的估计分别是 $3/2$ 和 $10/5=2$，合计 $7/2$。由独立计数与每类方差的估计式，合计方差的无偏估计为

$$
\frac{3}{2^2}+\frac{10}{5^2}=\frac{23}{20}.
$$

这里估计的是两个离散类的数密度之和，无需除以星等箱宽。

</div>

<div data-mb-solution="conditional-poisson-class-fraction-answer" data-mb-for="conditional-poisson-class-fraction">

**3.2　给定总数后哪类更常见？** 两类的入选 Poisson 均值分别是 $2\cdot1=2$、$2\cdot3=6$。由命题 3.1，给定总数 $4$ 时，每个对象属于较小体积那类的概率是 $2/(2+6)=1/4$，并且各标记独立。因此恰有一个的条件概率为

$$
\binom41\frac14\left(\frac34\right)^3=\frac{27}{64}.
$$

</div>

<div data-mb-solution="known-nonuniform-density-effective-volume-answer" data-mb-for="known-nonuniform-density-effective-volume">

**3.3　用已知空间因子重新计算体积。** 几何体积正是暗类的 $1$ 与亮类的 $1+2=3$。乘位置因子后，暗类有效体积为 $1\cdot2=2$，亮类为 $1\cdot2+2\cdot\tfrac12=3$。因此用几何体积会使暗类估计期望乘 $2/1=2$，亮类估计期望乘 $3/3=1$。使用 $V_\rho$ 作为分母，两个倍率都恢复为 $1$。

</div>

<div data-mb-solution="zero-selection-from-inner-distance-cut-answer" data-mb-for="zero-selection-from-inner-distance-cut">

**3.4　内径截断造成不可识别。** 视星等限制给 $r_{\max}(M)=r_0\,10^{(m_{\mathrm{lim}}-M)/5}$。可见体积为零等价于 $r_{\max}(M)\le r_{\min}$，亦即

$$
M\ge m_{\mathrm{lim}}-5\log_{10}(r_{\min}/r_0).
$$

等号仅有一个零体积球面。把这整个星等范围的数密度加倍，对观测强度的任何部分都没有贡献。Poisson 目录的计数、位置和星等联合分布均相同。

</div>

<div data-mb-solution="inverse-volume-divergent-variance-answer" data-mb-for="inverse-volume-divergent-variance">

**3.5　处处能入选仍可能有无限方差。** 由 (3.4)，全区间的数密度估计期望为 $\int_0^1\mathrm du=1$。目录总数的均值为 $\lambda=\int_0^1u\,\mathrm du=1/2$。在具有正概率的事件 $N=1$ 上，入选标记的密度为 $2u$，于是单个权重平方的条件期望为 $\int_0^1u^{-2}2u\,\mathrm du=\infty$。所以估计的二阶矩和方差都是无穷。若限制目标至 $u\ge\varepsilon$，(3.4)–(3.5) 给出期望 $1-\varepsilon$，方差 $\int_\varepsilon^1u^{-1}\,\mathrm du=-\ln\varepsilon$。

</div>
