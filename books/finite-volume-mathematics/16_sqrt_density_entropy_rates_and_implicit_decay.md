# 第十六章　很多格子初始为空，熵下降还能不能给出统一的速度

平方起伏可以直接用谱隙估计，但相对熵遇到接近零的浓度时，对数导数会变得很大。上一章的路径界估到了扩散的速度；现在要把熵耗散和这条速度联系起来，同时不为每份初态额外指定一个最大浓度。关键是先比较浓度平方根，而不是将对数一律用最大的浓度做一次粗略估计。

## 16.1 平方根是边耗散能自然控制的量

沿用[上一章](15_reversible_diffusion_path_bounds_and_bottlenecks.md)的归一模型。记 $H(r)=\sum_i\pi_i r_i\log r_i$，以 $0\log0=0$ 延拓，$p_i=\pi_i r_i$。令 $M=1/\min_i\pi_i\ge1$，则任何此处的非负归一密度都满足 $r_i\le M$。再记
$$
\mathcal D(r)=\sum_{\{i,j\}}c_{ij}(r_i-r_j)(\log r_i-\log r_j)
$$
为正密度的边耗散；第十四章给出 $H'(t)=-\mathcal D(r(t))$，并保证从非负正总量初态出发，任意正时间各分量正。

**引理 16.1（两个平方根估计）。** 对正密度，
$$
\mathcal D(r)\ \ge\ 4\mathcal E(\sqrt r),\qquad
H(r)\ \le\ 2(2+\log M)\operatorname{Var}_{\pi}(\sqrt r).
\tag{16.1}
$$
后一式对非负密度仍成立。平方根逐分量计算。

**证明。** 对 $a>b>0$，Cauchy–Schwarz 给
$$
4(\sqrt a-\sqrt b)^2
=\left(\int_b^a s^{-1/2}ds\right)^2
\le (a-b)\int_b^a s^{-1}ds=(a-b)(\log a-\log b).
$$
交换两数或取等即可覆盖所有情形；逐边乘 $c_{ij}$ 后是第一式。

令 $g(z)=2z^2\log z-z^2+1$（以连续值延到零）。$g(1)=g'(1)=0$，而 $g''(z)=4+4\log z\le4+2\log M$ 对 $0<z\le\sqrt M$ 成立。用带积分余项的 Taylor 公式从一走到 $z$，不论 $z$ 在一的哪侧，二阶余项都是 $g''$ 对非负核的积分。因此 $g(z)\le(2+\log M)(z-1)^2$，在零由连续性成立。令 $z_i=\sqrt{r_i}$，由于 $\sum_i\pi_i r_i=1$，$H(r)=\sum_i\pi_i g(z_i)$。若 $b=\sum_i\pi_i z_i$，Cauchy–Schwarz 给 $0\le b\le1$，且
$$
\sum_i\pi_i(z_i-1)^2=2(1-b)\le2(1-b^2)=2\operatorname{Var}_{\pi}(z).
$$
代回即得第二式。

## 16.2 一条同时适用于连续时间和隐式步的速率

**定理 16.2（显式熵速率与全变差）。** 设 $\lambda$ 是式（15.2）的谱隙，取
$$
\alpha=\frac{2\lambda}{2+\log M}.
\tag{16.2}
$$
则连续扩散满足 $H(r(t))\le e^{-\alpha t}H(r(0))$。若用第十四章的任意正步长 $h$ 的后退 Euler 步，则 $H(r^{k+1})\le(1+\alpha h)^{-1}H(r^k)$。对任一归一密度，
$$
d_{\rm TV}(p,\pi)\le\sqrt{H(r)/2}.
\tag{16.3}
$$

**证明。** 联合谱隙与引理 16.1，得到 $\mathcal D(r)\ge4\lambda\operatorname{Var}_\pi(\sqrt r)\ge\alpha H(r)$。在正时间对微分不等式积分，再由熵连续让起点趋于零时间。隐式格式由第十四章的单步不等式 $H(r^{k+1})+h\mathcal D(r^{k+1})\le H(r^k)$，同样代入即可。新密度在非负且质量正的初态下严格正，所以这一步不必给对数在人为截断的旧状态上求值。

为证式（16.3），取 $U=\{i:p_i>\pi_i\}$，若两分布不相同，则 $a=p(U),\,b=\pi(U)$ 满足 $0<b<1$ 且 $a-b=d_{\rm TV}(p,\pi)$。对 $U,U^c$ 分别用 $x\log x$ 在归一的 $\pi$ 条件权下的 Jensen 不等式，得 $H\ge a\log(a/b)+(1-a)\log[(1-a)/(1-b)]$。右侧作为 $a$ 的函数在 $a=b$ 取零且一阶导数为零；内点的二阶导数 $1/[a(1-a)]\ge4$，故至少为 $2(a-b)^2$，端点取连续极限。若两分布相同则不等式直接成立。

**命题 16.3（近于平衡时的上限）。** 若某常数 $\alpha'$ 对所有正归一密度都满足 $\mathcal D(r)\ge\alpha'H(r)$，则 $\alpha'\le2\lambda$。

**证明。** 取实现式（15.2）的零均值单位方差向量 $f$，令 $r_i=1+\delta f_i$，$\delta$ 足够小时均为正。展开到二阶，$H(r)=\delta^2/2+O(\delta^3)$，$\log r_i-\log r_j=\delta(f_i-f_j)+O(\delta^2)$，故 $\mathcal D(r)=\delta^2\mathcal E(f)+O(\delta^3)$。两者的比趋于 $2\lambda$，所以任何全局适用的常数不能更大。式（16.2）是可计算的充分估计，不等于声称已找到最好的全局常数。

## 习题

[本章习题解答](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 在两正数的平方根差不等式中，何时可以取等号？固定 $b>0$，令 $a=b(1+\varepsilon)$，证明 $\varepsilon\to0$ 时左右两边的比趋于一。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 两格各有权 $1/2$，中间的边系数 $c>0$。求式（16.2）的熵速率，并对 $r=(1+\delta,1-\delta)$ 直接计算耗散与熵的比在 $\delta\to0$ 的极限。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 设 $p=(0.6,0.1,0.3)$、$\pi=(0.3,0.3,0.4)$。计算全变差、合并两组后得到的熵下界，并核对它不超过完整熵而不小于式（16.3）倒推的下界。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 初始全部质量在一格 $i$。算相对熵初值，并用式（16.2）和式（16.3）给出使全变差不超过 $\varepsilon>0$ 的充分等待时间。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 隐式步长可在每一步变成 $h_j>0$。写出积式熵上界；若 $h_j\le h_{\max}$，证明它还给按物理时间 $\sum_jh_j$ 的一个明确指数上界。

</div>
