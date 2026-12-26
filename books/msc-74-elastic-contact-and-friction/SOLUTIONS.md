# 习题解答

## 第一章　法向间隙与反力

<div data-mb-solution="solution-normal-contact-single-threshold" data-mb-for="normal-contact-single-threshold">

**练习 1.1 解答。** 名义闭合量 $d=h-s$ 依次为 $-2,0,2\,\mathrm{mm}$。由命题 1.1，

| $h$ | 实际间隙 $g$ | 反力 $r$ |
| --- | --- | --- |
| $1\,\mathrm{mm}$ | $2\,\mathrm{mm}$ | $0$ |
| $3\,\mathrm{mm}$ | $0$ | $0$ |
| $5\,\mathrm{mm}$ | $0$ | $8\,\mathrm N$ |

第二行同时满足 $g=0$、$r=0$，对应刚好贴住但未承载。第三行的 $r$ 为向上作用在试件上的力。

</div>

<div data-mb-solution="solution-normal-contact-inadmissible-tension" data-mb-for="normal-contact-inadmissible-tension">

**练习 1.2 解答。** 强令 $g=0$ 时，

$$
r=C^{-1}\binom{-s}{s}=\binom{-s/c}{s/c}.
$$

第一反力为负，需要止挡向下拉住试件，违反 $r_1\ge0$。取 $r_1=0$、$r_2=s/(2c)>0$，则

$$
g_1=s+cr_2=\frac32s,\qquad
g_2=-s+2cr_2=0.
$$

这个状态在第一点分离、第二点承载，逐点满足三项接触条件。定理 1.2 中的正定性比较只要求两组解有相同的 $d$，故同样保证这里的状态唯一。

</div>

<div data-mb-solution="solution-normal-contact-opposite-coupling" data-mb-for="normal-contact-opposite-coupling">

**练习 1.3 解答。** 新矩阵仍对称。对非零 $z$，有 $z^\top C z=c((z_1-z_2)^2+z_1^2+z_2^2)>0$，所以仍正定。

当 $h\le0$ 时，$r=(0,0)^\top$ 给两个非负间隙。对 $h>0$，先令第一点闭合、第二点无反力，则 $r_1=h/(2c)$，$g_2=s-h-cr_1=s-3h/2$。该状态恰在 $0<h\le2s/3$ 时可行。$h=2s/3$ 时第二点贴住。

在 $h>2s/3$ 时，取 $g_1=g_2=0$，由新矩阵的逆得

$$
r=\frac{1}{3c}\begin{pmatrix}2&1\\1&2\end{pmatrix}\binom{h}{h-s}
=\binom{(3h-s)/(3c)}{(3h-2s)/(3c)}.
$$

此范围内两反力严格为正，故两个点都承载。三个范围均提供满足条件的状态，正定性与定理 1.2 中同一个比较式排除了另一个解。

</div>

<div data-mb-solution="solution-normal-contact-independent-supports" data-mb-for="normal-contact-independent-supports">

**练习 1.4 解答。** 第 $i$ 点有 $g_i=-d_i+r_i/k_i$。因矩阵为对角形，可以对每一点单独应用命题 1.1，得到

$$
r_i=k_i(d_i)_+,\qquad g_i=(-d_i)_+.
$$

两个止挡的独立模型中 $k_1=k_2=1/(2c)$，而 $s<h<2s$ 使第二点的 $d_2=h-s>0$，故独立模型给 $r_2=(h-s)/(2c)>0$、$g_2=0$。正耦合模型在同一范围给 $r_2=0$、$g_2=s-h/2>0$。第一点反力带来的向上交叉位移解释了这一差别。

</div>

<div data-mb-solution="solution-normal-contact-load-controlled-inverse" data-mb-for="normal-contact-load-controlled-inverse">

**练习 1.5 解答。** 当 $0<h\le2s$，有 $P=h/(2c)$。在第二点恰好闭合的 $h=2s$ 处，$P=s/c$，而第二反力仍为零。当 $h>2s$，两反力相加得到 $P=(2h-s)/(3c)$，此时 $P>s/c$。于是对正载荷，

$$
h=
\begin{cases}
2cP,& 0<P\le s/c,\\
(3cP+s)/2,& P>s/c.
\end{cases}
$$

两个正载荷分支都是严格递增，且在阈值接合，所以每个 $P>0$ 有唯一解。$P=0$ 时，定理 1.2 中的无载状态对应全部 $h\le0$，任意 $h>0$ 都给出正的第一反力。

</div>

## 第二章　轴对称 Winkler 压入

<div data-mb-solution="solution-winkler-paraboloid-scaling" data-mb-for="winkler-paraboloid-scaling">

**练习 2.1 解答。** 代入 $a=\sqrt{2Rh}$ 得 $a=\sqrt{8}\,\mathrm{mm}=2\sqrt2\,\mathrm{mm}$。载荷为

$$
P=\pi\kappa R h^2=\pi\cdot\frac14\cdot8\cdot\frac14\,\mathrm N=\frac{\pi}{2}\,\mathrm N.
$$

$h$ 从 $1/2\,\mathrm{mm}$ 增大到 $2\,\mathrm{mm}$，即放大四倍。半径随 $h^{1/2}$ 变化，放大两倍至 $4\sqrt2\,\mathrm{mm}$。载荷随 $h^2$ 变化，放大十六倍至 $8\pi\,\mathrm N$。

</div>

<div data-mb-solution="solution-winkler-flat-footprint" data-mb-for="winkler-flat-footprint">

**练习 2.2 解答。** 圆盘内 $\phi=0$，逐点接触关系给出 $g=(-h)_+$、$u=(h)_+$ 和 $p_h=\kappa(h)_+$。圆盘外没有接触，压力为零。若 $h<0$，圆盘内间隙也处处为正，几何接触区为空，载荷为零。若 $h=0$，整个圆盘几何上贴合，压力和载荷都为零。若 $h>0$，整个圆盘以均匀压力 $\kappa h$ 承载，因此 $P(h)=\pi b^2\kappa h$。

在 $h=1\,\mathrm{mm}$ 时，压力为 $3\,\mathrm{N/mm^2}$，载荷为 $3\cdot4\pi\,\mathrm N=12\pi\,\mathrm N$。圆盘的投影面积就是此处的积分域。

</div>

<div data-mb-solution="solution-winkler-conical-load" data-mb-for="winkler-conical-load">

**练习 2.3 解答。** 锥形轮廓对应 $\beta=1$、$\gamma=1/2$。于 $h=1\,\mathrm{mm}$，有 $a=h/\gamma=2\,\mathrm{mm}$，由定理 2.2，

$$
P(h)=\frac{\pi\kappa h a^2}{3}=\frac{16\pi}{3}\,\mathrm N,\qquad
P'(h)=\kappa\pi a^2=16\pi\,\mathrm{N/mm}.
$$

中心压力为 $\kappa h=4\,\mathrm{N/mm^2}$，平均压力为 $P(h)/(\pi a^2)=4/3\,\mathrm{N/mm^2}$，两者之比为 $3$。

</div>

<div data-mb-solution="solution-winkler-area-tangent-stiffness" data-mb-for="winkler-area-tangent-stiffness">

**练习 2.4 解答。** 当 $h>0$，命题 2.1 给出 $a(h)>0$。由于 $\phi'(a(h))>0$，逆函数在该点可微。将环带积分写为

$$
P(h)=2\pi\kappa\left(\frac{h a(h)^2}{2}
-\int_0^{a(h)}\varrho\phi(\varrho)\,d\varrho\right).
$$

对第一项用乘积法则，对积分上限用微积分基本定理和链式法则，得到

$$
P'(h)=2\pi\kappa\left(\frac{a(h)^2}{2}
+a(h)\bigl(h-\phi(a(h))\bigr)a'(h)\right).
$$

$h-\phi(a(h))=0$，因为外缘恰闭合，外缘压力也为零。因此随边界移动的项消失，$P'(h)=\kappa\pi a(h)^2$。

</div>

<div data-mb-solution="solution-winkler-elastic-energy-load" data-mb-for="winkler-elastic-energy-load">

**练习 2.5 解答。** 对 $h>0$，挠度 $u=h-\varrho^2/(2R)$ 只在 $\varrho<a=\sqrt{2Rh}$ 时为正。对水平环带积分得

$$
U(h)=\pi\kappa\int_0^a \varrho\left(h-\frac{\varrho^2}{2R}\right)^2\,d\varrho.
$$

作变量替换 $t=\varrho^2/(2R)$，则 $\varrho\,d\varrho=R\,dt$，上下限为 $0,h$。因此

$$
U(h)=\pi\kappa R\int_0^h (h-t)^2\,dt
=\frac{\pi\kappa Rh^3}{3}.
$$

量纲 $\kappa Rh^3$ 为力乘长度。对 $h>0$ 求导得到 $\pi\kappa Rh^2=P(h)$。当 $h\le0$ 时挠度处处为零，储能亦为零。

</div>

## 第三章　干摩擦与迟滞

<div data-mb-solution="solution-friction-three-update-branches" data-mb-for="friction-three-update-branches">

**练习 3.1 解答。** 阈值伸长为 $\ell=T_c/k=2\,\mathrm{mm}$。分别从相同上一步位置试算，得到

| $y_i$ | $\widehat T_i$ | $x_i$ | $T_i$ | 状态 |
| --- | --- | --- | --- | --- |
| $3\,\mathrm{mm}$ | $6\,\mathrm N$ | $1\,\mathrm{mm}$ | $6\,\mathrm N$ | 位于正阈值，仍黏着 |
| $4\,\mathrm{mm}$ | $9\,\mathrm N$ | $2\,\mathrm{mm}$ | $6\,\mathrm N$ | 向右滑动 |
| $-2\,\mathrm{mm}$ | $-9\,\mathrm N$ | $0$ | $-6\,\mathrm N$ | 向左滑动 |

第一行试算力已经可平衡。第二行用 $x_i=y_i-\ell$，新位置超过原位置，弹簧力为正阈值。第三行用 $x_i=y_i+\ell$，新位置小于原位置，弹簧力为负阈值。

</div>

<div data-mb-solution="solution-friction-control-history" data-mb-for="friction-control-history">

**练习 3.2 解答。** $\ell=1\,\mathrm{mm}$。第一条路径先到 $y=3\,\mathrm{mm}$，试算力为 $6\,\mathrm N$，滑块到 $x=2\,\mathrm{mm}$，弹簧力为 $2\,\mathrm N$。返回 $y=0$ 后，试算力为 $-4\,\mathrm N$，滑块到 $x=1\,\mathrm{mm}$，弹簧力为 $-2\,\mathrm N$。

第二条路径先到 $y=-3\,\mathrm{mm}$，试算力为 $-6\,\mathrm N$，滑块到 $x=-2\,\mathrm{mm}$，力为 $-2\,\mathrm N$。返回 $y=0$ 后，试算力为 $4\,\mathrm N$，滑块到 $x=-1\,\mathrm{mm}$，力为 $2\,\mathrm N$。相同的最终驱动位置对应了两个不同的滑块状态。

</div>

<div data-mb-solution="solution-friction-monotone-subdivision" data-mb-for="friction-monotone-subdivision">

**练习 3.3 解答。** $\ell=2\,\mathrm{mm}$，初始伸长为 $-1\,\mathrm{mm}$，弹簧力 $-5\,\mathrm N$ 在允许区间内。驱动单调向右，所以每次只比较原位置和 $y_i-\ell$，取两者较大值。依次得到

| $y_i$（$\mathrm{mm}$） | $2$ | $3$ | $4$ | $6$ |
| --- | --- | --- | --- | --- |
| $x_i$（$\mathrm{mm}$） | $2$ | $2$ | $2$ | $4$ |
| $T_i$（$\mathrm N$） | $0$ | $5$ | $10$ | $10$ |

当 $y_i=4\,\mathrm{mm}$ 时，弹簧力恰到阈值，滑块仍在原位置。直接从初始状态更新到 $6\,\mathrm{mm}$ 时，试算力为 $5(6-2)\,\mathrm N=20\,\mathrm N$，故 $x=6-2=4\,\mathrm{mm}$、$T=10\,\mathrm N$，与分步结果一致。

</div>

<div data-mb-solution="solution-friction-wide-and-threshold-cycles" data-mb-for="friction-wide-and-threshold-cycles">

**练习 3.4 解答。** $\ell=1\,\mathrm{mm}$，初始 $x_H=2\,\mathrm{mm}$。若 $y_L=-2\,\mathrm{mm}$，下降到 $y_H-2\ell=1\,\mathrm{mm}$ 时切到左滑，最低位置为 $x_L=y_L+\ell=-1\,\mathrm{mm}$。返回到 $y_L+2\ell=0$ 时切到右滑，最终回到 $x_H$。两段滑动各走 $3\,\mathrm{mm}$，故耗散为 $2\cdot4\cdot3\,\mathrm{N\,mm}=24\,\mathrm{N\,mm}$。

若 $y_L=1\,\mathrm{mm}$，往返幅宽正好等于 $2\ell$。下降到下端时弹簧力为 $4(1-2)\,\mathrm N=-4\,\mathrm N$，恰好到负阈值，滑块仍在 $x_H$。随后驱动反向，弹簧力沿允许区间返回正阈值，全程没有滑动，耗散为零。

</div>

<div data-mb-solution="solution-friction-endpoint-work-identity" data-mb-for="friction-endpoint-work-identity">

**练习 3.5 解答。** 由 $y_i=e_i+x_i$，

$$
T_i(y_i-y_{i-1})=k e_i(e_i-e_{i-1})+T_i(x_i-x_{i-1}).
$$

平衡条件给出 $T_i\in T_c\operatorname{Sign}(x_i-x_{i-1})$，所以第二项总等于 $T_c|x_i-x_{i-1}|$，包括位移增量为零的情形。第一项可用实数恒等式

$$
e_i(e_i-e_{i-1})
=\frac12(e_i^2-e_{i-1}^2)+\frac12(e_i-e_{i-1})^2.
$$

合并即得所需公式。因为 $k>0$，最后的平方项恰在 $e_i=e_{i-1}$ 时为零，这就是步末力乘位移等于储能变化与耗散之和的充要条件。

</div>
