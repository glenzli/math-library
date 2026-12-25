# 第五十章　同一只 Funk 正向球，为什么两种体积的增长率可以完全不同

第八章由凸域的直线出口定义 Funk 和 Hilbert 距离，第七章区分了 Busemann–Hausdorff 及 Holmes–Thompson 两种体积。本章计算一般有界凸域中 Funk 正向球的确切形状，先得到 BH 球体积与域形状无关的公式，再计算 Euclidean 球（及其仿射像）上的 HT 体积增长。它说明度量球完全相同也不能保证不同密度读出的宏观体积增长一致。

## 50.1 切球恰是原凸域的平移

设 $\Omega\subset\mathbb R^d$ 为非空有界开凸域，$d\ge1$。对内部点 $x$ 定义其 Funk 规范函数为

$$
 F(x,v)=\inf\{t>0:v\in t(\Omega-x)\}.
 \tag{50.1}
$$

由于 $\Omega-x$ 含原点内部且有界，该规范函数对非零 $v$ 为正、连续、正齐次、凸。它的开单位切球正是 $\Omega-x$。若 $v\ne0$，记正向出口 $x+\tau v$（$\tau>0$），则 $F(x,v)=1/\tau$。沿从 $x$ 指向 $z$ 的直线速度，取 $v=z-x$，出口参数 $\tau>1$；在参数 $s\in[0,1]$ 处，规范为 $1/(\tau-s)$，积分得 $\log(\tau/(\tau-1))$，正是第八章 Funk 距离。一般曲线长度不小于该距离：对于任一支持间隙 $g_u(w)=s_\Omega(u)-u\cdot w$，由规范定义有 $u\cdot v/g_u(w)\le F(w,v)$，所以对曲线积分得 $\log(g_u(x)/g_u(z))\le L_F$，再取所有方向最大值即为第八章的 Funk 距离。此处规范与长度结构吻合，不需边界强凸或光滑。

记 $\kappa_d$ 为 $d$ 维 Euclidean 单位球体积。第七章的体积密度分别为

$$
 \sigma_{\rm BH}(x)=\frac{\kappa_d}{|\Omega-x|}
                  =\frac{\kappa_d}{|\Omega|},\qquad
 \sigma_{\rm HT}(x)=\frac{|(\Omega-x)^\circ|}{\kappa_d}.
 \tag{50.2}
$$

密度关于原 Euclidean 坐标。极体通过闭凸体的极性定义；切球开闭不改变体积。它们对一般凸规范仍然有意义，但非光滑凸域不自动满足经典光滑强凸 Finsler 张量的全部正则条件。这里尤其值得注意：BH 密度为常数，而 HT 密度随基点移动，因为虽然切球只是平移，取极后却不是普通的平移。

## 50.2 每一个正向球都是缩小的凸域

固定内点 $o$。沿从 $o$ 至边界点 $b$ 的射线，若 $z=(1-t)o+tb,\ 0<t<1$，则 $d_F(o,z)=-\log(1-t)$。因此任意 $R>0$ 的开正向球为

$$
 \boxed{B_F^+(o,R)=o+(1-e^{-R})(\Omega-o).}
 \tag{50.3}
$$

事实上，每条射线上的开球与右侧缩小凸域都正好包含相同的前缀区间；中心 $o$ 也包含其中。因此其 Euclidean 体积为 $(1-e^{-R})^d|\Omega|$，结合 (50.2) 得

$$
 \boxed{\operatorname{Vol}_{\rm BH}B_F^+(o,R)
                =\kappa_d(1-e^{-R})^d.}
 \tag{50.4}
$$

这个公式与基点或原域形状都无关。$R\downarrow0$ 时与 Euclidean 小球体积 $\kappa_d R^d$ 同阶，$R\to\infty$ 时趋 $\kappa_d$。事实上整个 $\Omega$ 的 BH 体积正好为 $\kappa_d$，这与沿正向射线到边界需要无穷 Funk 长度并不矛盾。

反向球却有不同性质。以 $r_o=\operatorname{dist}(o,\partial\Omega)>0$、$D=\operatorname{diam}(\Omega)$，对任意 $z$，第八章的出口公式给 $d_F(z,o)\le\log(D/r_o)$。因此当 $R$ 大于这份常数时反向球已经等于全域，不能用 (50.3) 描述。这个现象反映了长度的不对称，不是密度定义的误差。

## 50.3 Euclidean 球的余切球是偏心椭球

令 $\Omega=B^d=\{x:\|x\|<1\}$。对 $x\in B^d$，令 $r=\|x\|$，$Q=I-xx^T$，它是正定矩阵。切球为 $B^d-x$；其支撑函数为 $\|p\|-x\cdot p$，故极体即

$$
 K_x=\{p:\|p\|-x\cdot p\le1\}.
 \tag{50.5}
$$

在此区域 $\|p\|\le1+x\cdot p$，平方得 $p^TQp-2x^Tp-1\le0$，配方写成

$$
 \left(p-\frac{x}{1-r^2}\right)^T
       Q\left(p-\frac{x}{1-r^2}\right)\le\frac{1}{1-r^2}.
 \tag{50.6}
$$

注意平方可能引入假根，必须检查右侧符号。若 $r>0$，椭球中心为 $x/(1-r^2)$，沿 $x$ 的单位方向半轴为 $1/(1-r^2)$，在垂直方向半轴均为 $1/\sqrt{1-r^2}$，所以 $x\cdot p$ 的最小值为 $(r^2-r)/(1-r^2)=-r/(1+r)>-1$。因此 $1+x\cdot p>0$，可以反向平方根运算；(50.5) 与 (50.6) 确实等价。$r=0$ 时直接为单位球，同一公式也成立。

这些半轴的乘积为 $(1-r^2)^{-(d+1)/2}$，故

$$
 \boxed{\sigma_{\rm HT}(x)=(1-\|x\|^2)^{-(d+1)/2}.}
 \tag{50.7}
$$

它也恰是第九章 Klein 模型的体积密度；但 Funk 与 Klein 的距离不同，故同一密度下仍须分别计算各自的度量球。

## 50.4 中心正向球的 HT 增长

**定理 50.1（球形域的 Funk 正向 HT 体积）。** 对单位球及中心 $o=0$，若 $d\ge2$，则

$$
 \begin{aligned}
 V_{\rm HT}(R)
   &= d\kappa_d\int_0^{1-e^{-R}}
           t^{d-1}(1-t^2)^{-(d+1)/2}\,dt,\\
 V_{\rm HT}(R)
   &\sim\frac{d\kappa_d\,2^{-(d-1)/2}}{d-1}
              e^{(d-1)R/2}\qquad(R\to\infty).
 \end{aligned}
 \tag{50.8}
$$

当 $d=1$ 时，

$$
 V_{\rm HT}(R)=R+\log(2-e^{-R}).
 \tag{50.9}
$$

**证明。** 由 (50.3)，Euclidean 半径恰为 $1-e^{-R}$，对密度 (50.7) 使用球坐标即得积分。令 $\varepsilon=e^{-R}$；当 $t\uparrow1$，被积函数满足
$t^{d-1}(1-t^2)^{-(d+1)/2}\sim 2^{-(d+1)/2}(1-t)^{-(d+1)/2}$。
若 $d\ge2$，后一函数截至 $1-\varepsilon$ 的积分发散，且由幂积分得到首项
$2^{-(d-1)/2}\varepsilon^{-(d-1)/2}/(d-1)$。更严格地，对任意正误差先固定一个足够靠近一的下端点，使两个函数的比值夹于一附近；其余固定区间的积分有界，除以发散尺度后消失。乘球面积因子便得 (50.8)。当 $d=1$，$\kappa_1=2$，原积分等于 $\log((1+t)/(1-t))$ 在 $t=1-e^{-R}$ 的值，得 (50.9)。证毕。

由三角不等式，若换中心为任意内点 $o$，则 $R>d_F(o,0)$ 时有球包含

$$
 B_F^+(0,R-d_F(o,0))\subseteq B_F^+(o,R)
       \subseteq B_F^+(0,R+d_F(0,o))
 \tag{50.10}
$$

故对任何固定内点，当 $d\ge2$，

$$
 \lim_{R\to\infty}\frac{\log\operatorname{Vol}_{\rm HT}B_F^+(o,R)}{R}
                   =\frac{d-1}{2}.
 \tag{50.11}
$$

平移和一般可逆仿射变换都保持 Funk 距离；体积密度由切球或极体换元定义也保持，所以任何有界椭球形凸域的 Funk 正向 HT 体积指数相同。这里没有断言任意有界凸域都具有这个指数：下一章将算出单纯形的多项式增长，与球形域不同。

## 习题

<div data-mb-exercise="ch50-ex01">

**练习 50.1。** 设二维凸域面积为十，任取内部中心。求 $R=\log2$ 时正向球的 Euclidean 面积和 BH 面积。

</div>

<div data-mb-exercise="ch50-ex02">

**练习 50.2。** 对二维单位球中 $x=(1/2,0)$，求极体椭圆的中心、两半轴和 HT 密度。

</div>

<div data-mb-exercise="ch50-ex03">

**练习 50.3。** 对二维单位球中心，直接计算 (50.8) 的积分，求 HT 球体积的渐近系数及指数。

</div>

<div data-mb-exercise="ch50-ex04">

**练习 50.4。** 对开区间 $(0,1)$ 的中心 $1/2$，由极区间长度直接求 HT 密度，再积分求半径 $R$ 的正向 HT 球长度。

</div>

<div data-mb-exercise="ch50-ex05">

**练习 50.5。** 由一般有向三角不等式证明 (50.10) 的两个包含，并说明当中心固定时为何它们足以保留指数增长率，却不一定保留渐近系数。

</div>

[查看本章题解](SOLUTIONS.md#第五十章)
