# 第三章　夹持端的边界层和轴向刚度

一根拉长的杆可以在内部几乎保持同样的应变，同时在靠近端点的一小段内把应变降到零。内部长度越小，这段变化越集中；如果杆的长度本身与内部长度可比，端部条件就会明显改变整体刚度。下面用一个可以显式求解的夹持模型，分别计算应变剖面、端部广义力和两种长度极限。

## 3.1　把位移边界条件写成应变积分约束

设 $f=0$，取夹持条件 $u(0)=0,u(L)=D$ 与 $u'(0)=u'(L)=0$。写 $w=u'$，则应变满足 $w(0)=w(L)=0$ 和 $\int_0^L w\,dx=D$；从这样的 $w$ 可唯一恢复 $u(x)=\int_0^x w(t)dt$。因此等价的极小问题是

$$
\min_{\substack{w\in H^1_0(0,L)\\ \int_0^Lw\,dx=D}}
\frac E2\int_0^L (w^2+\ell^2(w')^2)\,dx .
$$

**定理 3.1（夹持杆的应变和刚度）。** 记

$$
P=L-2\ell\tanh\frac{L}{2\ell},\qquad c=\frac D P .
$$

则 $P>0$，并且极小应变、轴向力与最小势能分别为

$$
w(x)=c\left(1-\frac{\cosh((x-L/2)/\ell)}{\cosh(L/(2\ell))}\right),\qquad
T=Ec,\qquad \mathcal J_{\min}=\frac{ED^2}{2P}. \tag{3.1}
$$

**证明。** 由[第一章定理 1.1](01_variation_and_end_conditions.md)，极小解存在且唯一，满足无体载荷的四阶方程。由 $w=u'$，该方程使 $E(w-\ell^2 w'')=T$ 为常数。令 $c=T/E$，求解 $w-\ell^2w''=c$ 并给定零边界，就得到 (3.1) 的双曲余弦剖面。其积分为 $c(L-2\ell\tanh(L/(2\ell)))$。对 $z>0$ 有 $\tanh z<z$，所以 $P>0$，积分约束唯一确定 $c=D/P$。

把 $w-\ell^2w''=c$ 乘 $w$ 并积分，分部积分的端点项因 $w=0$ 消失。于是 $\int_0^L(w^2+\ell^2(w')^2)dx=c\int_0^L w\,dx=cD$，得到最小能量公式。$\square$

## 3.2　端部怎样进入轴向刚度

定义刚度为 $T$ 对拉开量 $D$ 的比例系数。夹持杆的刚度为 $E/P$，而第一章应变自由的杆为 $E/L$。因为 $0<P<L$，夹持杆给出更大刚度。比如当 $L=2\ell$ 时，刚度比为 $1/(1-\tanh 1)$。比较的是在相同体方程中采用不同迹条件造成的变形差异。

在 $\ell\downarrow0$ 且 $L$ 固定的极限中，$P\to L$。任取距两端至少 $d>0$ 的内区间，有

$$
\frac{\cosh((x-L/2)/\ell)}{\cosh(L/(2\ell))}
=\frac{e^{-x/\ell}+e^{-(L-x)/\ell}}{1+e^{-L/\ell}}
\le2e^{-d/\ell}.
$$

因此应变在内区间一致趋于 $D/L$。若 $D\ne0$，在包含端点的整个闭区间上不存在这种常值的一致极限，因为边界条件始终要求 $w(0)=w(L)=0$。显式剖面把端部偏离集中在内部长度量级的区域内。

## 3.3　内部长度远大于杆长时

反过来固定 $L,D$，令 $\ell/L\to\infty$，则 $z=L/(2\ell)\to0$。以 $\tanh z=z-z^3/3+O(z^5)$ 代入，

$$
P=\frac{L^3}{12\ell^2}+O\!\left(\frac{L^5}{\ell^4}\right),\qquad
\frac EP\sim\frac{12 E\ell^2}{L^3}.
$$

用同阶的双曲余弦展开可得

$$
1-\frac{\cosh((x-L/2)/\ell)}{\cosh(L/(2\ell))}
=\frac{x(L-x)}{2\ell^2}+O\!\left(\frac{L^4}{\ell^4}\right),
$$

误差在整个 $[0,L]$ 上一致。乘以 $c$ 后，应变一致趋向 $6D x(L-x)/L^3$。在这个极限中，两个端部条件共同塑造了整个剖面，不能用两块彼此隔开的局部边界层描述。

## 习题

<div data-mb-exercise="gradient-clamped-free-energy-ratio">

**3.1　同样拉开量的能量比。** 设 $D\ne0$、$L=2\ell$。求夹住两端应变与让两端应变自由时，最小能量的比值。说明哪个更大。

</div>

<div data-mb-exercise="gradient-clamped-midpoint-maximum">

**3.2　最大应变出现在哪里。** 设 $D>0$。证明夹持剖面在内部为正，且在 $x=L/2$ 达到最大值。给出该最大值。

</div>

<div data-mb-exercise="gradient-clamped-layer-bound">

**3.3　离开端部后的指数估计。** 将定理 3.1 中的双曲余弦比改写成两个指数项。证明当 $x$ 距两端至少 $d$ 时，$|w(x)-c|\le2|c|e^{-d/\ell}$。

</div>

<div data-mb-exercise="gradient-clamped-large-length-limit">

**3.4　内部长度很大的中心应变。** 在固定 $L,D$ 且 $\ell/L\to\infty$ 时，先求 $P$ 的主项，再用 (3.1) 直接计算 $w(L/2)$ 的极限。与全剖面抛物线在中点的值核对。

</div>

<div data-mb-exercise="gradient-clamped-end-reactions">

**3.5　夹持条件下的两种端部广义力。** 由 (3.1) 求 $M(0),M(L)$ 与 $T$。用第一章 (1.2) 的符号约定，写出左右两端与试验位移和试验应变配对的系数。

</div>
