# 第三十七章　用两种厚度包一张闭曲面，怎样从体积差读出 Euler 示性数

闭曲面可以弯得很复杂，管的体积却只看两项：一项记录面积，另一项记录 Euler 示性数。原因不是每个点的曲率都相同，而是厚度三次项汇集了 Gauss 曲率，Gauss–Bonnet 再将总曲率换成拓扑数。一个环面有正负曲率区域，它们在三次项中完全抵消；若两个曲面片靠得太近，管互相重叠，这个漂亮的读数也就不再适用。

## 37.1 面积的一次项和拓扑的三次项

设 $M\subset\mathbb R^3$ 是紧、光滑无边界、嵌入可定向曲面，可有多个分支。令 $A=\operatorname{area}(M)$，$\chi(M)$ 为其 Euler 示性数。用[上一章的法向坐标](36_smooth_normal_tubes_and_curvature_polynomial.md)，对所有充分小的 $\varepsilon>0$，取开管 $U_\varepsilon(M)=\{x:\operatorname{dist}(x,M)<\varepsilon\}$。

**定理 37.1（闭曲面的两侧管体积）。** 在短法线坐标单射的范围内，有

$$
|U_\varepsilon(M)|=2A\varepsilon+\frac{4\pi}{3}\chi(M)\varepsilon^3 .
\tag{37.1}
$$

**证明。** 曲面在距离参数 $t$ 的面积倍率是 $(1+t\kappa_1)(1+t\kappa_2)=1+t(\kappa_1+\kappa_2)+t^2K$，其中由 Gauss 方程，$K=\kappa_1\kappa_2$ 是曲面内禀 Gauss 曲率。对 $-\varepsilon<t<\varepsilon$ 积分，线性曲率项相消，得到 $2A\varepsilon+\tfrac23\varepsilon^3\int_M K\,dA$。由闭曲面的 Gauss–Bonnet，$\int_M K\,dA=2\pi\chi(M)$。对各分支应用该公式并相加即得 (37.1)，前提是使用同一短管半径。

两侧测量很重要：若只对正侧积分，还含有 $\tfrac12\varepsilon^2\int_M(\kappa_1+\kappa_2)\,dA$。这一项依赖曲面的具体弯曲及法向选择，不能用 Euler 示性数替它。连通亏格 $g$ 的可定向闭曲面满足 $\chi=2-2g$，所以三次系数在球面型为正，在环面型为零，在 $g\ge2$ 时为负。负的是这一项，不是整个管的体积。

## 37.2 环面算例：局部没有抵消，积分里才抵消

取半径为 $r$ 的圆绕距圆心 $R>r$ 的轴旋转，得到标准环面。用参数 $\theta,\phi$ 写成

$$
X(\theta,\phi)=((R+r\cos\theta)\cos\phi,\,
(R+r\cos\theta)\sin\phi,\,r\sin\theta).
$$

外向单位法向是 $(\cos\theta\cos\phi,\cos\theta\sin\phi,\sin\theta)$。分别沿 $\theta,\phi$ 求导，法向导数与对应切向平行，故两条主曲率为 $1/r$ 和 $\cos\theta/(R+r\cos\theta)$。面积元是 $r(R+r\cos\theta)\,d\theta\,d\phi$，于是

$$
K\,dA=\cos\theta\,d\theta\,d\phi,\qquad
A=4\pi^2 Rr .
$$

外侧一半为正、内侧一半为负，合起来 $\int K=0$。因此薄管体积恰是 $8\pi^2 Rr\varepsilon$。也可在横截面直接核对这个值，不过若把厚度加到环面里侧碰到旋转轴或截面的圆孔消失，几何模型便变了，不能延用小管公式。

## 37.3 两个厚度如何分离两项

若 $\varepsilon$ 与 $\lambda\varepsilon$ 都在有效短管范围内，且 $\lambda>1$，写 $V(s)=|U_s(M)|$。由 (37.1)，归一化差

$$
\frac{V(\lambda\varepsilon)}{\lambda\varepsilon}
-\frac{V(\varepsilon)}{\varepsilon}
=\frac{4\pi}{3}\chi(M)(\lambda^2-1)\varepsilon^2
$$

已将面积项完全消去，可以解出 $\chi(M)$；再代回一次就得到 $A$。这不是从某个大管体积反推拓扑的公式：若法向坐标重叠，同一片体积会被多次数入换元积分，左边就不再等于 (37.1) 的多项式。

## 习题

[查看本章题解](SOLUTIONS.md#第三十七章)

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 两个不相交的球面半径为 $R_1,R_2$。在各自短管仍不相交的范围里，求并集的薄管体积，检查三次项怎样与分支数相符。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 连通亏格二的可定向嵌入闭曲面，薄管与 $2A\varepsilon$ 的差是多少？为什么这个差为负并不与体积为正或随厚度增大冲突？

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 不用 Gauss 曲率，直接用旋转环面的截面算薄管体积。提示：对 $\varepsilon<\min(r,R-r)$，截面是以 $(R,0)$ 为中心、半径 $r\pm\varepsilon$ 的环带，旋转体体积元的权是 $2\pi\rho$。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 已知 $\varepsilon$ 与 $2\varepsilon$ 均在有效范围内。仅用测得的 $V(\varepsilon),V(2\varepsilon)$，写出 $A$ 和 $\chi(M)$ 的公式。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 两只同半径 $R$ 的球面中心相距 $3R$。找一个 $\varepsilon<R$，使单个球面的管公式仍成立，却不能把两个单球管体积直接相加作为并集体积；指出一个重叠点。

</div>
