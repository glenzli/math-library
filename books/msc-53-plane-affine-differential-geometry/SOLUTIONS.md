# 习题解答

## 第一章

<div data-mb-solution="eac01-positive-parabola-answer" data-mb-for="eac01-positive-parabola">

**解答 1.1。** 原坐标导数为 $\gamma_t=(1,at)$、$\gamma_{tt}=(0,a)$，故 $\Delta=a$，$s=a^{1/3}t$。每对 $s$ 求导一次相当于 $a^{-1/3}$ 倍的 $t$ 导数，因此
$T=(a^{-1/3},a^{2/3}t)$、$N=(0,a^{1/3})$。行列式为 $a^{-1/3}a^{1/3}=1$。法向量恒定，所以 $\kappa=0$。

</div>

<div data-mb-solution="eac01-ellipse-direct-answer" data-mb-for="eac01-ellipse-direct">

**解答 1.2。** 速度为 $(-a\sin t,b\cos t)$，加速度为 $(-a\cos t,-b\sin t)$。行列式为 $ab(\sin^2t+\cos^2t)=ab$，故可取 $s=(ab)^{1/3}t$。又 $\gamma_{ttt}=-\gamma_t$，从而

$$
 \gamma_{sss}=(ab)^{-1}\gamma_{ttt}
 =-(ab)^{-2/3}\gamma_s .
$$

所以 $\kappa=(ab)^{-2/3}$。角度增加 $2\pi$ 恰绕一周，等仿射长度为 $2\pi(ab)^{1/3}$。

</div>

<div data-mb-solution="eac01-reparametrized-parabola-answer" data-mb-for="eac01-reparametrized-parabola">

**解答 1.3。** 改写后是 $\gamma(u)=(u^2,u^4/2)$，其一、二阶导数为 $(2u,2u^3)$、$(2,6u^2)$，故行列式为 $12u^3-4u^3=8u^3$。在 $u>0$ 上，$ds/du=(8u^3)^{1/3}=2u$，于是 $s=u^2$ 加常数，与原参数 $t$ 一致。若 $u<0$，行列式为负，对应 $dt/du=2u<0$，因此这个限制上的参数方向相反。

</div>

<div data-mb-solution="eac01-inflection-answer" data-mb-for="eac01-inflection">

**解答 1.4。** 行列式为 $6t$。对 $t>0$，从零取积分极限得

$$
 s(t)=\int_0^t(6r)^{1/3}\,dr=\tfrac34\,6^{1/3}t^{4/3}.
$$

这在右半区间为光滑递增参数。若 $t=\phi(u)$ 是跨过原点的光滑微分同胚，且 $\phi(u_0)=0$，重新计算的行列式在 $u_0$ 等于 $(\phi'(u_0))^3\Delta(0)=0$。因此不可能在包含原点的区间上将它归一化为一。

</div>

<div data-mb-solution="eac01-exponential-graph-answer" data-mb-for="eac01-exponential-graph">

**解答 1.5。** 图像公式中的 $a=f''=e^t$，故 $a'=a''=e^t$。代入公式得

$$
 \kappa(t)=\left(\tfrac13-\tfrac59\right)e^{-2t/3}
          =-\tfrac29e^{-2t/3}.
$$

这个函数在任一非空开区间严格递增。由于弧长参数也严格递增，它作为 $s$ 的函数仍不恒定。等仿射变换逐点保持曲率，弧长原点的选择只产生平移，因此像也不能具有常曲率。

</div>

## 第二章

<div data-mb-solution="eac02-zero-initial-frame-answer" data-mb-for="eac02-zero-initial-frame">

**解答 2.1。** $k=0$ 给 $N'=0$，所以 $N=(0,1)$、$T=(1,1+s)$。积分并代入初始位置，得到 $\gamma(s)=(2+s,1+s+s^2/2)$，图像方程是 $y=1+(x-2)+(x-2)^2/2$。行列式 $[(1,1+s),(0,1)]=1$，故参数已经归一化。

</div>

<div data-mb-solution="eac02-curvature-area-period-answer" data-mb-for="eac02-curvature-area-period">

**解答 2.2。** 正曲率模型取 $a=2$，圆半径为 $2^{-3/2}$。绕一周的角度变化为 $2\pi$，即 $2s$ 增加 $2\pi$，所以归一化参数增加 $\pi$。圆的面积为 $\pi(2^{-3/2})^2=\pi/8$。任意这个曲率值的椭圆都由一个等仿射变换从模型得到。变换保持面积和归一化弧长差，所以椭圆也有相同的面积与一周弧长。

</div>

<div data-mb-solution="eac02-positive-hyperbolic-parameter-answer" data-mb-for="eac02-positive-hyperbolic-parameter">

**解答 2.3。** 切向量和加速度分别为 $(3\cosh t,2\sinh t)$ 与 $(3\sinh t,2\cosh t)$。两者行列式是 $6(\cosh^2t-\sinh^2t)=6$，故可取 $s=6^{1/3}t$。又 $\gamma_{ttt}=\gamma_t$，换算给 $\gamma_{sss}=6^{-2/3}\gamma_s$，所以 $\kappa=-6^{-2/3}$。最后，由 $x/3=\sinh t$ 与 $y/2=\cosh t$ 得 $y^2/4-x^2/9=1$，并且 $y>0$。

</div>

<div data-mb-solution="eac02-align-two-frames-answer" data-mb-for="eac02-align-two-frames">

**解答 2.4。** 第一条的初始标架为单位矩阵。把它的两列变成第二条的初始标架，需要

$$
 A=\begin{pmatrix}2&3\\1&2\end{pmatrix},\qquad
 b=\begin{pmatrix}3\\-1\end{pmatrix}.
$$

由 $\det A=4-3=1$，该变换等仿射。它把初始点送到 $b$，两列初始标架也逐一吻合。变换前后曲率函数相同，应用定理 2.1 的唯一性，得到对应关系在整个共同参数区间成立。

</div>

<div data-mb-solution="eac02-conic-center-answer" data-mb-for="eac02-conic-center">

**解答 2.5。** 在 $k$ 为非零常数时，

$$
 \left(\gamma+\frac{N}{k}\right)'=T+\frac{-kT}{k}=0 .
$$

因此这个表达式在连通区间上等于一个固定向量 $c$。每个点的等仿射法线是方向为 $N(s)$、过 $\gamma(s)$ 的直线，而 $c-\gamma(s)=N(s)/k$，所以法线都过 $c$。若 $k=0$，则 $N'=0$，且 $[T,N]=1$ 保证 $N$ 非零，故各点的法线都有同一个方向。

</div>
