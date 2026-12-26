# 用有向面积量出曲线的弧长

一条圆经面积保持的线性变换可以变成很扁的椭圆。欧氏弧长会改变，但切向量与加速度所张成的有向面积随这次变换保持。用这个面积给曲线选参数，可以让两种曲线使用同一套微分方程。具体地，把单位圆沿横轴拉长一倍、沿纵轴压缩一半。保留单位圆的逆时针角参数时，切向速度的大小随位置改变，而一阶和二阶导向量的行列式仍恒为一。这给出检验新参数的一个起点。

## 从切向量和加速度取面积

固定带标准有向面积形式的平面 $\mathbb R^2$，用 $[v,w]=\det(v,w)$ 表示两个列向量的有向行列式。给定光滑曲线 $\gamma:I\to\mathbb R^2$，其中 $I$ 是非空开区间。设

$$
 \Delta(t)=[\gamma_t(t),\gamma_{tt}(t)]>0
$$

在整个区间成立。这个条件称为正向非退化，它蕴含 $\gamma_t$ 处处非零。若行列式处处为负，可以反转参数方向再使用下面的构造。若行列式在一点为零，该点不能作本章的非退化归一化。

**定义 1.1（等仿射弧长）。** 选 $t_0\in I$，定义参数

$$
 s(t)=\int_{t_0}^t\Delta(\xi)^{1/3}\,d\xi .
$$

因为 $s'(t)>0$，它从 $I$ 到像开区间是光滑微分同胚。以下把同一曲线用 $s$ 表示，仍写作 $\gamma$。线性部分 $A$ 满足 $\det A=1$ 的仿射变换 $\gamma\mapsto A\gamma+b$ 称为等仿射变换。

**命题 1.2（参数的归一化及其不变性）。** 等仿射弧长参数满足 $[\gamma_s,\gamma_{ss}]=1$。同一有向曲线的两个递增归一化参数相差一个常数。保向重参数化及等仿射变换均保持弧长差。

**证明。** 令 $w=ds/dt=\Delta^{1/3}$。链式法则给出

$$
 \gamma_s=\frac{\gamma_t}{w},\qquad
 \gamma_{ss}=\frac{\gamma_{tt}}{w^2}-\frac{w_t}{w^3}\gamma_t .
$$

有两个 $\gamma_t$ 的行列式项为零，所以 $[\gamma_s,\gamma_{ss}]=\Delta/w^3=1$。反过来，若用严格递增的光滑参数 $u(t)$ 且 $u'(t)>0$ 得到行列式恒为一，同一计算给 $u'(t)^3=\Delta(t)$。求正立方根，得到 $u'=s'$，因此参数之差为常数。

在 $t=\phi(v)$ 下，新的切向量为 $\gamma_t\phi'$，新的加速度为 $\gamma_{tt}(\phi')^2+\gamma_t\phi''$，两者的行列式为 $(\phi')^3\Delta(\phi(v))$。若 $\phi'>0$，其立方根恰为 $s'(t)\,dt/dv$，弧长差经换元保持。仿射变换的平移不会出现在导数中，线性部分把两个向量的行列式乘以 $\det A=1$，所以也保持弧长差。$\square$

例如 $\gamma(t)=(t,t^2/2)$ 的面积行列式为一，原参数已归一化。$\gamma(t)=(t,t^3)$ 在原点的行列式为零，并在两侧变号。换成任何具有非零参数导数的光滑参数，行列式在原点仍为零，因为上面的变换公式只乘以非零因子。

## 从归一化标架定义曲率

**定义及命题 1.3（等仿射曲率）。** 对以等仿射弧长为参数的曲线，记 $T=\gamma_s$、$N=\gamma_{ss}$。它们称为切向量和等仿射法向量，并满足 $[T,N]=1$。存在唯一光滑函数 $\kappa$ 使

$$
 T_s=N,\qquad N_s=-\kappa T,\qquad \kappa=[N,N_s].
$$

**证明。** 对 $[T,N]=1$ 求导，得 $[T_s,N]+[T,N_s]=0$。第一项为 $[N,N]=0$，因而 $N_s$ 与非零的 $T$ 平行。若写作 $N_s=-\kappa T$，则 $[N,N_s]=-\kappa[N,T]=\kappa$。这个式子也给出系数的唯一性及光滑性。$\square$

等仿射变换后，$T,N$ 分别变为 $AT,AN$，参数只可能相差常数，因此同一对应点的 $\kappa$ 不变。这种法向量由面积归一化决定，与欧氏正交无关。若放宽到 $\det A=d>0$，相应弧长改为 $\widehat s=d^{1/3}s$ 加常数，从而

$$
 \widehat T=d^{-1/3}AT,\qquad
 \widehat N=d^{-2/3}AN,\qquad
 \frac{d\widehat N}{d\widehat s}=d^{-1}A N_s=-d^{-2/3}\kappa\,\widehat T .
$$

所以新曲率为 $\widehat\kappa=d^{-2/3}\kappa$。这个缩放律将面积大小和形状信息分开。

**例 1.4（圆与面积相同的椭圆）。** 对 $\gamma(t)=(R\cos t,R\sin t)$，$R>0$，直接得 $[\gamma_t,\gamma_{tt}]=R^2$ 及 $\gamma_{ttt}=-\gamma_t$。因为 $s=R^{2/3}t$ 加常数，换三次导数可得 $\gamma_{sss}=-R^{-4/3}\gamma_s$。曲率为常数 $R^{-4/3}$。若椭圆的半轴长为 $a,b$，取 $R=\sqrt{ab}$，用 $A=\operatorname{diag}(a/R,b/R)$ 把圆送到椭圆，此时 $\det A=1$。所以该椭圆的等仿射曲率恒等于 $(ab)^{-2/3}$。

## 图像上的计算公式

设曲线是 $\gamma(t)=(t,f(t))$，且 $f''>0$。记 $a=f''$ 和 $w=a^{1/3}$。此时 $\gamma_{ttt}=(a'/a)\gamma_{tt}=3(w'/w)\gamma_{tt}$，撇号此处表示对 $t$ 求导。对命题 1.2 中的 $\gamma_{ss}$ 求 $t$ 导数，得

$$
 \frac{dN}{dt}
 =\frac{\gamma_{ttt}}{w^2}
  -\frac{3w'}{w^3}\gamma_{tt}
  +\left(-\frac{w''}{w^3}+\frac{3(w')^2}{w^4}\right)\gamma_t .
$$

前两项消去。再除以 $w$ 换成 $s$ 导数，并代入 $T=\gamma_t/w$，可读出

$$
 \kappa=\frac{w''}{w^3}-\frac{3(w')^2}{w^4}
 =\frac{a''}{3a^{5/3}}-\frac{5(a')^2}{9a^{8/3}}.
$$

对二次函数 $f$，$a$ 为常数，曲率为零。对 $f(t)=t^4$ 的 $t>0$ 部分，$a=12t^2$，公式给出 $\kappa=-14\cdot 12^{-2/3}t^{-10/3}/9$。这说明同是欧氏凸的图像，等仿射曲率也可以只有负值。

**延伸阅读。** 这里使用有向平面、等仿射弧长和面积一标架。Nomizu 与 Sasaki 专著第 I 章 §1 从同样的标架方程进入高维仿射浸入几何。[Nomizu–Sasaki，第 I 章 §1](https://assets.cambridge.org/97805214/41773/excerpt/9780521441773_excerpt.pdf#page=1)

## 练习

<div data-mb-exercise="eac01-positive-parabola">

**1.1。** 给定 $a>0$，取 $\gamma(t)=(t,at^2/2)$。选 $s(0)=0$，求 $s,T,N,\kappa$，直接核对 $[T,N]=1$。

</div>

<div data-mb-exercise="eac01-ellipse-direct">

**1.2。** 用角度参数 $\gamma(t)=(a\cos t,b\sin t)$ 直接计算正半轴 $a,b$ 的椭圆的等仿射弧长和曲率。由此求绕一周的等仿射长度。

</div>

<div data-mb-exercise="eac01-reparametrized-parabola">

**1.3。** 将抛物线 $(t,t^2/2)$ 代入 $t=u^2$。在 $u>0$ 上算出行列式与弧长参数，并说明 $u<0$ 时行列式的符号。

</div>

<div data-mb-exercise="eac01-inflection">

**1.4。** 对 $\gamma(t)=(t,t^3)$ 的 $t>0$ 部分，求以原点右侧的极限为零的弧长参数。解释为什么光滑微分同胚换参数不能把原点也放进非退化归一化区间。

</div>

<div data-mb-exercise="eac01-exponential-graph">

**1.5。** 对图像 $(t,e^t)$ 求等仿射曲率，说明它为何不能被等仿射变换送到任何具有常曲率的曲线弧。

</div>
