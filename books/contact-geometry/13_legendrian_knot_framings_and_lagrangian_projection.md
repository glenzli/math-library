# 第十三章　Legendrian 结的 Lagrange 投影与标架不变量

如果把一条接触曲线投到普通平面，得到的图像可以交叉； 提升回空间以后，交叉的两支却不一定相遇。区分这两支所需的高度差，正好由一段曲线的积分给出。这里改用与第二章不同的投影，先判断一幅闭合平面曲线能不能提升，再检查提升是否嵌入。随后计算两个整数：切向在接触平面里转过多少圈，以及沿接触平面推开一份副本时，它和原来的结链绕多少次。两项读数都能用同一幅平面图计算，但前者只看速度，后者还要看每个双点的高低次序。

## 13.1 Lagrange 投影的闭合提升与高度

沿用[第二章](02_legendrian_curves.md)的 $\alpha=dz-y\,dx$ 和 $\xi=\ker\alpha$。在 $\mathbb R^3$ 上取坐标定向 $dx\wedge dy\wedge dz$；由于 $d\alpha=dx\wedge dy$，此定向与 $\alpha\wedge d\alpha$ 相同。记
$$
X=\partial_x+y\,\partial_z,\qquad Y=\partial_y,\qquad R=\partial_z .
$$
$(X,Y)$ 是 $\xi$ 的正向标架，$d\alpha(X,Y)=1$。在此标架中取欧氏度量和正向四分之一转动 $J$，即 $JX=Y,\ JY=-X$。一条**有向 Legendrian 结**是切向处处在 $\xi$ 的定向光滑嵌入 $\gamma:S^1\to\mathbb R^3$。

本章投到 $(x,y)$ 平面，记 $\Pi(x,y,z)=(x,y)$，称为 Lagrange 投影。对 Legendrian 曲线，$\dot\gamma=x'X+y'Y$，所以 $\Pi\gamma$ 始终是浸入：如果两个平面速度同时为零，空间速度也为零。这一点与前投影 $(x,z)$ 不同，后者会在尖点丢掉全部速度。

**命题 13.1（闭合与嵌入的两个检验）。** 设 $\beta(t)=(x(t),y(t))$ 是 $2\pi$ 周期的光滑浸入，则其 Legendrian 提升存在为闭曲线，当且仅当
$$
\int_0^{2\pi}y(t)x'(t)\,dt=0 .
$$
此时提升唯一到一个常数高度；若投影只有有限个横截双点，提升为嵌入当且仅当每个双点的两个参数 $t_1,t_2$ 满足
$$
\int_{t_1}^{t_2}y(t)x'(t)\,dt\ne0,
\tag{13.1}
$$
其中积分可取沿参数正向从 $t_1$ 到 $t_2$ 的一段。

**证明。** 条件 $\alpha(\dot\gamma)=0$ 恰为 $z'=yx'$，所以对给定的初高只能有 $z(t)=z(0)+\int_0^t yx'\,dt$。端点高度相同恰是闭合条件；所有导数的周期性来自原来的 $x,y$。给定双点的两个高度之差等于式 (13.1)，总积分为零意味着换另一段只会改符号。空间曲线只有在平面双点处才可能自交，而非零高度差正好排除这种相遇。所得连续单射的源紧，且提升已是浸入，故为嵌入。

## 13.2 旋转数与接触标架的链绕数

令 $T$ 为 Legendrian 结沿所给方向的非零切场。**旋转数** $\operatorname{rot}(\gamma)$ 定义为 $T$ 的接触平面方向在标架 $(X,Y)$ 中的绕数。对参数化 $\gamma(t)$，可以取 $T=\dot\gamma$，由上一节立得
$$
\operatorname{rot}(\gamma)=\deg\left(t\longmapsto
\frac{(x'(t),y'(t))}{\sqrt{x'(t)^2+y'(t)^2}}\right).
\tag{13.2}
$$
换保向参数时速度只乘正函数，绕数不变。在 Legendrian 同位中这是一个始终非零的方向同伦，故绕数是同位不变量。

再沿 $V=JT$ 将结推开一段充分小的正距离，把副本定向为与原参数相容。定义 **Thurston–Bennequin 数**
$$
\operatorname{tb}(\gamma)=\operatorname{lk}(\gamma,\gamma_V).
$$
这里在定向 $\mathbb R^3$ 中，用以第一条结为边界的有向二维链与第二条结的有向交数定义链绕数。可以取横截的分片光滑链；另取一张链的差是二维循环，在 $\mathbb R^3$ 中为边界，与闭的一维链的总交数是零，所以定义不依赖选链。

沿结的法丛可用商 $T\mathbb R^3|_\gamma/T\gamma$ 表示。只要推开的向量场在这个商里始终非零，对充分小的距离就仍是与原结不相交的副本，且同一途径的非零同伦不改变链绕数。理由是取管状坐标；写推开因子为 $\varepsilon$ 时，横向坐标的一阶系数正是这个商类。在参数圆以及一个紧的同伦参数区间上，其模有正下界，所以统一的小 $\varepsilon$ 不会相撞；副本本身在 $C^1$ 意义下接近嵌入，仍是嵌入。对于 $\gamma$，$[V]$ 和 $[R]$ 是法商的一组基，因为 $T,V$ 张成 $\xi$，而 $R$ 不在其中。于是把 $V$ 沿这个二维框架内的一段不经过零的圆弧转到 $-R$，可用向下的竖直副本 $t\mapsto(x(t),y(t),z(t)-\varepsilon)$ 来计算同一个 $\operatorname{tb}$。同样的连续推开论证说明 Legendrian 同位中 $\operatorname{tb}$ 不变。

## 13.3 投影交叉符号与 Thurston–Bennequin 数

设 $\Pi\gamma$ 的自交全是横截双点且没有三重交。对每个双点，用 $u_{\rm high},u_{\rm low}$ 表示空间较高和较低的那两支在有向 $(x,y)$ 平面中的切向速度。给交叉记号
$$
\sigma=\operatorname{sgn}\det(u_{\rm high},u_{\rm low}) .
$$
在同一双点不能只按两个参数的先后给这个符号；换高低会改变符号。

**定理 13.2（Lagrange 投影的交叉公式）。** 在上述假设下，
$$
\operatorname{tb}(\gamma)=\sum_{\text{平面双点}}\sigma .
\tag{13.3}
$$

**证明。** 取 $H$ 高于结的所有点。以参数 $(t,s)$（$0\le s\le1$）给二维链
$$
F(t,s)=\bigl(x(t),y(t),z(t)+s(H-z(t))\bigr)
$$
定向，使其低端边界沿 $\gamma$ 的方向。高端边界是在高度 $H$ 的整条闭平面曲线，方向相反；在该平面以一份二维链补上它，从而使总边界只剩 $\gamma$。平面补片可由向一个点作锥得到，不必假定投影曲线简单。用前一节的向下副本 $\gamma_\varepsilon$ 作第二条结，并选 $\varepsilon>0$ 小于所有双点的高度差。补片的高度固定为 $H$，不与副本相交。

在同一投影参数上，副本位于其自身竖直片下方，不产生交点；在双点上，高支的向下副本仍高于低支，故只与低支上方的竖直片相交一次。低支副本不碰高支竖直片。交点处曲面和副本的有序切向可用 $(F_t,\partial_z,\dot\gamma_\varepsilon)$，乘在 $\partial_z$ 上的正尺度无影响。水平分量分别来自低支和高支，三维行列式的符号就是
$$
\operatorname{sgn}\bigl(-\det(u_{\rm low},u_{\rm high})\bigr)=\sigma .
$$
横截性使这个行列式非零。加起全部交数即得 (13.3)。该公式也可对照 [Etnyre 的 Legendrian 与横截结综述 §2.6](https://etnyre.math.gatech.edu/preprints/papers/legsur.pdf#page=13)。

**例 13.3（一个可以完整追踪的投影）。** 取
$$
x(t)=\sin t,\quad y(t)=\sin(2t),\quad
z(t)=\tfrac23(1-\cos^3 t).
$$
$z'=yx'$，图像闭合，平面速度 $(\cos t,2\cos(2t))$ 不同时为零。不同参数有相同的 $x$ 时相差 $t\leftrightarrow\pi-t$（按 $2\pi$ 取模），它们的 $y$ 相反；只有 $t=0,\pi$ 给不同参数的双点。高支为 $t=\pi$，高差 $4/3$，故提升嵌入。该处 $u_{\rm high}=(-1,2),u_{\rm low}=(1,2)$，行列式为 $-4$，所以 $\operatorname{tb}=-1$。速度方向向下对应 $t=\pi/2,3\pi/2$ 两个横截原像，在这两点速度为 $(0,-2)$，速度的导数的第一分量为 $-\sin t$，故角速度符号分别为负、正，因此两项在绕数里抵消，$\operatorname{rot}=0$。两个整数都是由同一条投影读出，但一项由同一位置的两支确定，一项来自沿整条曲线的方向变化。[下一章](14_transverse_knots_and_self_linking.md)会把它们放到一次横截推开中比较。

## 习题

<div data-mb-exercise="ch13-ex01">

**练习 13.1（圆的投影并不闭合地提升）。** 求 $\beta(t)=(\cos t,\sin t)$ 的高度总增量。说明改变起始高度或反转遍历方向，能否让提升成为闭曲线。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2（缩放投影的两条坐标）。** 令 $x(t)=a\sin t,\ y(t)=b\sin(2t)$，其中 $a,b$ 是任意非零实数。取 $z(0)=0$ 求提升；判断两者乘积的符号如何影响高低次序、$\operatorname{tb}$ 和 $\operatorname{rot}$。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3（斜切以后仍是同一个接触几何计算）。** 对任意 $c\in\mathbb R$，证明 $(x,y,z)\mapsto(x,y+cx,z+\tfrac c2x^2)$ 保持 $\alpha$。用平面投影公式说明该变换前后，泛型投影的 $\operatorname{tb}$ 和任意投影的 $\operatorname{rot}$ 各保持什么。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4（反过来走，与反过来换高度）。** 先将一条定向 Legendrian 结的参数方向反转，说明两个整数如何变化。再将它映到 $(x,-y,-z)$，方向仍由原参数给出，说明两个整数如何变化，并区分这次变换是保持 $\alpha$ 还是只保持 $\xi$。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5（加一个谐波，还能不能闭合）。** 令 $x(t)=\sin t$、$y(t)=\sin(2t)+\lambda\sin(4t)$，其中 $|\lambda|<1/2$。证明它有嵌入的 Legendrian 提升，求唯一双点的高度差和 $\operatorname{tb}$；利用这个参数族判断 $\operatorname{rot}$ 是否随 $\lambda$ 改变。

</div>

[查看本章题解](SOLUTIONS.md#第十三章)
