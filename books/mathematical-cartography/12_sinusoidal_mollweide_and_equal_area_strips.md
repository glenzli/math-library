# 第十二章　整张世界地图做成等积时，纬线该放在哪儿

一张地图可以让每条纬线按真实长度画出，却未必让外框好看；也可以先规定一个椭圆外框，再让不同纬度占到正好对应的面积。本章把这两种做法都从同一个球面面积元推出来。它们都保面积，靠近极点的经纬网却差得很远，原因在于「一条纬线画多宽」和「相邻纬线隔多远」可以相互补偿。

## 12.1 规定纬线按真实比例画长

取半径 $R$ 的球面、以中央经线为零的经度 $\lambda\in(-\pi,\pi)$，纬度 $\phi\in(-\pi/2,\pi/2)$。去掉的是另一侧的拼接经线和两个极点；第一步只作开区域的坐标。球面长度元及面积元分别为
$$
ds^2=R^2(\cos^2\phi\,d\lambda^2+d\phi^2),\qquad
dS=R^2\cos\phi\,d\lambda\,d\phi .
$$

**命题 12.1（正弦等积图与局部剪切）。** 令
$$
x=R\lambda\cos\phi,\qquad y=R\phi .
\tag{12.1}
$$
此图是到 $|y|<\pi R/2,\ |x|<\pi R\cos(y/R)$ 的一一等积图。在球面向东、向北的单位正交标架中，微分为
$$
\begin{pmatrix}1&-\lambda\sin\phi\\0&1\end{pmatrix}.
$$
若记 $a=|\lambda\sin\phi|$，两个局部主尺度为 $\sqrt{1+a^2/4}+a/2$ 和 $\sqrt{1+a^2/4}-a/2$。

**证明。** 从 $y$ 先解 $\phi=y/R$，再从 $x$ 解 $\lambda=x/(R\cos\phi)$，范围正如所述。在源坐标中行列式是 $R^2\cos\phi$，故与球面面积元相同。要比较长度，用 $R\cos\phi\,d\lambda$ 和 $R\,d\phi$ 代替原坐标微分，得到所列微分矩阵。它的转置乘自身是实对称正定矩阵，迹 $2+a^2$、行列式一；求两个特征值的正平方根得到主尺度。除赤道和中央经线外，两个数不相等，故纬线方向尺度一并不表示小圆不变形。

整个纬圈在图上被拼接线切成水平线段，宽度是 $2\pi R\cos\phi$；相邻纬线的距离按 $R\,d\phi$ 保持。两极从各经度靠近都会走到同一个图端点，而每条非极点的拼接经线在左右边各有一个副本。

## 12.2 若希望轮廓是固定比例的椭圆

让椭圆半长轴 $A$、半短轴 $B$ 满足 $A=2B$，并要求全图面积等于球面面积 $4\pi R^2$。$\pi AB=4\pi R^2$ 立即给 $A=2\sqrt2R,\ B=\sqrt2R$。取参数 $\theta$，让纬圈在高度 $y=B\sin\theta$，半宽 $A\cos\theta$；同一纬圈内仍令 $x$ 按经度线性变化。中间纬线即赤道，规定 $\theta(0)=0$。

**定理 12.2（Mollweide 图的等积换纬）。** 上面的椭圆设计等积当且仅当在开纬度区间取
$$
2\theta+\sin(2\theta)=\pi\sin\phi,\qquad
x=\frac{2\sqrt2R}{\pi}\lambda\cos\theta,\quad y=\sqrt2R\sin\theta .
\tag{12.2}
$$
每个 $-\pi/2<\phi<\pi/2$ 有唯一的 $-\pi/2<\theta<\pi/2$；开图像恰为整只椭圆内部。

**证明。** 按构造 $x=(A/\pi)\lambda\cos\theta$，$y=B\sin\theta$。令 $\theta=\theta(\phi)$，面积行列式为 $(AB/\pi)\cos^2\theta\,\theta'=(4R^2/\pi)\cos^2\theta\,\theta'$。要与 $R^2\cos\phi$ 相同，便须 $4\cos^2\theta\,\theta'=\pi\cos\phi$。由 $\theta(0)=0$ 积分即得 (12.2)，反向求导也给等积。函数 $2\theta+\sin(2\theta)$ 在开区间导数 $4\cos^2\theta>0$、两端极限是 $-\pi,\pi$，故目标角存在唯一且光滑。给任一椭圆内部点，先从 $y/B$ 反解 $\theta$，再由 $\sin\phi=(2\theta+\sin2\theta)/\pi$ 解纬度，然后从 $x$ 解经度。半宽条件正好保证 $|\lambda|<\pi$。

## 12.3 等积图的极区为什么仍拉得开

Mollweide 图的纬线方向尺度是
$$
k_\parallel=\frac{2\sqrt2}{\pi}\frac{\cos\theta}{\cos\phi}.
$$
在中央经线上，两条坐标切向仍正交，纬向尺度和经向尺度乘积为一。令 $\varepsilon=\pi/2-|\phi|$、$\delta=\pi/2-|\theta|$。靠近极点时由 (12.2) 得
$$
2\delta-\sin(2\delta)=\pi(1-\cos\varepsilon),\qquad
\delta\sim(3\pi/8)^{1/3}\varepsilon^{2/3}.
$$
第二式来自两个最低非零 Taylor 项 $(4/3)\delta^3$ 与 $(\pi/2)\varepsilon^2$。所以 $\cos\theta/\cos\phi\sim(3\pi/8)^{1/3}\varepsilon^{-1/3}$，纬线相对球上原长度越近极点放得越大。这并不与纬圈在椭圆的两极收为端点矛盾：图上纬圈宽度仍趋于零，只是球上真实纬圈长趋零得更快；中央经线上另一主尺度则趋于零，面积仍保持。

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 在 $\lambda=\pi/2,\phi=\pi/6$ 的正弦图上，写出单位标架微分和两个主尺度，验证面积倍数为一。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 不用行列式，直接按正弦图的水平宽度积分，算出 $\phi_1\le\phi\le\phi_2$ 的整纬带面积，核对球面结果。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 在 Mollweide 图中心，计算纬线向与经线向的尺度，并说明等积为什么不代表中心保角。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 在 Mollweide 图上，若把一个近极纬圈的极距 $\varepsilon$ 再减半，图上该纬圈宽度近似变为原来的多少？相对球面真实纬圈的尺度又变为多少？

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 在 Mollweide 图上，从赤道到纬度 $\phi>0$ 的整纬带面积可以直接用椭圆水平截面积出。求此积分并核对面积，不使用逐点 Jacobi 行列式。

</div>

[习题解答](SOLUTIONS.md#第十二章)
