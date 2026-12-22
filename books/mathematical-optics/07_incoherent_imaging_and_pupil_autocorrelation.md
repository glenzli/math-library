# 第七章　非相干成像为什么看瞳孔的重叠

用一根足够细的亮线测出模糊宽度，和让相机拍一排明暗相间的条纹，得到的是两个不同形状的读数。前一章从瞳孔算出一个点的衍射图。本章追问怎样从这个点的图形预报条纹的反差：为什么有些条纹还能留下清楚的明暗，有些却只剩平均亮度？答案不必逐条画出模糊图，可以拿两份瞳孔相互错开，直接看它们的重叠。

## 7.1 先说明为什么能加的是强度

设波长 $\lambda>0$、焦距 $F>0$，令 $\Gamma=\lambda F$。在理想傍轴、等晕（即同一局部视场内点响应只有平移变化）模型中，把物体坐标先按放大率换算到像面尺度。瞳孔坐标记 $\boldsymbol\rho$，像面坐标记 $\boldsymbol x$。取非零的紧支撑复瞳函数 $P\in L^2(\mathbb R^2)$，允许 $P$ 含相位。固定 Fourier 约定 $\widehat P(\boldsymbol\xi)=\int P(\boldsymbol\rho)e^{-2\pi i\boldsymbol\xi\cdot\boldsymbol\rho}\,d^2\boldsymbol\rho$。由紧支撑知 $P$ 也可积。式（6.5）给点响应的振幅模形，略去不改变这个点强度的相位，写为 $h(\boldsymbol x)=\Gamma^{-1}\widehat P(\boldsymbol x/\Gamma)$。由 Plancherel 与二维变量伸缩，
$$
\int |h(\boldsymbol x)|^2\,d^2\boldsymbol x=\|P\|_2^2,\qquad
p(\boldsymbol x)=\frac{|h(\boldsymbol x)|^2}{\|P\|_2^2}\quad\Longrightarrow\quad \int p=1 .
$$
$p$ 称归一化强度点扩散函数（PSF），它不记录系统的总透光量。

若不同物点的光在所取平均下互不相干，强度中的交叉项消失。例如有限多个点的复权 $Z_j$ 满足 $\mathbb E[Z_j\overline{Z_k}]=0$（$j\ne k$），把总振幅模平方展开、再取平均只剩各个 $\mathbb E|Z_j|^2 |h(\boldsymbol x-\boldsymbol x_j)|^2$。因此取正的物体强度 $I$，在这一理想模型中的归一化像强度是 $p*I$。当 $I\in L^1$ 时，卷积仍在 $L^1$；当 $I$ 有界而不必可积时，也可用 $p\in L^1$ 定义卷积。若不同物点保持固定的相对相位，交叉项一般不为零，不能沿用这条强度卷积。该模型的相干和非相干区别可对照 [MIT Optics 第 22 讲](https://ocw.mit.edu/courses/2-71-optics-spring-2009/resources/lecture-22-coherent-and-incoherent-imaging/)。

## 7.2 非相干光学传递函数是带相位的相关

令像面空间频率为 $\boldsymbol\nu$，以每单位像面长度的周期数来记。定义光学传递函数 $H(\boldsymbol\nu)=\widehat p(\boldsymbol\nu)$，调制传递函数为 $\operatorname{MTF}=|H|$。若物强度可积，卷积定理给 $\widehat{p*I}=H\widehat I$；对无穷延伸的测试条纹，也可由卷积直接读出同一个 $H$。

**命题 7.1（瞳孔相关公式）。** 对上述复瞳函数，有
$$
H(\boldsymbol\nu)
=\frac{\int P(\boldsymbol\rho)\overline{P(\boldsymbol\rho+\Gamma\boldsymbol\nu)}\,d^2\boldsymbol\rho}
{\|P\|_2^2}. \tag{7.1}
$$
并且 $H(0)=1$、$H(-\boldsymbol\nu)=\overline{H(\boldsymbol\nu)}$、$|H|\le1$。若 $P$ 几乎处处支撑在紧集 $K$ 内，则当 $\Gamma\boldsymbol\nu\notin K-K$ 时 $H(\boldsymbol\nu)=0$。

**证明。** 先把 $p$ 的 Fourier 积分用 $\boldsymbol\xi=\boldsymbol x/\Gamma$ 换元，得到 $\|P\|_2^{-2}\int|\widehat P(\boldsymbol\xi)|^2e^{-2\pi i(\Gamma\boldsymbol\nu)\cdot\boldsymbol\xi}\,d^2\boldsymbol\xi$。若 $\boldsymbol\delta=\Gamma\boldsymbol\nu$，函数 $P(\,\cdot+\boldsymbol\delta)$ 的变换正好是 $e^{2\pi i\boldsymbol\delta\cdot\boldsymbol\xi}\widehat P(\boldsymbol\xi)$。对这两个函数取 $L^2$ 内积，再用 Plancherel，就是 (7.1)，其中第二个函数被共轭，决定相位符号。零点归一化与 Hermite 对称性可由 $p$ 是实函数且积分为一得到。Cauchy–Schwarz 与平移不改范数给 $|H|\le1$。无相交支撑时相关积分为零；若两因子同非零，则 $\boldsymbol\rho$ 与 $\boldsymbol\rho+\boldsymbol\delta$ 都在 $K$ 内，差必在 $K-K$。证毕。

允许的频率范围由瞳孔的差集决定，不是把原来瞳孔照样缩小一次。即使有重叠，瞳孔的相位差也可能使相关量抵消。所以“瞳孔重叠面积”只适用于均匀无相位的理想孔，不适用于任意像差。

## 7.3 从相关算条纹的反差和位置

对像面测试条纹 $I(\boldsymbol x)=I_0[1+C\cos(2\pi\boldsymbol\nu\cdot\boldsymbol x)]$，$I_0>0$、$0\le C\le1$，将余弦写成复指数的实部并代入卷积，可得
$$
(p*I)(\boldsymbol x)
=I_0\left[1+C\operatorname{Re}\bigl(H(\boldsymbol\nu)e^{2\pi i\boldsymbol\nu\cdot\boldsymbol x}\bigr)\right].
$$
当 $H(\boldsymbol\nu)\ne0$ 时，明暗对比度用振幅除以平均强度来计，变成 $C|H|$，而条纹的相位变为 $\arg H$。$H=0$ 时只剩平均值，相位也不再有意义。举例说，$H$ 若是负实数，明暗会颠倒，MTF 只能说明还有多少反差，却看不出这种颠倒。

**例题 7.2（矩形孔径）。** 取 $P$ 为边长 $L_1,L_2$ 的轴对齐矩形指示函数。错开 $\boldsymbol\delta$ 后，两方向的重叠长度分别为 $(L_1-|\delta_1|)_+$、$(L_2-|\delta_2|)_+$，其中 $t_+=\max(t,0)$。相关积分是二者乘积，分母为 $L_1L_2$，故
$$
H(\boldsymbol\nu)=\left(1-\frac{\Gamma|\nu_1|}{L_1}\right)_+
                  \left(1-\frac{\Gamma|\nu_2|}{L_2}\right)_+.
$$
沿某边的截止频率是这条边的孔径长度除以 $\Gamma$；并且在到达截止之前，反差已经逐步下降，而不是在截止位置才突然消失。下一章换成圆孔，并在连续像上再加一次有限像素面积的平均。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 在统一长度单位下令 $\Gamma=1$、$L_1=2$、$L_2=1$。求频率 $(1/2,1/4)$、$(1/2,1)$ 的传递函数和输出反差与输入反差之比。说明为什么只有第一坐标足够小，并不足以让一条斜条纹通过。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 分别把瞳孔改成 $P_1(\boldsymbol\rho)=P(\boldsymbol\rho-\boldsymbol\rho_0)$ 与 $P_2(\boldsymbol\rho)=e^{2\pi i\boldsymbol\ell\cdot\boldsymbol\rho}P(\boldsymbol\rho)$。计算它们的强度 PSF 和 OTF 怎样变化，核对相位符号。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 假定某个非零像面频率处 $H=e^{i\pi/4}/3$，输入条纹为 $I_0[1+(3/4)\cos(2\pi\boldsymbol\nu\cdot \boldsymbol x)]$。求输出条纹、反差与峰值沿频率方向的位移，并说明相邻峰组成的周期性歧义。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 两个同样大小的矩形小窗沿横轴间隔 $d$，每窗横向宽度为 $a<d/2$、纵向高度相同。一个窗口的 $P$ 为 $1$，另一个为 $-1$。求在 $\Gamma\boldsymbol\nu=(d,0)$ 时的 $H$ 与 MTF，并与两窗都为 $1$ 的情形比较。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 若 PSF 满足 $p(\boldsymbol x)=p(-\boldsymbol x)$，证明 $H$ 是实值，并对每个 $\boldsymbol\nu$ 证明 $H(2\boldsymbol\nu)\ge2H(\boldsymbol\nu)^2-1$。能否由这种不等式推出任意 $|H|\le1$ 的实曲线都能当作 OTF？

</div>
