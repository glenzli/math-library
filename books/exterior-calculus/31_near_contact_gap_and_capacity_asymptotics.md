# 第三十一章　两条边界快碰到时，漏过窄缝的能量有多少

偏心圆环能靠一份漂亮的变换得出精确容量，但任意弧线不能都这样搬成同心圆。好在，两条边界快碰到时，电位必须在最短距离上完成整整一次跳变，这已经迫使能量很大。本章沿窄缝的短截线给下界，用一份竖直线性电位给几乎相同的上界。两边合起来说明，真正决定发散的不是整个图形尺寸，而是两弧怎样离开最近点；普通的二次间隙给平方根，扁平到四次间隙则会给另一种幂律。

## 31.1　把靠得很近的一对边界单独圈出来

为免混入其他接近点，取一族有两条分离光滑边界的有界平面域 $\Omega_\varepsilon$，全部包含在一个固定有界区域内。一条边给电位零，另一条给一。假定在固定坐标盒 $|x|<2l,\ |y|<h$ 中，域正好是两条图之间的区域
$$
f_\varepsilon(x)<y<g_\varepsilon(x),\qquad
\delta_\varepsilon(x)=g_\varepsilon(x)-f_\varepsilon(x)>0 .
$$
两张图都在 $|y|<h/2$，下图取零、上图取一。还假定除了内盒 $|x|<l,\ |y|<h/2$，在域内到两条边界的距离之和有与 $\varepsilon$ 无关的正下界；也就是说本章只放大这一处窄缝。取 $0<\varepsilon<1$，假设对 $|x|<2l$ 有统一估计
$$
\begin{aligned}
\delta_\varepsilon(x)&=\varepsilon+\alpha x^2+O(|x|^3+\varepsilon|x|),
\qquad \alpha>0,\\
\delta_\varepsilon(x)&\ge c(\varepsilon+x^2),\qquad
|f_\varepsilon'(x)|+|g_\varepsilon'(x)|\le C(|x|+\varepsilon)
\end{aligned}
\tag{31.1}
$$
其中 $c,C$ 不随 $\varepsilon$ 改变。第一式说明缝隙在接触点附近呈二次打开，后两界保证对小参数进行积分与拼接时有统一控制。它是几何的明确条件，而不是仅从“最短距离为 $\varepsilon$”就能推断的结论。

## 31.2　竖切片给下界，竖直线性候选给上界

对所有具有正确 Dirichlet 迹的电位 $u$，固定 $x$ 后跨过窄缝有 $\int_{f_\varepsilon}^{g_\varepsilon}u_y\,dy=1$。由 Cauchy–Schwarz，
$$
\int_{f_\varepsilon}^{g_\varepsilon}|u_y|^2\,dy
\ge\frac1{\delta_\varepsilon(x)}.
$$
故 $\mathcal C(\Omega_\varepsilon)\ge I_\varepsilon=\int_{-l}^{l}\delta_\varepsilon(x)^{-1}\,dx$。对光滑调和解可逐点这么算，对 $H^1$ 竞争者用几乎处处的一维截线和边界迹即可。

作为上界候选，在窄缝内设 $v(x,y)=(y-f_\varepsilon(x))/\delta_\varepsilon(x)$。写 $\tau=v(x,y)$，则 $v_y=1/\delta_\varepsilon$，而
$$
v_x=-\frac{(1-\tau)f_\varepsilon'(x)+\tau g_\varepsilon'(x)}{\delta_\varepsilon(x)} .
$$
因此在每条竖线上，$v_y$ 的平方积分恰是 $1/\delta_\varepsilon$，横向导数的平方积分恰是
$$
\frac{f_\varepsilon'(x)^2+f_\varepsilon'(x)g_\varepsilon'(x)+g_\varepsilon'(x)^2}
{3\delta_\varepsilon(x)} .
\tag{31.2}
$$
由 (31.1)，这个横向项在内盒积分为 $O(1)$。在窄缝外附近，可用一份与边界值相容的全局候选拼接：设 $d_j$ 是到第 $j$ 条边界的距离，取 $w=d_0/(d_0+d_1)$。在离开内盒的区域，分母有正下界，各距离函数一阶弱导数有界，所以 $w$ 的能量一致有界。取支撑在大盒、等于一在内盒的固定光滑截断，在两区域搭接处用它在 $v$ 与 $w$ 间插值。搭接区落在 $|x|\ge l$ 的窄缝部分或域外，窄缝真有材料处的 $\delta_\varepsilon$ 也有固定正下界，所以新增能量有界。这个拼接保留两边的 Dirichlet 迹。取最小能量，得到
$$
I_\varepsilon\le \mathcal C(\Omega_\varepsilon)\le I_\varepsilon+O(1).
\tag{31.3}
$$
这是一对能量界，而不是声称线性候选本身就是调和解。

## 31.3　发散系数取决于二次开口

**定理 31.1（二次窄缝的容量）。** 在上述假设下，
$$
\mathcal C(\Omega_\varepsilon)=
\frac{\pi}{\sqrt{\alpha\varepsilon}}
+O\bigl(1+|\log\varepsilon|\bigr),
\qquad
\sqrt\varepsilon\,\mathcal C(\Omega_\varepsilon)\longrightarrow
\frac{\pi}{\sqrt\alpha}.
\tag{31.4}
$$

**证明。** 将 $I_\varepsilon$ 与二次模型积分比较；由 (31.1)，逐点差的绝对值至多
$$
C'\frac{|x|^3+\varepsilon |x|}{(\varepsilon+x^2)^2}.
$$
在 $|x|\le\sqrt\varepsilon$ 与外段分别积，三次项总共至多 $O(1+|\log\varepsilon|)$；含 $\varepsilon|x|$ 的部分积分有统一上界。另一方面，
$$
\int_{-l}^{l}\frac{dx}{\varepsilon+\alpha x^2}
=\frac{2}{\sqrt{\alpha\varepsilon}}\arctan\!\left(l\sqrt{\frac\alpha\varepsilon}\right)
=\frac{\pi}{\sqrt{\alpha\varepsilon}}+O(1).
$$
用 (31.3) 得 (31.4)。也可将 $x=\sqrt\varepsilon\,s$ 代入 $I_\varepsilon$，用 $1/(1+s^2)$ 的倍数支配，直接得到领先极限；这种写法显示产生大部分发散的横向窗口宽约 $\sqrt\varepsilon$。证毕。

在上章的内外圆接近内切时，局部切向坐标给两条边的二次开口系数 $\alpha=(1/a-1/R)/2$，代入正好与 (30.3) 一致。虽然分别用了全局共形变换与局部切片，两者预测的是同一份 Dirichlet 能量。窄间隙的相关导电应用可参照 [Keller 的原文](https://doi.org/10.1063/1.1729580)；该文研究密集材料阵列，此处证明的是单个二维边界对的容量估计。

## 习题

<div data-mb-exercise="ch31-ex01" data-mb-answer="ch31-ex01-answer">

**练习 31.1。** 取宽 $2l$、高 $\varepsilon$ 的矩形，给上下边值零、一，左右边取绝热。证明线性候选正好调和且实现竖向切片下界，计算能量并与二次窄缝比较。

</div>

<div data-mb-exercise="ch31-ex02" data-mb-answer="ch31-ex02-answer">

**练习 31.2。** 在内圆半径 $a$、外圆半径 $R>a$ 的偏心环域，将最窄间距设为 $\varepsilon$。用局部圆方程写缝隙的二次系数，再由 (31.4) 求容量的首项，与上章公式相核。

</div>

<div data-mb-exercise="ch31-ex03" data-mb-answer="ch31-ex03-answer">

**练习 31.3。** 若一族窄缝在内盒内精确为 $f(x)=0,g(x)=\varepsilon+\alpha x^4$，其余区域仍可用同样的有界能量拼接，求容量的主项和系数。

</div>

<div data-mb-exercise="ch31-ex04" data-mb-answer="ch31-ex04-answer">

**练习 31.4。** 在 (31.1) 的第一条，把误差加强为 $O(x^4+\varepsilon x^2)$，其余假设保持。证明 (31.4) 的加性误差可以改成 $O(1)$。

</div>

<div data-mb-exercise="ch31-ex05" data-mb-answer="ch31-ex05-answer">

**练习 31.5。** 假定有两个彼此分离的窄缝，都连接同一对赋零和一的边界，局部宽度分别是 $c_i\varepsilon+\alpha_i x_i^2+O(|x_i|^3+\varepsilon|x_i|)$，$c_i,\alpha_i>0$，每处的其它局部假设仍同 (31.1)，其余地方到两边距离之和仍有统一正下界。求总容量主项，并说明为何是相加而非倒数相加。

</div>
