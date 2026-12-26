# 第三章　沿圆环走完一圈，为什么留下一个整数

沿着圆环移动，连续记录复序参量指向的角度。如果一路都没有经过振幅为零的点，就能从起点开始累计相位的变化。回到同一点时，序参量的取值已经回到原值，累计角却可能多出几整圈。这些整数会影响电流的环量，也会决定固定磁势下各类相位所需的能量。选两条不同半径的同心圆，就可以检验这个整数是否随着测量路线移动。

## 3.1 从相位绕行到磁通与电流的关系

设 $\gamma:[0,1]\to\Omega$ 是闭合的分片 $C^1$ 曲线，且 $\psi(\gamma(t))\ne0$。令 $v(t)=\psi(\gamma(t))/|\psi(\gamma(t))|$。因 $|v|=1$，$\overline v v'$ 为纯虚数。取 $e^{i\theta_0}=v(0)$，定义
$$
\theta(t)=\theta_0+\int_0^t\operatorname{Im}(\overline v(s)v'(s))\,\mathrm ds .
$$
在每个光滑子区间求导得到 $(v e^{-i\theta})'=0$，由连续性知 $v=e^{i\theta}$。因 $v(1)=v(0)$，总变化 $\theta(1)-\theta(0)=2\pi m$，整数 $m$ 称为此曲线的绕行数。

**命题 3.1（磁通与电流的环量）。** 沿上述定向曲线有
$$
\oint_\gamma A\cdot\mathrm dx+\oint_\gamma\frac{J}{|\psi|^2}\cdot\mathrm dx
=2\pi m.
$$
若 $\gamma$ 是正向的简单闭曲线且 $A$ 在它围住的区域及边界上光滑，则第一项是内域的磁通 $\int B\,\mathrm dx\,\mathrm dy$。此时若 $J$ 在曲线上为零，该磁通是 $2\pi m$。

**证明。** 由第一章，曲线局部有 $A+J/|\psi|^2=\nabla\theta$。与曲线切向量作内积并积分，就是连续角的总变化。若内域的磁势满足上述条件，Green 公式把 $\oint A$ 化成旋度的面积积分。曲线上 $J=0$ 时，修正项为零。$\square$

包含电流修正的环量之和通常称为 *fluxoid*。若圆环有孔，$B$ 在环体上可以处处为零，同时 $\oint_\gamma A$ 非零。此时这一项仍由给定磁势在闭曲线上的环量定义，使用面积积分表达需要补充内域磁势。

## 3.2 固定磁势的圆环与能量下界

取圆环 $r_0<r<R$，其中 $0<r_0<R$，设 $A=\frac{\alpha}{r}e_\vartheta$，$\alpha\in\mathbb R$。它在环体的旋度为 $\tfrac1r\partial_r(rA_\vartheta)=0$，但逆时针绕任意同心圆有 $\oint A\cdot\mathrm dx=2\pi\alpha$。固定 $A$ 并取 $h=0,|\psi|=1$，能量只剩 $\tfrac12\int|D_A\psi|^2$。同心圆的绕行数通过上一节的环积分给出，它连续依赖半径又取整数值，所以全环上是同一个 $m$。称此类相位属于绕行类 $m$。

**定理 3.2（固定绕行类的最小能量）。** 绕行数为 $m$ 的光滑相位场具有最小能量 $\pi(m-\alpha)^2\log(R/r_0)$。全部最小点为 $\psi=e^{i\beta}e^{im\vartheta}$，其中 $\beta$ 是常数。

**证明。** 能量的极坐标形式为
$$
\frac12\int_{r_0}^R\int_0^{2\pi}
\left[(\partial_r\theta)^2+\frac{(\partial_\vartheta\theta-\alpha)^2}{r^2}\right]r\,\mathrm d\vartheta\,\mathrm dr.
$$
这里的局部相位导数是全局量。在每个固定半径，$\int_0^{2\pi}(\partial_\vartheta\theta-\alpha)\,\mathrm d\vartheta=2\pi(m-\alpha)$。由 Cauchy–Schwarz，角向平方的积分至少为 $2\pi(m-\alpha)^2$。径向项非负，再积分 $\int_{r_0}^R\mathrm dr/r$ 得下界。所给的 $\psi$ 使径向项为零且角向导数恒为 $m$，因而达到下界。

反过来，若能量达到下界，连续性使径向导数处处为零，并使每个半径的角向导数等于其平均 $m$。去掉 $e^{im\vartheta}$ 后，单位复函数沿两个方向的导数都为零。连通性使其为一个常相位因子。$\square$

## 3.3 相邻整数何时并列

若不预先规定绕行数，能量最小的整数是离 $\alpha$ 最近的整数。当 $\alpha$ 恰为两个相邻整数的中点时，有两个等能绕行类。例如 $\alpha=3/2$ 时，$m=1,2$ 同时给出能量 $\pi\log(R/r_0)/4$。$\alpha$ 改为 $8/5$ 时，$m=2$ 成为唯一的最小能量绕行类。

在 $m$ 类的极小场，电流为 $(m-\alpha)e_\vartheta/r$。沿同心圆的两项环量分别为 $2\pi\alpha$ 和 $2\pi(m-\alpha)$，恰好合成 $2\pi m$。若 $\alpha$ 不是整数，就没有一个极小相位能使整条同心圆上的电流为零。这一比较以固定磁势为前提。

## 习题

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 用定义在单位圆附近的 $\psi(x,y)=x+iy$，并取 $A=0$。求逆时针沿单位圆绕一圈的 $m$、$\oint J/|\psi|^2\cdot\mathrm dx$，再计算反向绕行的两个量。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 在本章圆环取 $r_0=1,R=e$、$\alpha=5/4$。求最小能量的绕行数、最小能量，以及该极小相位沿同心圆的电流环量。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 固定 $m$ 和 $\alpha$，考虑 $\psi=e^{im\vartheta}e^{i\lambda\log r}$，其中 $\lambda$ 是实数。计算它的能量，指出何时达到该绕行类的最小值。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 取 $\alpha=-1/2$。求所有最小能量绕行数，并比较这些极小相位在同一半径处的电流大小和方向。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 在圆盘上取 $A=\tfrac b2(-y,x)$，并令 $\psi=x+iy$。对半径为 $r>0$ 的逆时针圆，分别计算磁通与电流修正的环量，核对命题 3.1。说明为什么曲线内部出现零点时这条计算仍可进行。

</div>

[本章习题解答](SOLUTIONS.md#第三章)
