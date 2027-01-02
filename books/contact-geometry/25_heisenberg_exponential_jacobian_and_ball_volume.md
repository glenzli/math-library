# 第二十五章　Heisenberg 指数映射的 Jacobian 与球体积

知道每个点的最短路之后，还可以问：让初速度在一个小区域里变动，这些路径的终点会覆盖多大的空间？这是端点映射的 Jacobian 问题。平面投影的变化是普通的旋转和缩放，高度的变化却来自扫过的面积；把两份变化分开，Jacobian 可以化成一个单变量函数。用它不仅能复算距离球的四次方伸缩，还能给出单位球体积的精确常数，并区分坐标参数写坏了和端点映射确实丢了一个方向。

## 25.1　水平终点参数与指数映射 Jacobian

沿用前两章的坐标与度量。用 $v\in\mathbb R^2$ 表示初始水平速度向量，用 $\theta$ 表示在单位时间内的有向转角。把平面看成复平面，法向测地弧的端点映射为
$$
\operatorname{Exp}(v,\theta)=(w,z),\qquad
 w=A(\theta)v,\qquad z=|v|^2 C(\theta),
$$
其中
$$
A(\theta)=\frac{e^{\mathrm i\theta}-1}{\mathrm i\theta}
=e^{\mathrm i\theta/2}s(\theta),\qquad
s(\theta)=\frac{2\sin(\theta/2)}{\theta},\qquad
C(\theta)=\frac{\theta-\sin\theta}{2\theta^2}.
$$
零处均用连续光滑延拓，$A(0)=s(0)=1,C(0)=0$。这里 $v$ 是两个笛卡尔分量，不是速度大小与方位角的极坐标；两种参数所得的体积元差一个 $|v|$，下节要显式计入。

在 $|\theta|<2\pi$，先作 $(v,\theta)\mapsto(w,\theta)$：固定 $\theta$ 的平面 Jacobian 为 $s(\theta)^2$。随后作 $(w,\theta)\mapsto(w,z)$，这时 $z=|w|^2F(\theta)$，$F=C/s^2$ 正是第二十四章的单调函数。因此第二份 Jacobian 是 $|w|^2F'(\theta)$。两步的乘积给
$$
\det D\operatorname{Exp}(v,\theta)=|v|^2 J(\theta),\qquad
J(\theta)=s(\theta)^4F'(\theta)
=\frac{2(1-\cos\theta)-\theta\sin\theta}{\theta^4},
\qquad J(0)=\frac1{12}.
\tag{25.1}
$$
最后一常数从三角函数展开得到：分子的二次项抵消，四次项为 $\theta^4/12$。由 $F'>0$ 可知在 $v\ne0,|\theta|<2\pi$ 内没有秩降点；此区间的映射也确实一一到偏轴点，因为 $F$ 能唯一由 $z/|w|^2$ 反解，随后 $v=A(\theta)^{-1}w$。

## 25.2　首次共轭时刻与割时刻

**命题 25.1（端点映射的首个退化）。** 对一条非零水平速度的法向测地线，若其转动率不为零，则端点映射首次秩降在有向转角到 $\pm2\pi$ 时，秩为二；若转动率为零，则没有这样的有限首个时刻。

**证明。** 改变观测时间 $T$，只是将单位时间参数 $(v,\theta)$ 改为 $(T v,T\theta)$，故在转角未到一圈且 $v\ne0$ 时，由 (25.1) 没有秩降。到 $\theta=\pm2\pi$ 时，应用第一节的原始光滑公式而不是除以 $s$ 的表达式。此处 $A=0$，对 $v$ 的变化只剩竖直分量 $2C(\theta)\langle v,\delta v\rangle$，且 $C(\theta)\ne0$。改变 $\theta$ 则在平面给 $A'(\theta)v=v/\theta\ne0$，故秩正好为二，核对应转动初水平速度的方位。转动率为零时每个正时间对应角度零、速度非零，仍由 (25.1) 无秩降。证毕。

端点映射秩降的这类时刻叫共轭时刻。上一章由全局能量比较得到首个割时，这是另一种判据：有些空间里两条不同的最短路可能先相遇，不必等到端点映射秩降。在这个模型里，两种判据都落在一整圈处；这不是从“共轭”和“割”词义相同推出来的。

## 25.3　Heisenberg 距离球的体积

设 $B_R$ 是原点中心、CC 半径 $R$ 的球。除去竖直轴（它的三维 Lebesgue 测度为零），球内的点恰由 $0<|v|<R$、$-2\pi<\theta<2\pi$ 一一参数化。将 $v$ 单独换成普通二维极坐标，(25.1) 就给
$$
|B_R|=2\pi \int_0^R \rho^3\,d\rho\int_{-2\pi}^{2\pi}J(\theta)\,d\theta
=\pi R^4\int_0^{2\pi}J(\theta)\,d\theta .
\tag{25.2}
$$
积分中既有端点映射的 $\rho^2$，又有速度平面的极坐标因子 $\rho$；若漏掉任一个，就不会得到正确的四次方。球的体积在这里指标准 $(x,y,z)$ Lebesgue 测度，换竖直坐标约定时数值会按整体体积元重标。

**定理 25.2（距离球的精确常数）。** 定义 $\operatorname{Si}(L)=\int_0^L(\sin t)/t\,dt$。在本书归一化下，
$$
|B_R|=R^4\left[\frac1{12}+\frac{\pi}{6}\operatorname{Si}(2\pi)\right].
\tag{25.3}
$$

**证明。** 记 $L=2\pi$，$N(t)=2(1-\cos t)-t\sin t$，$W(t)=\sin t-t\cos t$。它们满足 $N'=W$、$W'=t\sin t$，在零点分别为 $O(t^4)$、$O(t^3)$。$N(L)=0$，再积分两次分部积分：
$$
\int_0^L\frac{N(t)}{t^4}\,dt
=\frac13\int_0^L\frac{W(t)}{t^3}\,dt
=\frac{1}{6L}+\frac16\operatorname{Si}(L).
$$
第二步用 $W(L)=-L$，所以有一份非零的端点项 $1/(6L)$。零点的边界项全消失；不能因为在端点 $\sin t=0$ 就把 $W(L)$ 也当成零。把它代进 (25.2) 即得 (25.3)。证毕。

## 习题

<div data-mb-exercise="ch25-ex01" data-mb-answer="ch25-ex01-answer">

**练习 25.1。** 从 $A(\theta)$、$C(\theta)$ 的幂级数直接算 $\theta=0$ 处的端点映射 Jacobian（取任意 $v\ne0$），独立核对 (25.1) 的极限。

</div>

<div data-mb-exercise="ch25-ex02" data-mb-answer="ch25-ex02-answer">

**练习 25.2。** 当 $\theta=2\pi$ 且 $v\ne0$，明确写出 $D\operatorname{Exp}$ 在纯 $\delta v$ 与纯 $\delta\theta$ 上的作用，求核，并联系上一章的竖轴最短路族。

</div>

<div data-mb-exercise="ch25-ex03" data-mb-answer="ch25-ex03-answer">

**练习 25.3。** 定义在偏轴点上的参数分布：从距离单位球中按 Lebesgue 体积均匀取点，再反解 $(v,\theta)$。证明速度大小 $\rho$ 与转角 $\theta$ 独立，并求 $\mathbb P(\rho\le a)$（$0<a<1$）。

</div>

<div data-mb-exercise="ch25-ex04" data-mb-answer="ch25-ex04-answer">

**练习 25.4。** 算 $J(\pi)$，再求 $J$ 从左侧接近 $2\pi$ 时的一阶项，说明首次秩降不是一个高阶平坦零点。

</div>

<div data-mb-exercise="ch25-ex05" data-mb-answer="ch25-ex05-answer">

**练习 25.5。** 不用体积常数公式，证明体积概率下 $d_{\rm CC}(0,\gamma)$ 的密度在半径为 $R$ 的球内与距离的三次方成比例；求它的均值和二阶矩。

</div>
