# 第四章　规定边界电势以后，里面的电势怎样选出来

第三章的两层电介质可以在每一层里画一段直线，再用接缝条件把两条线接好。区域变成弯曲的，介电率也不再只分两种时，想先猜出电势图形就困难了。不过边界读数已经给定，两种试探电势若只在区域内部有所不同，它们仍可以放到同一本能量账里比较。真正平衡的电势，在每个不改变边界的扰动方向上，一阶能量变化都为零。还需要说明两件事：这样的电势确实存在，以及当自由电荷不为零时，哪一本账才是应当拿来最小化的。

## 4.1 不对介电率求导，也能写出场方程

取非空有界开集 $\Omega\subset\mathbb R^d$，其中 $d\ge1$。考虑理想线性、各向同性、无耗散电介质，绝对介电率 $\varepsilon$ 是实可测函数，并且存在两个常数
$$
0<\varepsilon_{\min}\le \varepsilon(x)\le\varepsilon_{\max}<\infty
\quad\text{对几乎所有 }x\in\Omega.
\tag{4.1}
$$
自由体电荷密度记为 $\rho_{\rm f}\in L^2(\Omega)$，本节没有额外的内部自由面电荷。沿用第三章的通量律与电势定义，$\mathbf E=-\nabla\phi$、$\mathbf D=\varepsilon\mathbf E$，所以区域内部的方程是
$$
-\operatorname{div}(\varepsilon\nabla\phi)=\rho_{\rm f}.
\tag{4.2}
$$
这里绝不是先对可能跳变的 $\varepsilon$ 求普通导数。对于足够光滑的情形，将 (4.2) 乘以内部的光滑紧支撑函数 $v$，积分并分部积分，便把散度转到 $v$ 上，得到 $\int_\Omega\varepsilon\nabla\phi\cdot\nabla v=\int_\Omega\rho_{\rm f}v$。每一项只需要一阶势导数；即使介电率只可测，这两项也仍能定义。

**定义 4.1（给定边界类的弱解）。** 记 $H^1(\Omega)$ 为函数与其一阶弱导数均平方可积的实空间，$H_0^1(\Omega)$ 为 $C_c^\infty(\Omega)$ 在 $H^1$ 范数下的闭包。用一个已知延拓 $G\in H^1(\Omega)$ 表示边界数据，待选势的集合为 $G+H_0^1(\Omega)$。在有通常迹定理的区域中，这就是说函数的边界迹与 $G$ 相同；即使不引入迹运算，仿射集也独立于同一边界类内所选的代表。记
$$
a_\varepsilon(u,v)=\int_\Omega\varepsilon\nabla u\cdot\nabla v\,dx,\qquad
\ell(v)=\int_\Omega \rho_{\rm f}v\,dx .
$$
弱解指 $\phi\in G+H_0^1(\Omega)$ 且对每个 $v\in H_0^1(\Omega)$ 满足 $a_\varepsilon(\phi,v)=\ell(v)$ 的函数，包括几乎处处相等的识别。

将测试函数从光滑紧支撑函数扩到 $H_0^1$，依据是定义中的稠密性和 Cauchy–Schwarz 不等式给出的连续性。这个做法与式 (4.2) 的分布意义一致，并且保留了在经典分层模型中看见的通量连续。例如，若区域被一个光滑内部界面分成两侧，势连续，各侧的位移场光滑到界面；把积分分部后相加，就在界面留下 $\varepsilon_-\partial_{\mathbf n}\phi_- -\varepsilon_+\partial_{\mathbf n}\phi_+$ 乘测试函数的积分，这里 $\mathbf n$ 从负侧指向正侧。没有面源时，该积分为零。若通量可逐点连续取值，取局部同号的测试函数，便知道这个跳跃逐点为零，正好是第三章所要求的法向位移匹配。

## 4.2 能量差不是近似，而是平方项

**定理 4.2（变分存在性与能量极小）。** 在上述假设下，定义 4.1 的弱解唯一存在。对 $u\in G+H^1_0(\Omega)$，定义
$$
\mathcal I(u)=\tfrac12 a_\varepsilon(u,u)-\ell(u).
\tag{4.3}
$$
则弱解 $\phi$ 恰是这个仿射类上的唯一最小化者，而且
$$
\mathcal I(\phi+w)-\mathcal I(\phi)=\tfrac12a_\varepsilon(w,w)
\quad(w\in H_0^1(\Omega)).
\tag{4.4}
$$

**证明。** 先给零边界试探函数的范数作一个估计。用边长在第一坐标方向为 $L$ 的有界长方盒包住 $\Omega$，把 $\varphi\in C_c^\infty(\Omega)$ 在 $\Omega$ 外延为零。在固定其它坐标后，$\varphi$ 的值是沿第一坐标从盒左端积分其偏导。由 Cauchy–Schwarz，再对盒内位置积分，
$$
\|\varphi\|_{L^2(\Omega)}\le L\|\partial_1\varphi\|_{L^2(\Omega)}
\le L\|\nabla\varphi\|_{L^2(\Omega)} .
$$
用闭包定义可延到所有 $H_0^1$ 函数。因而由 (4.1)，$a_\varepsilon(v,v)^{1/2}$ 与 $H^1$ 范数在 $H_0^1$ 上等价，且 $a_\varepsilon$ 是内积。闭子空间 $H_0^1$ 在原范数下完备，也在这个等价范数下完备。

令 $F(v)=\ell(v)-a_\varepsilon(G,v)$。它是连续线性泛函，因为
$$
|F(v)|\le
\bigl(L\|\rho_{\rm f}\|_2+\varepsilon_{\max}\|\nabla G\|_2\bigr)
\|\nabla v\|_2 .
$$
在以上能量内积的实 Hilbert 空间中，Riesz 表示定理说，每个连续线性泛函恰能写作与唯一向量的内积。因此有唯一 $w_0\in H_0^1$ 使 $a_\varepsilon(w_0,v)=F(v)$。令 $\phi=G+w_0$，即得到唯一弱解。有关这一空间和 Dirichlet 弱形式的标准基础可参见 J. K. Hunter 的[椭圆方程讲义 §4.1–4.3](https://math.ucdavis.edu/~hunter/pdes/ch4.pdf)。

现在沿 $w\in H_0^1$ 展开 (4.3)。线性项为 $a_\varepsilon(\phi,w)-\ell(w)=0$，剩下 (4.4) 的平方项。该项仅在 $w=0$ 时为零，所以 $\phi$ 唯一极小。反过来，在任一最小化者处，由于 $u+tw$ 对每个 $t\in\mathbb R$ 都可试，关于 $t$ 的二次多项式在 $t=0$ 的一次项必须为零。对每个 $w$ 如此，正是弱方程。$\square$

当 $\rho_{\rm f}=0$，式 (4.3) 就是固定边界电势下的场能。若体自由电荷给定且不为零，需要一起计入 $-\int\rho_{\rm f}u$；单独极小化场能会把带源问题错写成无源问题。式 (4.4) 也指出，两个势图形的能量差由它们梯度之差决定，不由势图上某个点的偶然高低决定。

## 4.3 介电率改变，固定电势的场能如何变化

**例题 4.3（从许多层变成连续变化的介质）。** 在区间 $(0,L)$ 中，仍采用 (4.1)，取 $\rho_{\rm f}=0$ 和端点势 $\phi(0)=V$、$\phi(L)=0$。把结果按单位横截面积解释。记 $S=\int_0^L\varepsilon(x)^{-1}\,dx$，则
$$
\phi(x)=\frac{V}{S}\int_x^L\frac{dt}{\varepsilon(t)},\qquad
\mathcal E=\tfrac12\int_0^L\varepsilon|\phi'|^2\,dx=\frac{V^2}{2S}.
\tag{4.5}
$$

**解。** 被积函数有界，故 $\phi$ 绝对连续且在 $H^1$ 中，端点值正确，$\varepsilon\phi'=-V/S$ 几乎处处成立。对零端点的试探函数，$\int_0^L v'=0$，所以弱方程成立。这里用到区间上 $H^1$ 函数具有绝对连续代表，且 $H_0^1$ 恰是两端为零的函数这一标准一维迹结论。代入该梯度即可算出 $\mathcal E$。反过来，任意具有相同端点值的试探势 $u$ 满足
$$
V^2=\left|\int_0^L u'(x)\,dx\right|^2
\le S\int_0^L\varepsilon|u'|^2\,dx .
$$
等号要求 $\varepsilon u'$ 是常数，由端点差把常数定为 $-V/S$。第三章的分层公式正好是 $S$ 在分段常数介电率情形下的积分值。

**命题 4.4（材料变化的双边能量界）。** 对同一边界类，假设没有自由体电荷。令 $\varepsilon_1,\varepsilon_2$ 各满足 (4.1)，$\phi_1,\phi_2$ 是各自弱解，$E_j=\tfrac12a_{\varepsilon_j}(\phi_j,\phi_j)$。则
$$
\tfrac12\int_\Omega(\varepsilon_2-\varepsilon_1)|\nabla\phi_2|^2\,dx
\le E_2-E_1
\le\tfrac12\int_\Omega(\varepsilon_2-\varepsilon_1)|\nabla\phi_1|^2\,dx .
\tag{4.6}
$$
尤其若 $\varepsilon_2\ge\varepsilon_1$ 几乎处处，则 $E_2\ge E_1$。

**证明。** 在介质 $1$ 的问题中试用 $\phi_2$，最小性给出 $E_1\le\tfrac12a_{\varepsilon_1}(\phi_2,\phi_2)$。这条不等式两边从 $E_2$ 减去，就得到左侧界。再于介质 $2$ 的问题中试用 $\phi_1$，得到右侧界。材料逐点增加时，左侧积分非负，故能量不减。$\square$

较大的介电率可能重新分配场，不能只看某一点的电场变大还是变小。双边界使用的是两套各自平衡的场，且边界电势固定；这不等于固定极板总电荷时的结论。下一章会将不同的边界电势看成多个输入，再把相应的能量表写成一张有限大小的矩阵。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（有自由电荷时极小化哪一本账）。** 两端保持零势，在 $(0,L)$ 内取常介电率 $\varepsilon>0$ 和常自由体电荷 $\rho_{\rm f}=\rho_0$。求弱解，计算场能 $\tfrac12\int_0^L\varepsilon|\phi'|^2$ 及 $\mathcal I(\phi)$。若 $\rho_0\ne0$，只极小化场能会得到什么，为什么不对？

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（线性变化的介电率，非线性的电势）。** 在 $(0,L)$ 取 $\varepsilon(x)=\varepsilon_0(1+x/L)$，$\varepsilon_0>0$，无自由电荷，端点势为 $V,0$，$V\ne0$。求弱解与场能，比较连接两个端点的直线试探势的场能。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（改一点自由电荷，场改多少）。** 同一区域、同一介质和边界类下，分别取 $\rho_1,\rho_2\in L^2(\Omega)$，对应弱解为 $\phi_1,\phi_2$。用定理 4.2 证明中的盒宽 $L$ 给出 $\|\nabla(\phi_1-\phi_2)\|_2$ 关于 $\|\rho_1-\rho_2\|_2$ 的上界，不要求任一解有二阶经典导数。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（把自由面电荷写进测试积分）。** 在 $(0,a+b)$ 中，$a,b>0$，左右两层常介电率为 $\varepsilon_1,\varepsilon_2>0$，两端接零势。内部 $x=a$ 有给定的单位面积自由电荷 $\sigma$。在弱方程右端用 $\ell(v)=\sigma v(a)$，证明这仍是有界泛函，并求电势的分段斜率、界面势及两侧的通量跳跃。核对这时的场能等于 $\sigma\phi(a)/2$。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（几乎处处为正仍不够）。** 在 $(0,1)$ 取 $\varepsilon(x)=x$、$\rho_{\rm f}=0$，端点势为 $1,0$。对 $0<\delta<1$ 取试探势在 $0\le x\le\delta$ 等于 $1$、在 $\delta<x\le1$ 等于 $\ln(1/x)/\ln(1/\delta)$。计算这些试探势的场能，求该仿射类的能量下确界，并说明为什么没有 $H^1$ 最小化者。

</div>
