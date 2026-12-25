# 第三十六章　同一个涡量有不同的势，螺旋度会随选择改变吗

前一章用外微分形式描述穿绕：某些积分不依赖我们拿哪一张面来计算。流体的整体旋绕也常用一个形式积分来记录，不过这次输入是连续分布的涡量，而且必须先选它的一个势。闭空间中，不同势给同一个积分；有边界时，两种看起来一样无害的改动却可能得出不同结果。本章用一个手能算完的圆柱形区域，区分“势加一个微分”和“势加任意闭形式”。

## 36.1　涡量二形式和它的势

设 $M$ 是定向紧三维光滑流形，允许有光滑边界，给定体积形式 $\Omega$。向量场 $b$ 对应二形式 $\beta=\iota_b\Omega$。Cartan 公式给
$$
            d\beta=\mathcal L_b\Omega=(\operatorname{div}_\Omega b)\Omega .
$$
所以散度为零等价于 $\beta$ 闭。但闭不等于恰当。以下另外假设存在全局一形式 $\alpha$，使 $\beta=d\alpha$；此时称 $\alpha$ 是该二形式的势。定义
$$
                     \mathcal H(\alpha)=\int_M \alpha\wedge d\alpha .
\tag{36.1}
$$
这个量称为螺旋度。若在 Euclidean 坐标里取 $\alpha=u\cdot dx$ 与标准体积形式，则 $d\alpha=\iota_{\nabla\times u}\Omega$，于是 $\alpha\wedge d\alpha=u\cdot(\nabla\times u)\,\Omega$。符号随整体定向改变，它不是平方范数，也不必为正。

## 36.2　闭空间上没有势选择误差，有边界就要专门核对

**命题 36.1（边界上的势差）。** 若 $\alpha'$ 和 $\alpha$ 为同一恰当二形式 $\beta$ 的两个势，记 $\eta=\alpha'-\alpha$，则 $d\eta=0$，且
$$
 \mathcal H(\alpha')-\mathcal H(\alpha)
             =\int_M\eta\wedge\beta
             =-\int_{\partial M}\iota^*(\eta\wedge\alpha) .
\tag{36.2}
$$
这里 $\iota:\partial M\hookrightarrow M$ 是包含映射，边界用 Stokes 定向。特别地，若 $\partial M$ 为空，任何闭势差均不影响螺旋度。若 $\eta=d\phi$，则还可写为
$$
          \mathcal H(\alpha+d\phi)-\mathcal H(\alpha)
                       =\int_{\partial M}\iota^*(\phi\beta).
\tag{36.3}
$$

**证明。** $d\alpha'=d\alpha$ 说明 $\eta$ 闭，代入 (36.1) 得第一式。$d(\eta\wedge\alpha)=d\eta\wedge\alpha-\eta\wedge d\alpha=-\eta\wedge\beta$，由 Stokes 推出 (36.2)。若 $\eta=d\phi$，则 $d(\phi\beta)=d\phi\wedge\beta$，因为 $d\beta=d^2\alpha=0$，给出 (36.3)。$\square$

因此 $\iota^*\beta=0$ 时，恰当的势差 $d\phi$ 不影响数值；若势差闭而不恰当，还不能这样下结论。另一条充分条件是限定势在边界上的拉回相同，即 $\iota^*\eta=0$，此时 (36.2) 直接为零。

**例 36.2（边界无通量，非恰当闭势差仍可改变结果）。** 取 $M=T^2_{x,y}\times[0,1]_z$，$x,y$ 都按周期一，定向 $dx\wedge dy\wedge dz$。置 $\alpha=z\,dx$，则 $\beta=dz\wedge dx$，它拉回两个边界都为零；且 $\alpha\wedge\beta=0$。改取 $\alpha'=\alpha+dy$，势差 $dy$ 闭而不恰当（沿 $y$ 基本圈积分为一），涡量没有改，但
$$
                  \alpha'\wedge\beta=dy\wedge dz\wedge dx
                                      =dx\wedge dy\wedge dz .
$$
故螺旋度从零变成一。原因不是边界的局部通量漏算了，而是非闭空间上还需知道势的周期选择。

## 习题

<div data-mb-exercise="ch36-ex01">

**36.1　环面上一个有符号的值。** 在周期一的标准三环面上，取 $\alpha=\cos(2\pi z)\,dx+\sin(2\pi z)\,dy$。求 $d\alpha$ 与 $\mathcal H(\alpha)$，核对定向的符号。

</div>

<div data-mb-exercise="ch36-ex02">

**36.2　非恰当的闭势差在闭空间上仍无妨。** 接练习 36.1，令 $\alpha'=\alpha+c\,dx+d\phi$，其中 $c$ 为常数、$\phi$ 为光滑周期函数。即使 $c\,dx$ 的周期非零，也证明新螺旋度不变。

</div>

<div data-mb-exercise="ch36-ex03">

**36.3　散度为零不等于有全局势。** 在标准三环面上取 $\beta=dx\wedge dy$。说明它闭却不恰当，指出检验这一点的二维周期面。它所对应的向量场是什么？

</div>

<div data-mb-exercise="ch36-ex04">

**36.4　用边界公式复算圆柱反例。** 在例 36.2，令 $\eta=dy$，按定向直接计算 $-\int_{\partial M}\iota^*(\eta\wedge\alpha)$。若将 $\eta$ 换成任意 $d\phi$，结果为什么不同？

</div>

<div data-mb-exercise="ch36-ex05">

**36.5　把坐标整体搬走或反转。** 给定向紧三维流形的微分同胚 $F:M\to M$，说明 $\mathcal H(F^*\alpha)$ 与 $\mathcal H(\alpha)$ 的关系，分别讨论保持和反转定向。可直接使用外导数与拉回可交换。

</div>

[查看本章题解](SOLUTIONS.md#第三十六章)
