# 第四十二章　Gauss 连接公式：在 $z=1$ 的两个模式各占多少

[第十一章](11_euler_integral_and_gauss_boundary_values.md) 用 Beta 积分判断了超几何函数靠近一时是有限、对数发散还是幂次发散。但主导项之外，还有一条较小的解支，普通端点极限往往读不到它的系数。本章在 $z=1$ 附近写出两条独立解，再把从 $z=0$ 归一化的 Gauss 函数拆进去。两个系数分别在参数的不同侧容易确定，最后用参数的解析性把两份读数合到完整的连接公式。

## 42.1 绕过共振时有两条独立解

固定实数 $a,b>0$，设 $\delta=c-a-b$，先假设 $\operatorname{Re}c>\max(a,b)$ 且 $\delta\notin\mathbb Z$。记 $t=1-z$，只在 $0<t<1$ 上把 $t^\delta$ 定为 $\exp(\delta\log t)$，其中 $\log t$ 为实对数。将超几何微分方程改写成

$$
t(1-t)u''+[1-\delta-(a+b+1)t]u'-ab\,u=0 .
$$

一条解为

$$
U_\delta(t)=F(a,b;1-\delta;t).
$$

另一条把 $u=t^\delta v$ 代入，$v$ 的超几何参数变为 $a+\delta,b+\delta;1+\delta$，因此可取

$$
V_\delta(t)=t^\delta W_\delta(t),\qquad
W_\delta(t)=F(c-a,c-b;1+\delta;t).
$$

两个规则级数都从常数一开始。在 $t\downarrow0$，Wronskian 为 $t^{\delta-1}(\delta+O(t))$，所以不恒为零；由二阶线性微分方程的唯一性，它在整个 $(0,1)$ 上没有零点。特别地，可以在固定的 $t=1/2$ 处按函数值和导数唯一配出

$$
F(a,b;c;1-t)=A(c) U_\delta(t)+B(c)V_\delta(t).
$$

因为涉及的各个级数及其一阶导数在参数紧集上一致解析，且配系数的二阶行列式处处非零，$A,B$ 都是 $c$ 的全纯函数，定义域为 $\operatorname{Re}c>\max(a,b)$ 去掉 $\delta\in\mathbb Z$ 对应的点。

## 42.2 两个系数分别在哪里容易读到

实参数且 $\delta>0$ 时，$V_\delta(t)\to0$、$U_\delta(t)\to1$，所以由第十一章 Gauss 求和值，

$$
A(c)=\frac{\Gamma(c)\Gamma(\delta)}{\Gamma(c-a)\Gamma(c-b)}.
$$

实参数且 $-\min(a,b)<\delta<0$ 时，先乘 $t^{-\delta}$，则规则支的贡献趋零。Euler 变换把 $t^{-\delta}F(a,b;c;1-t)$ 正好变成 $F(c-a,c-b;c;1-t)$；它的端点指数为 $-\delta>0$，可再用 Gauss 公式。这样得到

$$
B(c)=\frac{\Gamma(c)\Gamma(-\delta)}{\Gamma(a)\Gamma(b)}.
$$

两个右边在相同的去共振参数域中都全纯。半平面去掉离散点仍连通，因此分别对 $A$ 与 $B$ 用全纯函数恒等定理，把只在一个实参数区间读出的值推广到整个参数域。把两式代回，才得到完整连接公式。这一步不能改成只看一个端点极限而猜第二个常数：在每种符号下，确有一条模式在相应极限里被遮掉。

## 42.3 不要在共振点直接分别代入

当 $\delta$ 接近零，$A$ 和 $B$ 分别出现相反方向的一阶极点；而 $F(a,b;c;1-t)$ 对每个固定 $0<t<1$ 在 $\delta=0$ 仍全纯。得到正确极限要先将两条模式合起来。下一章会把 $\Gamma$ 因子的 Laurent 展开与 $t^\delta$ 一起展开，算出临界对数和它旁边的有限常数。对其它整数 $\delta$，本章选取的某些规则级数也可能分母消失，不能把这里的非整数公式按项原样搬过去。

## 42.4 习题

<div data-mb-exercise="ch42-ex01">

**1. 直接核对第二条模式。** 将 $u=t^\delta v$ 代入 42.1 的方程，写出 $v$ 的三个超几何参数，并计算两条标准解的 Wronskian 首项。

</div>

<div data-mb-exercise="ch42-ex02">

**2. 有限极限旁的平方根。** 对 $F(1,1;5/2;1-t)$，求 $A,B$，给出包括首个非解析项的端点渐近式。

</div>

<div data-mb-exercise="ch42-ex03">

**3. 发散旁边还有常数。** 对 $F(1,1;3/2;1-t)$，算出发散系数与紧随其后的常数。再通过 Euler 积分的一次换元独立核对。

</div>

<div data-mb-exercise="ch42-ex04">

**4. Euler 变换会交换系数吗？** 将参数换成 $(c-a,c-b;c)$，再乘上 $t^\delta$。比较新的两条基解和两个系数与变换前的关系。

</div>

<div data-mb-exercise="ch42-ex05">

**5. 有限值不等于有限导数。** 对实 $a,b>0$ 与 $0<\delta<1$，从连接公式求 $\frac{d}{dz}F(a,b;c;z)$ 在 $z\uparrow1$ 时的主项，并判定符号。

</div>

[本章习题解答](SOLUTIONS.md#第四十二章)
