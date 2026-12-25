# 第二十九章　水面波的波纹在走，为什么能量未必跟它同速

浅水方程常把重力波写成以固定速度传播的模式。但水深一旦不能忽略，流速沿竖直方向有结构，短波还会感到表面张力；波峰和一小包波的速度就不再一样。本章从自由表面的两个条件推导色散式，再不用传播射线的定义，直接从流体做功算出平均能流。这样可以核对群速到底是公式里的导数，还是在这个模型里真的等于能量通量除以能量密度。

## 1　竖直速度不能在底板上穿出去

取常水深 $H>0$ 的平面层 $-H<z<0$，忽略黏性、旋转和背景流，密度为常数 $\rho>0$，表面张力为 $\sigma\ge0$。令 $\tau=\sigma/\rho$，$g>0$ 为重力加速度。小振幅、无旋扰动的速度为 $\nabla\phi$，表面位移为 $\eta$；将边界条件线性化到固定平面，得到
$$
 \begin{aligned}
 \phi_{xx}+\phi_{zz}&=0,&&-H<z<0,\\
 \phi_z(-H)&=0,\\
 \eta_t&=\phi_z(0),&\quad
 \phi_t(0)+g\eta-\tau\eta_{xx}&=0. \tag{29.1}
 \end{aligned}
$$
自由面首先是跟着流体移动的面，所以有运动条件；同时自由面上的压力受高程和线性曲率共同决定，所以还有动力条件。用负号 $-\tau\eta_{xx}$，正好使表面张力对向上凸出的波峰给出恢复项。

**命题 29.1（有限水深的重力–毛细色散）。** 对右行正波数 $k>0$，设 $\eta=\operatorname{Re}(A e^{i(kx-\omega t)})$，其中 $A\ne0$。正频率满足
$$
 \omega(k)^2=(gk+\tau k^3)\tanh(kH). \tag{29.2}
$$

**证明。** 势的复振幅 $F(z)$ 满足 $F''-k^2F=0$，底板条件筛掉 $\sinh(k(z+H))$ 分量，所以 $F(z)=D\cosh(k(z+H))$。运动条件给 $F'(0)=-i\omega A$，故
$$
 F(0)=\frac{-i\omega A}{k\tanh(kH)}.
$$
动力条件在振幅上写成 $-i\omega F(0)+(g+\tau k^2)A=0$；代入并约掉非零 $A$ 即得 (29.2)。$\square$

例如没有表面张力时，深水 $kH\gg1$ 给 $\omega^2\sim gk$，浅水 $kH\ll1$ 给 $\omega^2\sim gH k^2$。有正表面张力时，固定深度并取 $k\to\infty$，毛细项主导，$\omega^2\sim\tau k^3$。这些是不同极限，不必给所有深度统一指定一条常速度。

## 2　越过一个竖截面，机械能怎样守恒

以单位横向宽度计算，局部能量与向右通量为
$$
 \begin{aligned}
 \mathcal E(x,t)&=\frac{\rho}{2}\int_{-H}^0(\phi_x^2+\phi_z^2)\,dz
                  +\frac{\rho g}{2}\eta^2+\frac\sigma2\eta_x^2,\\
 \mathcal J(x,t)&=-\rho\int_{-H}^0\phi_t\phi_x\,dz-\sigma\eta_t\eta_x .
 \end{aligned} \tag{29.3}
$$
这里表面张力既参与储能，也有沿自由面送出能量的通量项，不能只把它加进色散关系。

验证守恒时，先在固定水层里用 $\Delta\phi=0$ 对体积动能求导，得到
$$
 \frac d{dt}\frac{\rho}{2}\int_{-H}^0|\nabla\phi|^2 dz
 =\rho\,\partial_x\!\int_{-H}^0\phi_t\phi_x\,dz
  +\rho\,\phi_t(0)\phi_z(0).
$$
底板项为零。自由面项是 $-\rho g\eta\eta_t+\sigma\eta_{xx}\eta_t$，与两个表面储能项的导数相加后，只剩 $\sigma\partial_x(\eta_x\eta_t)$。因此 $\mathcal E_t+\mathcal J_x=0$。这个推导并没有用单一波数，任意足够光滑的线性解都适用。

## 3　直接计算周期平均机械能流

**定理 29.2（单色波的能流与群速）。** 对 (29.2) 的单色波，周期平均记为横线，则 $\bar{\mathcal K}=\bar{\mathcal V}=\rho(g+\tau k^2)|A|^2/4$，且
$$
 \frac{\bar{\mathcal J}}{\bar{\mathcal E}}
    =\omega(k)\left[\frac1{2k}+\frac{\tau k}{g+\tau k^2}
                         +\frac{H}{\sinh(2kH)}\right]
    =\omega'(k). \tag{29.4}
$$

**证明。** 每个实正弦的平方平均是其复幅模平方的一半。故表面势能的平均值正是所写 $\bar{\mathcal V}$。对体积动能，竖直方程与底板条件给
$$
 \int_{-H}^0(|F'|^2+k^2|F|^2)\,dz
   =\overline{F(0)}F'(0)
   =\frac{\omega^2|A|^2}{k\tanh(kH)} .
$$
乘 $\rho/4$ 再用色散式就得到 $\bar{\mathcal K}=\bar{\mathcal V}$。

由 (29.3)，平均通量为
$$
 \bar{\mathcal J}
 =\frac{k\omega}{2}\left[\rho\int_{-H}^0|F|^2\,dz+\sigma |A|^2\right] .
$$
以 $F(z)=(-i\omega A)/(k\sinh(kH))\cosh(k(z+H))$ 积分，其平方积分用到 $\int_0^H\cosh^2(ks)\,ds=H/2+\sinh(2kH)/(4k)$。除以 $\bar{\mathcal E}=\rho(g+\tau k^2)|A|^2/2$ 并代入 (29.2)，即得 (29.4) 的第一式。最后对 (29.2) 作对数微分，恰好得到同一个括号，故它也等于群速。$\square$

这给出了群速在此模型中的能流解释，不是假定群速等于能流后倒推导数。例如纯深水重力波的群速约为相速的一半；极短深水毛细波却约为相速的 $3/2$ 倍。哪一组波数里两速度恰好一样，将由下一章的相速极小点决定。

## 习题

<div data-mb-exercise="ch29-ex01">

**29.1　只固定表面幅度时，深度怎样进入竖直速度。** 从 (29.1) 求 $F(z)$，核对底板竖直速度为零、表面竖直速度为 $-i\omega A$。如果把有限水深的势直接换成 $D e^{kz}$，哪个条件被破坏？

</div>

<div data-mb-exercise="ch29-ex02">

**29.2　毛细项为什么还带能流。** 从 $\tfrac{\sigma}2\eta_x^2$ 的时间导数以及动力边界项推出 $\mathcal J$ 的表面部分，并核对它对右行单色波的平均贡献为正（$\sigma>0$）。

</div>

<div data-mb-exercise="ch29-ex03">

**29.3　核对能量在两类储存中的分配。** 用 $F''=k^2 F$ 的分部积分算竖直动能积分，说明在有正表面张力时，只有重力势能这一部分为何不足以与动能相等。

</div>

<div data-mb-exercise="ch29-ex04">

**29.4　深水的两个群相速度比。** 以 (29.4) 计算纯重力深水波、纯毛细深水波（可将参数 $g$ 取零检查）的 $\omega'/(\omega/k)$，并在两种效应并存时写出深水极限的该比值。

</div>

<div data-mb-exercise="ch29-ex05">

**29.5　等相速等于等群速吗。** 若两个不同波数上的相速度数值相同，说明这不能推出两处群速相同。写出相速导数和群速之差的精确关系。

</div>

[查看习题解答](SOLUTIONS.md#第二十九章)
