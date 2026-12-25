# 第三十六章　黑洞转起来以后，同一半径的两种圆轨道还对称吗

在 Schwarzschild 时空，一处给定的圆轨道向哪个方向绕，角速度的大小都一样。旋转黑洞的度规把时间与方位角混在一起，即使一个局部观察者的角动量为零，他在远方使用的坐标中也会转动。我们从赤道面的径向测地线方程算出两个圆轨道分支，区分坐标角速度、角动量和光速条件，再用一个单调的三次式确定每个方向上有质量圆轨道能靠近到什么位置。

## 36.1　赤道面上的时间与转角交叉项

采用 $G=c=M=1$ 的几何单位，$M$ 为黑洞质量。设 Kerr 自旋参数 $0\le a<1$，考虑外视界 $r_+=1+\sqrt{1-a^2}$ 之外。由于度规关于赤道反射对称，从赤道出发且初速度切于赤道的测地线保持在赤道。其线元为
$$
 ds^2=-\left(1-\frac2r\right)dt^2-\frac{4a}{r}\,dt\,d\phi
       +\left(r^2+a^2+\frac{2a^2}r\right)d\phi^2
       +\frac{r^2}{\Delta}\,dr^2,\qquad
 \Delta=r^2-2r+a^2.
\tag{36.1}
$$
因此 $g_{t\phi}=-2a/r$，即交叉项系数的一半。圆周世界线写作 $U=u^t(\partial_t+\Omega\partial_\phi)$，$\Omega=d\phi/dt$。如果用固有时间参数，沿时移与轴转两个 Killing 场得到每单位静质量的能量和角动量
$$
 E=-u^t(g_{tt}+g_{t\phi}\Omega),\qquad
 L=u^t(g_{t\phi}+g_{\phi\phi}\Omega).
$$
所以角动量的正负不能只根据 $\Omega$ 判定，而是要和局部零角动量的角速度比较：
$$
 \omega_{\rm z}=-\frac{g_{t\phi}}{g_{\phi\phi}}
      =\frac{2a}{r^3+a^2r+2a^2}.
\tag{36.2}
$$
外区 $\Delta>0$，故 $g_{tt}g_{\phi\phi}-g_{t\phi}^2=-\Delta<0$。取 $\Omega=\omega_{\rm z}$ 后，$\partial_t+\Omega\partial_\phi$ 的范数平方是 $-\Delta/g_{\phi\phi}<0$，可以归一成类时速度。这位观察者不一定沿测地线运动；「角动量为零」不是「不受力」。

## 36.2　只看径向方程如何求出两支角速度

**命题 36.1（Kerr 赤道圆形测地线）。** 令 $\sigma=\pm1$ 分别表示坐标角速度的方向。赤道圆形测地线的角速度只能是
$$
              \Omega_\sigma=\frac{\sigma}{r^{3/2}+\sigma a}.
\tag{36.3}
$$
令 $x=\sqrt r$、$D_\sigma=x^3-3x+2\sigma a$。分支为类时当且仅当 $D_\sigma>0$。选择未来方向后
$$
 \begin{aligned}
 u^t_\sigma &=\frac{x^3+\sigma a}{x^{3/2}\sqrt{D_\sigma}},\\
 E_\sigma  &=\frac{x^3-2x+\sigma a}{x^{3/2}\sqrt{D_\sigma}},\\
 L_\sigma  &=\frac{\sigma(x^4-2\sigma a x+a^2)}{x^{3/2}\sqrt{D_\sigma}}.
 \end{aligned}
\tag{36.4}
$$

**证明。** 用测地线拉格朗日函数 $g_{\alpha\beta}\dot x^\alpha\dot x^\beta/2$。在 $r$ 恒定时，径向 Euler–Lagrange 方程的径向速度项消失，剩
$$
  \partial_r g_{tt}+2\Omega\,\partial_r g_{t\phi}
                   +\Omega^2\partial_r g_{\phi\phi}=0.
$$
由 (36.1) 化成 $(r^3-a^2)\Omega^2+2a\Omega-1=0$。因为 $r>r_+\ge1>a$，两根化简为 (36.3)。反过来，取任一根且固定 $r,\theta=\pi/2$，选恒定 $\dot t>0,\dot\phi=\Omega\dot t$，则两 Killing 动量恒定，径向条件成立，赤道反射保证纬向方程也满足。将 (36.3) 代入范数得到
$$
 -(g_{tt}+2g_{t\phi}\Omega_\sigma+g_{\phi\phi}\Omega_\sigma^2)
      =\frac{x^3 D_\sigma}{(x^3+\sigma a)^2}.
$$
这是类时性与 $u^t$ 的公式。最后按两个 Killing 动量的定义代入 $u^t_\sigma$ 得 $E_\sigma,L_\sigma$。其中 $x^4-2\sigma a x+a^2=(a-\sigma x)^2+x^2(x^2-1)>0$，所以这两个测地线分支的 $L$ 确实分别为正、负。

这两支轨道的坐标速度大小不是逐向简单加上相同的 $\omega_{\rm z}$：$\omega_{\rm z}$ 定义局部零角动量参考，而 $\Omega_\sigma$ 还受径向测地线条件约束。当 $a=0$ 时两支给出 $\Omega_\pm=\pm r^{-3/2}$，恢复 Schwarzschild 的结果。

## 36.3　光子圆轨道是类时圆轨道的下边界

**推论 36.2（外区光子半径唯一）。** 对每个 $\sigma$，有恰一个 $x_{\rm ph,\sigma}>\sqrt{r_+}$ 使 $D_\sigma=0$。相应的 $r_{\rm ph,\sigma}=x_{\rm ph,\sigma}^2$ 是该方向的赤道圆形零测地线，并且类时圆轨道仅在 $r>r_{\rm ph,\sigma}$ 存在。对 $a>0$，同向的光子半径小于反向的光子半径。

**证明。** $D_\sigma'(x)=3(x^2-1)>0$ 在 $x>\sqrt{r_+}>1$ 成立。令 $x_+=\sqrt{r_+}$ 与 $z=\sqrt{2-r_+}$，则 $a=x_+ z$，且 $0\le z<1$，所以
$$
 D_\sigma(x_+)=x_+(r_+-3+2\sigma z)
            =-x_+(1-\sigma z)^2<0 .
$$
而 $D_\sigma$ 随 $x\to\infty$ 趋正无穷，唯一根存在。那里范数为零，按上一证明中的径向条件仍给一条圆形测地线，只是不再使用固有时间归一化。对同一 $x$，$D_+(x)-D_-(x)=4a>0$，而两式皆递增，所以 $+$ 的过零处更靠内。

经典的旋转黑洞圆轨道结果见 [Bardeen、Press 与 Teukolsky 的原文](https://doi.org/10.1086/151796)。本章区分了三件事：外视界位置、某方向圆形测地线能否为类时，以及一个给定类时圆轨道是否稳定。最后一个问题由下一章的径向二阶变化决定，不能仅从本章分母为实数推断。

## 习题

<div data-mb-exercise="ch36-ex01">

**36.1　径向方程里交叉项为何有因子二。** 从 (36.1) 写出环向和时间部分的测地线拉格朗日函数，令 $r$ 恒定，推导 $\Omega$ 的二次方程及两个分支。

</div>

<div data-mb-exercise="ch36-ex02">

**36.2　零角动量观察者也会转。** 推导 $\omega_{\rm z}$，并求从外侧趋于 $r_+$ 时的坐标角速度极限。说明为什么这个极限不代表有一位类时观察者固定在视界上。

</div>

<div data-mb-exercise="ch36-ex03">

**36.3　回到不旋转的情形。** 当 $a=0$ 时，从 (36.4) 得 $u^t,E,L$，并给出赤道的类时圆轨道存在条件与光子半径。

</div>

<div data-mb-exercise="ch36-ex04">

**36.4　哪一种光子轨道恰在 $r=2$。** 求使同向分支的光子轨道位于 $r=2$ 的 $a$，确认该半径在外视界之外，然后判断反向的光子轨道是否也在 $r=2$。

</div>

<div data-mb-exercise="ch36-ex05">

**36.5　物质的环向符号与观察者的参考角速度。** 用 (36.2) 和 (36.4) 说明类时同向测地线满足 $\Omega_+>\omega_{\rm z}$，而反向满足 $\Omega_-<\omega_{\rm z}$；不要直接用角速度是否正来替代角动量的符号。

</div>

[查看习题解答](SOLUTIONS.md#第三十六章)
