# 第二章　高一维的测地线怎样投影

在同一个带圆纤维的平面上，让两个粒子从同一点出发，它们沿底空间的初速度相同。一个从一开始就水平移动，另一个也沿纤维方向转动。沿总空间的度量求测地线，就能比较它们在平面上画出的轨迹。差别来自绕圆的动量，并且恰好由第一章的曲率二形式量出。若把初速度标在图上，这两条投影可以从同一方向起步，其后却分别走出直线和圆弧。

## 2.1 圆周对称性留下一个常量

沿用[第一章](01_circle_metrics_and_holonomy.md)的正定度量，圆半径 $a$ 固定。记底空间曲线为 $x(t)$、圆角为 $\theta(t)$，点号表示对仿射参数 $t$ 求导。测地线是能量泛函的驻曲线，其 Lagrange 函数为
$$
L(x,\theta,\dot x,\dot\theta)=\frac12g_x(\dot x,\dot x)
+\frac{a^2}{2}\bigl(\dot\theta+A_x(\dot x)\bigr)^2 .
$$
因为 $L$ 不含 $\theta$ 本身，沿测地线有
$$
p=\partial_{\dot\theta}L=a^2\bigl(\dot\theta+A_x(\dot x)\bigr),\qquad \dot p=0.
$$
这个量是速度与圆周方向 $\partial_\theta$ 的度量内积。在 $\theta'=\theta+\chi(x)$ 下，$\dot\theta'$ 与 $A'(\dot x)$ 的变化相消，因此 $p$ 的定义与角度规范无关。在已知底空间曲线之后，原角度由 $\dot\theta=p/a^2-A(\dot x)$ 积分恢复。

## 2.2 消去角速度后读取投影方程

固定 $p$ 时，对底空间的变分应控制的是圆动量。将 $L-p\dot\theta$ 中的 $\dot\theta$ 换成 $p/a^2-A(\dot x)$ 得到 **Routh 函数**
$$
L_p(x,v)=\frac12g_x(v,v)+pA_x(v)-\frac{p^2}{2a^2}.
$$
它的好处是，在固定 $p$ 的前提下，对 $x$ 或 $v$ 求导时因替换 $\dot\theta$ 带来的链式项恰乘 $\partial_{\dot\theta}L-p=0$。这些偏导与原 $L$ 在同一取值处对底变量所得的偏导一致。

**定理 2.1（测地线投影与重建）。** 记 $F=dA$，以 $\nabla$ 表示底空间的 Levi-Civita 联络。一条总空间测地线的底空间投影满足
$$
g(w,\nabla_{\dot x}\dot x)=pF(w,\dot x)\qquad(w\in T_xM).
$$
反过来，若一条底空间曲线满足此式，给定任意初始角并按 $\dot\theta=p/a^2-A(\dot x)$ 积分，就重建出具有圆动量 $p$ 的测地线。沿该投影，$g(\dot x,\dot x)$ 是常量。

**证明。** 在局部坐标下，对 $L_p$ 写出底空间的 Euler–Lagrange 方程。度量部分等于
$$
\frac{d}{dt}(g_{ij}\dot x^j)-\frac12\partial_i g_{jk}\dot x^j\dot x^k
=g_{ij}(\nabla_{\dot x}\dot x)^j.
$$
等号可由 Christoffel 符号公式验证，$\dot x^j\dot x^k$ 的对称性把度量一阶导数合并成联络项。$pA(v)$ 对 Euler–Lagrange 左侧的贡献为 $p(\partial_j A_i-\partial_i A_j)\dot x^j=-pF_{ij}\dot x^j$。常数项对该方程无贡献。将两项相加等于零，便得对 $w=\partial_{x^i}$ 的公式，也因此对任意 $w$ 成立。反过来，恢复角速度使 $\dot p=0$，且投影式给出全部底变量方程，于是满足完整的测地线方程。取 $w=\dot x$，$F(\dot x,\dot x)=0$，而 $\tfrac12\frac{d}{dt}g(\dot x,\dot x)=g(\dot x,\nabla_{\dot x}\dot x)$，故底空间速度的模不变。$\square$

当 $p=0$，底空间曲线也是测地线，总空间曲线正是它的水平提升。若底空间投影以周期 $T$ 返回原位置及原速度，重建的总空间曲线也是周期 $T$ 的条件为
$$
\frac{pT}{a^2}-\oint_x A\ \in\ 2\pi\mathbb Z.
$$
这里积分沿一个周期取值。等式来自直接积分角速度，圆动量固定也保证返回时角速度匹配。

## 2.3 平面圆周与变半径的反例

取平面的欧氏度量与 $A=B x\,dy$。令 $b=pB$。此时投影满足 $\ddot x=b\dot y$、$\ddot y=-b\dot x$。从原点出发并取初速度 $(v_0,0)$、$v_0>0$，若 $b\ne0$，可逐项求导核对
$$
x(t)=\frac{v_0}{b}\sin(bt),\qquad
y(t)=\frac{v_0}{b}(\cos(bt)-1).
$$
投影的半径为 $v_0/|b|$，旋转方向随 $b$ 的符号翻转。若 $b=0$，原方程直接给出直线 $(v_0t,0)$。这样就能在同一个底空间中用初始圆动量来改变轨迹的曲率。

定理中圆半径固定的条件影响投影方程。看底空间是半直线 $r>0$、$A=0$ 的变半径度量 $dr^2+r^2d\theta^2$。它就是平面的极坐标度量。此时 $p=r^2\dot\theta$ 依然守恒，但 $r$ 的 Euler–Lagrange 方程给出
$$
\ddot r=r\dot\theta^2=\frac{p^2}{r^3}.
$$
$F$ 为零而 $p\ne0$ 时径向投影加速。相同的结论可由 $L_p=\dot r^2/2-p^2/(2r^2)$ 求得，原来固定半径时的常数项现在随底空间坐标变化。常半径的公式适用于前面定义的模型。

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 在 $M=\mathbb R$ 上取 $g=dx^2$、$A=2\,dx$、$a=3$，令 $x(0)=0$、$\dot x(0)=1$、$\theta(0)=0$、$p=6$。求 $x(t)$、$\theta(t)\bmod 2\pi$、总空间速度的平方。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 在平面模型中取 $B=2$、$p=-1$、$v_0=3$。求投影圆心、半径和最短正周期，并根据初始加速度判断开始向哪一侧弯曲。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 在单位圆底空间上取 $A=\tfrac13\,dx$、$a=1$，底空间以 $\dot x=1$ 沿正向运动。从 $x(0)=0,\theta(0)=0$ 出发，取 $p=0$。求总空间轨道的最短正周期，并解释只走一个底空间周期时角坐标为何没有复位。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 在定理 2.1 的模型中，让底空间固定在 $x_0$。对任意 $p$ 写出总空间轨道，并说明总空间速度的模及其是否有最短正周期。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 对本章的极坐标变半径模型，取 $p\ne0$、$r(0)=r_0>0$、$\dot r(0)=0$。用能量守恒证明 $r(t)^2=r_0^2+(p^2/r_0^2)t^2$，并用该式核对径向方程在 $t=0$ 的加速度。

</div>

[本章习题解答](SOLUTIONS.md#第二章)
