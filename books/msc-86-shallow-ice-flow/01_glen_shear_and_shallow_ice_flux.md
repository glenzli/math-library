# 第一章　Glen 剪切律与浅冰通量

沿着冰的表面向下走，某一截面的上层冰可以移动得比下层快。若床面固定且无滑移，床面处速度取零。另一个条件来自上表面，自由表面的剪应力为零。要知道穿过该截面的冰量，就要由这两个条件依次求出剪应力、水平速度，再把速度沿厚度积分。

本章在无量纲浅冰方程中完成这一推导。坡度取自自由表面。即使冰厚沿流线不变，倾斜的床仍可使表面有坡度，从而驱动非零通量。

## 1.1 流线、床和表面上的条件

令 $x$ 为沿流线的水平坐标，$z$ 竖直向上。固定床面为 $z=b(x)$，自由表面为 $z=s(x,t)$，冰厚为 $H=s-b>0$。记 $u,w$ 为水平、竖直速度。浅冰近似保留竖向静压和主导的竖向剪切平衡。把常密度与重力因子吸收进无量纲量后，采用
$$
p=s-z,\qquad \partial_z\tau=\partial_x p=\partial_x s ,
$$
其中 $\tau$ 为水平–竖直剪应力，$\partial_x p$ 在固定 $z$ 下求导。自由表面取 $\tau(x,s,t)=0$，床面取 $u(x,b,t)=0$。这些是本册的浅冰方程和边界条件。

采用 Glen 幂律在单一剪切方向上的形式
$$
\partial_z u=A\,g_n(\tau),\qquad
g_n(y)=\operatorname{sgn}(y)|y|^n,\qquad g_n(0)=0 ,
$$
其中 $n\ge1$、$A>0$ 恒定。以 $\partial_z u$ 写律时的常数因子已计入 $A$。定义单位横向宽度的水平通量 $q=\int_b^s u\,dz$，并记 $K=A/(n+2)$。

## 1.2 剪应力、速度与通量

**命题 1.1（无滑移浅冰通量）。** 在有正冰厚的截面上，
$$
\begin{aligned}
\tau(z)&=-(s-z)s_x,\\
u(z)&=-\frac{A}{n+1}\,g_n(s_x)
      \bigl(H^{n+1}-(s-z)^{n+1}\bigr),\\
q&=-K H^{n+2}g_n(s_x).
\end{aligned}
$$
因此当表面坡度非零时，通量指向自由表面下降的方向。

**证明。** 竖向积分剪切平衡并用 $\tau(s)=0$，得 $\tau(z)=(z-s)s_x$。因 $s-z\ge0$，$g_n(\tau)=-(s-z)^n g_n(s_x)$。将它代入剪切律，从床面积到 $z$，用 $u(b)=0$ 即得速度。再积分，
$$
\begin{aligned}
q&=-\frac{A}{n+1}g_n(s_x)
  \left(H^{n+2}-\int_b^s(s-z)^{n+1}dz\right)\\
 &=-\frac{A}{n+1}g_n(s_x)
  \left(H^{n+2}-\frac{H^{n+2}}{n+2}\right)
 =-\frac{A}{n+2}H^{n+2}g_n(s_x).
\end{aligned}
$$
$g_n$ 为奇函数且保持非零参数的符号，故得方向结论。$\square$

例如在一个截面取 $n=3$、$A=5$、$H=2$、$s_x=-1/4$。有 $g_n(s_x)=-1/64$，因此
$$
u(z)=\frac5{256}\bigl(16-(s-z)^4\bigr),\qquad
u(s)=5/16,\qquad q=1/2.
$$
平均速度为 $q/H=1/4$，小于表面速度。如果 $\partial_x H=0$ 而 $b_x<0$，$s_x=b_x$ 仍然为负，通量仍然向 $x$ 增大的方向。这说明只用厚度的梯度会遗漏床坡所造成的表面倾斜。

## 1.3 从速度收支到厚度方程

取不可压缩条件 $u_x+w_z=0$。固定且不透底的床面上，$w(b)=u(b)b_x$，无滑移时两者均为零。设 $a(x,t)$ 为表面净积累率，正值计入冰厚、负值计为消融。这里 $a$ 用与厚度时间变化相同的无量纲单位，表面运动学条件写作
$$
s_t+u(s)s_x-w(s)=a .
$$
对通量求导并使用不可压缩条件，
$$
q_x=\int_b^s u_x\,dz+u(s)s_x-u(b)b_x
    =-w(s)+w(b)+u(s)s_x-u(b)b_x
    =u(s)s_x-w(s).
$$
于是 $H_t=s_t$ 给
$$
H_t+q_x=a .
$$
在固定区间 $[x_1,x_2]$ 上积分，冰的截面积变化率等于 $\int_{x_1}^{x_2}a\,dx-[q(x_2)-q(x_1)]$。因此稳态可以直接从局部源率积分得到通量。第二章在平坦床上进一步消去通量以求厚度剖面。

## 练习

<div data-mb-exercise="shallow-ice-linear-shear-column">

**练习 1.1.** 在一个截面取 $n=1$、$A=3$、$H=3$、$s_x=-1$。求剪应力、水平速度、表面速度及通量，并分别以直接积分和命题 1.1 的通量公式核对。

</div>

<div data-mb-exercise="shallow-ice-inclined-bed-constant-thickness">

**练习 1.2.** 令 $b=-x/2$、$H=2$、$n=3$、$K=1$。求真实自由表面坡度和通量。如果把 $s_x$ 换成 $H_x$，所得通量是多少？

</div>

<div data-mb-exercise="shallow-ice-additive-basal-velocity">

**练习 1.3.** 在相同剪应力与幂律下，只把速度的床面边界值改成给定的 $u(b)=u_b$。证明新通量相对于无滑移通量增量为 $Hu_b$。沿用第 1.2 节的合成截面数据，取 $u_b=2$ 后求新通量。

</div>

<div data-mb-exercise="shallow-ice-surface-to-average-speed">

**练习 1.4.** 在 $s_x\ne0$ 的截面，用分数高度 $y=(z-b)/H$ 写出 $u(z)/u(s)$。由此推导平均速度与表面速度之比，再比较 $n=1$ 和 $n=3$。

</div>

<div data-mb-exercise="shallow-ice-kinematic-mass-balance">

**练习 1.5.** 只检查运动学收支。在平床上取 $u=xz$、$w=-z^2/2$，某一时刻自由表面空间恒高为 $s=2$，且 $s_t=1$。验证不可压缩条件与床面条件，分别用表面运动学方程和厚度方程求该时刻的 $a$。

</div>
