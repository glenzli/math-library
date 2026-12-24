# 第三十五章　一族接触环面缩到中心时，Reeb 场如何穿过坐标奇点

环面上的直线流不难求，但把内层环面往中心缩以后，两个圆周方向里只剩下一个：极角方向在那里消失了。照抄环面上的行列式会把中心误判成接触退化点。本章先把极坐标写回直角坐标，再从同一片邻域读出核心闭轨道的周期、返回旋转以及一张特殊的子午盘。核心上的速度看起来只是沿圆周平移，可把靠近核心的两条轨道放在一起比较，仍能看见它们每绕一圈时在横向转过的角度。

## 35.1 先除掉来自极坐标的那个零点

在实体环面 $S^1_L\times D^2_R$ 上，纵向变量 $z$ 的周期是 $L$，盘写成 $(x,y)=(r\cos\theta,r\sin\theta)$。记 $\rho=r^2$，考虑光滑一形式
$$
\alpha=F(\rho)\,dz+G(\rho)(x\,dy-y\,dx)
      =f(r)\,dz+g(r)\,d\theta,
\quad f(r)=F(r^2),\quad g(r)=r^2G(r^2).
$$
第二种写法只用于 $r>0$；第一种写法在轴上也有效。对 $r$ 的导数用小写记号 $f',g'$，对 $\rho$ 的导数用大写记号 $F',G'$。定义
$$
W(r)=f(r)g'(r)-f'(r)g(r),\qquad
D(\rho)=F(G+\rho G')-\rho F'G.
$$
对 $r>0$ 展开楔积得到 $W=2rD$ 及
$$
\alpha\wedge d\alpha=W\,dz\wedge dr\wedge d\theta
                 =2D(\rho)\,dz\wedge dx\wedge dy .
\tag{35.1}
$$
因为最后一式两侧均光滑，中心也成立。换言之，相对于所写定向，正接触条件是 $D(\rho)>0$；在核心处正好是 $F(0)G(0)>0$。仅仅看见 $W(0)=0$ 不能判断有没有退化。相比[没有塌缩方向的环面层](19_toric_contact_forms_and_reeb_periods.md)，这里要用 $W/r$ 量真正的接触体积密度。

## 35.2 核心闭轨道的返回旋转

对 $r>0$，从 $\alpha(R_\alpha)=1$ 和 $\iota_{R_\alpha}d\alpha=0$ 解出
$$
R_\alpha=\frac{g'}{W}\partial_z-\frac{f'}{W}\partial_\theta
        =A(\rho)\partial_z+B(\rho)(-y\partial_x+x\partial_y),
\quad
A=\frac{G+\rho G'}{D},\quad B=-\frac{F'}D .
\tag{35.2}
$$
第一式中没有径向分量：$W\ne0$ 迫使 $f',g'$ 不同时为零，缩并方程由此消掉径向速度。第二式说明它确实穿过了坐标奇点。在轴上是 $A(0)\partial_z=\partial_z/F(0)$，最小正周期为 $L|F(0)|$。

取一片近轴截面 $z=0$。足够近轴时 $A$ 不换符号，半径固定，绕完一次 $z$ 圆的时间为 $L/|A(\rho)|$，盘坐标转过 $LB(\rho)/|A(\rho)|$。于是返回映射在核心的导数是平面旋转，其角度为
$$
\Theta_0=L|F(0)|\,B(0).
\tag{35.3}
$$
虽然极角向量在核心等于零，它在横向的一阶影响并没有消失。不要把核心的纵向周期和横向返回角混为一谈；非零半径环面上是否闭合，还要看 $A/L$ 与 $B/(2\pi)$ 是否成有理比例，允许其中一个为零。

## 35.3 一种接触形式怎样长出过旋盘

取 $f(r)=\cos r$、$g(r)=r\sin r$，并让 $R>\pi$。这符合上述光滑形式，因为 $\cos\sqrt\rho$ 和 $\sin\sqrt\rho/\sqrt\rho$ 在 $\rho=0$ 有光滑延拓。直接求导得到
$$
W(r)=r+\sin r\cos r=\int_0^r2\cos^2 u\,du>0\quad(r>0),\qquad
D(0)=1.
\tag{35.4}
$$
所以半径增长到 $\pi$ 时接触性并没有坏掉。然而取子午盘 $\Delta=\{z=0,\ r\le\pi\}$，盘上的限制是 $r\sin r\,d\theta$。内部 $0<r<\pi$ 时，接触平面与盘面相交的方向沿半径；盘心是这族方向的孤立奇点。在边缘 $r=\pi$ 上，$g(\pi)=0$ 且 $f(\pi)=-1$，接触平面与盘面完全相切。特别地，边界是 Legendrian，接触标架与盘标架一致。这是一种具有径向特征叶的标准过旋盘模型。

这里的盘是用平滑的接触形式造出来的，不是把接触性在某处关掉。下一章将让形式在外边界附近与原模型完全一致，同时保留这样的盘。

## 习题

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 用 $x,y,z$ 直接计算 $\alpha\wedge d\alpha$ 在 $x=y=0$ 的系数；取 $F=G=1$ 比较它与 $W(0)$。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 对 $f(r)=\cos r,\ g(r)=r\sin r$，求核心的最小正周期及横向返回角。若 $L=2\pi$，返回映射的线性部分是什么？

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 仍取上题模型及 $L=2\pi$，比较 $r=\pi/2$ 与 $r=\pi$ 的 Reeb 速度、最短正周期及绕行方向。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 在半径为 $a\le R$ 的实体环面上积分 $\alpha\wedge d\alpha$，分别给出三角函数模型及标准形式 $dz+r^2d\theta$ 的体积。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 对任一正接触形式 $f(r)dz+g(r)d\theta$，若 $r_*>0$ 且 $g(r_*)=0$，证明 $f(r_*)$ 和 $g'(r_*)$ 非零并同号。说明子午盘边缘为何与接触平面相切，并求 $R_\alpha$ 在这一环面上的纵向速度。

</div>

[查看本章题解](SOLUTIONS.md#第三十五章)
