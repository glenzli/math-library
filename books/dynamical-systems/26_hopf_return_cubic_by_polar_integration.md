# 第二十六章　二次项虽然转一圈抵消，也会改写 Hopf 判据

平面 Hopf 分岔由一圈返回映射的三次项判定，而原微分方程中的三次项并非唯一来源。二次项对径向的平均效应为零，却能在某些角度加快转动、在另一些角度减慢转动，改变每个方向留给半径的时间。本章不先把方程变成正规形，直接在临界参数沿角度积分，算出径向三次项及这种二次耦合各贡献多少。

## 26.1　先做角速度除法，再做一圈积分

在临界参数 $\mu=0$，沿用上一章的线性坐标，令 $F_2,F_3,G_2,G_3$ 为非线性部分的二、三次齐次项：
$$
\begin{aligned}
\dot x&=-\omega y+F_2(x,y)+F_3(x,y)+O(r^4),\\
\dot y&=\phantom{-}\omega x+G_2(x,y)+G_3(x,y)+O(r^4),
\end{aligned}
\qquad \omega=\omega(0)>0,\quad r=(x^2+y^2)^{1/2}.
$$
记 $c=\cos\theta$、$s=\sin\theta$，在单位方向上定义
$$
A_j(\theta)=c F_j(c,s)+s G_j(c,s),\qquad
B_j(\theta)=c G_j(c,s)-s F_j(c,s)\quad (j=2,3).
$$
它们分别是沿径向与沿单位切向的分量。因为 $\dot\theta$ 是切向速度再除以 $r$，所以
$$
\dot r=r^2A_2+r^3A_3+O(r^4),\qquad
\dot\theta=\omega+rB_2+r^2B_3+O(r^3).
$$
在 $\omega>0$ 下作除法，得到角方程
$$
\frac{\mathrm dr}{\mathrm d\theta}=r^2U(\theta)+r^3W(\theta)+O(r^4),\qquad
U=\frac{A_2}{\omega},\quad
W=\frac{A_3}{\omega}-\frac{A_2B_2}{\omega^2}.
\tag{26.1}
$$

**定理 26.1（临界的一圈三次项）。** 若 $P_0(r)=r+b r^3+O(r^4)$，则
$$
b=\frac1\omega\int_0^{2\pi}A_3(\theta)\,\mathrm d\theta
 -\frac1{\omega^2}\int_0^{2\pi}A_2(\theta)B_2(\theta)\,\mathrm d\theta .
\tag{26.2}
$$

**证明。** 记初值为 $\rho$，按初值光滑性展开
$$
r(\theta;\rho)=\rho+u(\theta)\rho^2+v(\theta)\rho^3+O(\rho^4),
\qquad u(0)=v(0)=0 .
$$
由式 (26.1) 比较次数，$u'=U$、$v'=2Uu+W$。二次齐次项在 $(c,s)\mapsto(-c,-s)$ 下不变，而径向投影多乘一个 $c$ 或 $s$，故 $A_2(\theta+\pi)=-A_2(\theta)$，于是 $u(2\pi)=0$。再用 $2Uu=(u^2)'$，得到 $v(2\pi)=\int_0^{2\pi}W$，恰为式 (26.2)。$\square$

这里不能把 $\int A_2=0$ 误用成「二次项没有贡献」；$A_2$ 和 $B_2$ 都在半圈换号，它们的乘积并不换号。反过来，纯切向的三次项只进入 $B_3$，它在本次数上的除法不会改写径向三次项。

## 26.2　把角度积分写回笛卡尔偏导数

记 $F=F_2+F_3+O(r^4)$、$G=G_2+G_3+O(r^4)$，下列偏导均在原点取值。用临界一圈时间 $2\pi/\omega$ 归一化，设 $\ell=\omega b/(2\pi)$。由式 (26.2) 可得
$$
\begin{aligned}
\ell={}&\frac{F_{xxx}+F_{xyy}+G_{xxy}+G_{yyy}}{16}\\
&+\frac{F_{xy}(F_{xx}+F_{yy})-G_{xy}(G_{xx}+G_{yy})-F_{xx}G_{xx}+F_{yy}G_{yy}}
{16\omega}.
\end{aligned}
\tag{26.3}
$$
为核对常数，记 $\langle h\rangle=(2\pi)^{-1}\int_0^{2\pi}h$。只要一个三角因子的指数为奇数，该单项式的全圈平均就为零，$\langle c^4\rangle=\langle s^4\rangle=3/8$，$\langle c^2s^2\rangle=1/8$；把三次 Taylor 系数代入 $\langle A_3\rangle$ 得第一行。二次部分利用
$$
A_2B_2=(c^2-s^2)F_2(c,s)G_2(c,s)+cs\bigl(G_2(c,s)^2-F_2(c,s)^2\bigr).
$$
其中 $\langle c^6\rangle=\langle s^6\rangle=5/16$、$\langle c^4s^2\rangle=\langle c^2s^4\rangle=1/16$。第一项只剩 $F_{xx}G_{xx}/16-F_{yy}G_{yy}/16$，第二项给 $[G_{xy}(G_{xx}+G_{yy})-F_{xy}(F_{xx}+F_{yy})]/16$。代回 $\ell=\langle A_3\rangle-\langle A_2B_2\rangle/\omega$，便是第二行。

这些角矩可由 $c^2+s^2=1$ 与 $\int_0^{2\pi}c^{2k}\,\mathrm d\theta=\frac{2k-1}{2k}\int_0^{2\pi}c^{2k-2}\,\mathrm d\theta$ 递推；递推来自分部积分。本节的 $\ell$ 是按我们选的截面坐标和时间归一化定义的。其他教材的第一 Lyapunov 系数可以相差正因子；比较时应先核对坐标和归一化，而非只比数值。参见 [Kuznetsov 的平面系数公式及说明](https://www.scholarpedia.org/article/Andronov-Hopf_bifurcation)。

## 26.3　全靠二次项也能决定分岔方向

在 $\dot x=\mu x-\omega y+p x^2$、$\dot y=\omega x+\mu y+q x^2$ 中，没有三次项，但式 (26.3) 仍给 $\ell=-pq/(4\omega)$，所以 $b=-\pi pq/(2\omega^2)$。只要 $pq\ne0$，上一章的非退化条件就满足。也可以不走偏导公式：$A_2B_2$ 的平均只剩 $pq\left(\langle c^6\rangle-\langle s^2 c^4\rangle\right)=pq/4$，方向判断相同。

最后检查截面坐标。若换成 $\sigma=\phi(r)=h r+O(r^2)$，其中 $h>0$，则新返回映射是 $\phi\circ P_0\circ\phi^{-1}$。在原坐标，
$$
\phi(P_0(r))-\phi(r)=h\,b r^3+O(r^4),
$$
而 $r=\sigma/h+O(\sigma^2)$，故新三次项为 $b/h^2$。两种坐标的临界线性系数都为一，无须先猜测高阶项的变化。非退化性与三次项符号不会受这类重标定影响。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 在临界参数下若 $F_2=G_2=0$、$F_3=p x^3$、$G_3=q y^3$，从角度积分算出 $b$，并用偏导式复核。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 对第 26.3 节的二次例子取 $\omega=2,p=2,q=-1$，求 $b$。把 $\mu$ 作为参数，判定小周期轨道在哪一侧、是否稳定，以及截面半径的首项。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 将一个纯切向项 $(-\eta y,\eta x)(x^2+y^2)$ 或一个纯径向项 $\gamma(x,y)(x^2+y^2)$ 加到任一临界方程上，说明它们对 $b$ 的影响各是什么。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 若临界返回映射为 $P_0(r)=r+3r^3+O(r^4)$，用 $\sigma=2r+r^2$ 作截面坐标，直接算出新三次项，并说明为何不会出现二次项。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 另一截面从角 $\theta_0$ 开始取一圈，而不是从零开始。用式 (26.1) 与初值展开证明：在同一极径尺度下，临界返回映射的三次项不随 $\theta_0$ 改变。

</div>
