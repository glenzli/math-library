# 第十章　固定一个动量之后，怎样正确消去速度

一个坐标不显式出现，不等于把它对应的速度解出来、代回原作用量就行。第三章在 Hamilton 形式中固定了平面角动量；第七章用固定动量读出了倾角的有效势。本章回到只知道动能与势能的情形，证明为什么余下的坐标要用**部分 Legendre 变换**。若转角速度与形状变化相耦合，消去转角后，运动还可能多出一项转向力，但这一项本身不做功。

## 10.1 先减去动量乘速度，再代入

取局部构形空间为 $U\times S^1$，其中 $U\subset\mathbb R^d$ 是开集。用 $q\in U$ 记形状位置，$v=\dot q$ 是形状速度；用 $\theta$ 记转角，$w=\dot\theta$ 是它在局部实角坐标中的速度。光滑 Lagrange 函数 $L(q,v,w)$ 与 $\theta$ 无关，因此 Euler–Lagrange 方程的角度分量是
$$
\frac{d}{dt}\partial_w L(q,v,w)=0 .
$$
若在所考察区域内，方程 $\partial_w L(q,v,w)=\mu$ 能用一个光滑分支 $w=W_\mu(q,v)$ 解出，就定义该分支上的 **Routh 函数**
$$
R_\mu(q,v)=L(q,v,W_\mu(q,v))-\mu W_\mu(q,v).
\tag{10.1}
$$
减号来自保留 $q$ 的速度表示，只对 $w$ 作部分 Legendre 变换并取其负。固定的是动量 $\mu$，不是 $w$。

**命题 10.1（固定动量的约化与重建）。** 原 Euler–Lagrange 解若位于上述速度分支、且角动量等于 $\mu$，其形状曲线满足 $R_\mu$ 的 Euler–Lagrange 方程。反过来，形状方程的任一解 $q(t)$，配合
$$
\theta(t)=\theta(t_0)+\int_{t_0}^{t}W_\mu(q(s),\dot q(s))\,ds\pmod {2\pi},
\tag{10.2}
$$
在这一坐标区域内给出原方程的解，重建只差初始角度。

**证明。** 对 $q$ 或 $v$ 求偏导时，$W_\mu$ 的导数在 $R_\mu$ 中一律乘以 $\partial_w L-\mu$，而这个因子在分支上为零。因此 $\partial_q R_\mu=\partial_q L$、$\partial_v R_\mu=\partial_v L$，右侧先对原变量求偏导，再代入 $W_\mu$。沿原曲线，形状方程遂与 $R_\mu$ 的方程一致。反过来，(10.2) 给了经重建的速度 $w=W_\mu$，角度方程成立，因为 $\partial_w L=\mu$ 恒定；形状方程由同一组偏导恒等式成立。若只把 $W_\mu$ 代进 $L$，原本应消失的链式项一般仍在。

## 10.2 角速度耦合留下有效势与转向力

设 $g_q$ 是形状速度上的光滑正定二次型所对应的内积，$I(q)>0$、$V(q)$ 光滑，$A$ 是 $U$ 上的光滑一形式。考虑
$$
L(q,v,w)=\tfrac12g_q(v,v)+\tfrac12 I(q)\bigl(w+A_q(v)\bigr)^2-V(q).
\tag{10.3}
$$
对所有 $q,v,\mu$，有 $W_\mu=\mu/I(q)-A_q(v)$。代入 (10.1) 得
$$
R_\mu(q,v)=\tfrac12g_q(v,v)-V_\mu(q)+\mu A_q(v),
\qquad V_\mu(q)=V(q)+\frac{\mu^2}{2I(q)} .
\tag{10.4}
$$
这里 $V_\mu$ 是有效势，$\mu A_q(v)$ 与速度成一次。将 $g_{ij}$、$A_i$ 分别写为内积和一形式的坐标分量，下式对每个固定的 $i$ 成立，并对重复出现的 $j,k$ 求和：
$$
\frac{d}{dt}(g_{ij}v^j)-\tfrac12(\partial_i g_{jk})v^jv^k
=-\partial_i V_\mu+\mu\sum_j(\partial_i A_j-\partial_j A_i)v^j .
\tag{10.5}
$$
确实，$\partial_{v^i}R_\mu=g_{ij}v^j+\mu A_i$，对时间求导得到附加项 $\mu(\partial_j A_i)v^j$，而 $\partial_i R_\mu$ 的一次项为 $\mu (\partial_i A_j)v^j$，移项即得。以 $F=dA$ 表示括号组成的二形式，附加力与速度的配对是 $\mu F(v,v)=0$；它能改变方向，却不直接做功。具体地，沿解
$$
E_\mu=\partial_vR_\mu\cdot v-R_\mu=\tfrac12g_q(v,v)+V_\mu(q)
$$
为常数，因为其时间导数是 $(\tfrac{d}{dt}\partial_vR_\mu-\partial_qR_\mu)\cdot v=0$。这也正是把 (10.3) 的完整能量限制到固定动量后得到的值。

若在同一区域把角坐标改为 $\theta'=\theta+\chi(q)$，则 $w'=w+d\chi_q(v)$。为表示同一个 $w+A_q(v)$，新的一形式为 $A'=A-d\chi$。从 (10.4) 看，$R_\mu$ 只少掉全时间导数 $\mu\frac{d}{dt}\chi(q(t))$。从 (10.5) 看，$dA'=dA$，故运动方程相同；重建式相应给出 $\theta'(t)=\theta(t)+\chi(q(t))$。这个局部计算是下一章跨坐标约化的起点。更一般的对称群情形可与 [Marsden、Ratiu、Scheurle 的 Routh 约化论文](https://authors.library.caltech.edu/records/s3t5r-gwj49) 对读；本章只处理一个循环坐标。

**例 10.2（没有位置势，也能走圆）。** 取 $q=(x,y)\in\mathbb R^2$、$g=m(dx^2+dy^2)$、$I$ 为正数常量 $I_0$、$V=0$，
$$
A=\tfrac{\kappa}{2}(-y\,dx+x\,dy),\qquad F=\kappa\,dx\wedge dy .
$$
(10.5) 给出 $m\ddot x=\mu\kappa\dot y$、$m\ddot y=-\mu\kappa\dot x$，故 $\dot x+i\dot y$ 等于它的初值乘 $e^{-i\mu\kappa t/m}$（时间零为初始时刻）。若 $\mu\kappa\ne0$ 且初速非零，积分给半径 $m|v(0)|/|\mu\kappa|$ 的匀速圆，$\mu\kappa>0$ 时从 $x$ 正方向朝 $y$ 负方向转。若 $\mu\kappa=0$，则形状速度保持常向量。转角再由 (10.2) 单独重建，并不等于形状圆轨道的极角。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 平面极坐标的质量为 $m>0$、势能为 $kr^2/2$，其中 $r>0$、$k>0$。把极角作为循环坐标。固定 $\mu\ne0$，求有效势、圆轨道半径、重建的角速度与径向小振动角频率。$\mu=0$ 时还有正半径的平衡吗？

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 在平面取 $g$ 为欧氏内积、$I=I_0>0$、$V=0$、$A=0$。改用 $\theta'=\theta+cxy$，其中 $c$ 为常量。求 $A'$ 与两个 Routh 函数之差，算出任一形状直线对应的新角度重建，并解释为什么非零 $A'$ 不会使直线弯曲。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 例 10.2 中取 $m=2,\ I_0=1,\ \mu=3,\ \kappa=2$，初始 $q=(0,0)$、$v=(4,0)$。求 $x(t),y(t)$、形状圆的中心与半径，以及完整能量。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 例 10.2 中若 $\mu\kappa>0$、形状圆半径为 $r_0>0$，求完成一圈形状运动后的重建角位移（模 $2\pi$）。将它分成由时间造成的一项和由围成面积造成的一项。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 取一维形状 $q\in\mathbb R$、$g=dq^2$、$I(q)=e^{2q}$、$A=0$、$V=0$。用正确的 Routh 函数与单纯把 $W_\mu$ 代回 $L$ 两种办法，分别计算 $q$ 的加速度；再用消元之前的 Euler–Lagrange 方程判定哪个符号正确。

</div>
