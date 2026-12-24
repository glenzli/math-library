# 第二十章　同宿分离有多少，先沿旧轨道记一笔能量账

前面用平均方程或慢变量描述长时间运动。这里的快慢不来自时间参数变换，而来自两条流形只分开了一点点：原来能绕一圈回到鞍点的分界轨道，受小周期扰动后，稳定支与不稳定支可能错开，也可能横着相交。要判断是哪一种，不必先把两条新曲线全部积分出来；可先沿未扰动轨道算一个随相位变化的能量积分。

## 20.1 在同一个截面上，比较两支的能量

取平面 Hamiltonian 方程及小的时间周期扰动
$$
\dot z=J\nabla H(z)+\varepsilon g(z,t),\qquad
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad g(z,t+T)=g(z,t).
\tag{20.1}
$$
设 $H$ 为 $C^4$、$g$ 为 $C^3$，并假定未扰动系统有双曲鞍点 $p$，以及一条非平凡轨道 $z_h(t)$，当 $t$ 趋正、负无穷时都指数趋于 $p$。这称为同宿轨道。选 $z_0=z_h(0)$；向量场在 $z_0$ 不为零。取通过 $z_0$、方向为 $\nabla H(z_0)$ 的短线段 $\ell$，它横截未扰动轨道，且 $H$ 在该线段上可作局部坐标。

**外部输入。** 本章使用双曲不动点的稳定、不稳定流形定理（含光滑参数依赖与局部指数跟踪）。对长度为 $T$ 的时映射，鞍点的两个乘子在 $\varepsilon=0$ 分居单位圆内外，均不是一；由隐函数定理，$p$ 继续成时间周期鞍解 $p_\varepsilon(t)$。将时间相位加入状态后，原鞍点成为一条周期轨道。取相位 $s$ 的扰动 $g(z,t+s)$，稳定、不稳定支在附近分别与 $\ell$ 交于 $z^s_\varepsilon(s)$ 和 $z^u_\varepsilon(s)$。这些交点在 $(s,\varepsilon)$ 上至少 $C^2$：先在 $z_h(t)$ 的两端选局部流形片，再用有限时间流输运到横截面，用横截性求交。这里只跟踪由给定同宿段继续出来的两支，不假定远处的其他回返有同样的几何。

在能量坐标上记间距为
$$
D(s,\varepsilon)=H(z^u_\varepsilon(s))-H(z^s_\varepsilon(s)).
$$
由于 $H$ 在 $\ell$ 上是局部坐标，间距为零当且仅当两点在该截面上重合。

## 20.2 把整条轨道压成一个一阶积分

定义 $F(z,t)=\nabla H(z)\cdot g(z,t)$，并令
$$
M(s)=\int_{-\infty}^{\infty} F(z_h(t),t+s)\,dt .
\tag{20.2}
$$
因为 $\nabla H(p)=0$，$F$ 沿两端按指数衰减，积分绝对收敛。它是这条同宿轨道的 Melnikov 函数。

**定理 20.1（一阶分离与简单零点）。** $D(s,0)=0$、$\partial_\varepsilon D(s,0)=M(s)$。若 $M(s_0)=0$ 且 $M'(s_0)\ne0$，则对充分小的非零 $\varepsilon$，相位 $s_0$ 附近存在横截的同宿交点。若在一段紧相位区间上 $|M|$ 有正下界，则在该区间，两条被继续的支不相交（当 $|\varepsilon|$ 充分小时）。

**证明。** 顺着两支分别延拓经过 $\ell$ 的轨道到相应的无穷时间端，记为 $z^u(t),z^s(t)$。方程（20.1）给 $dH(z)/dt=\varepsilon F(z,t+s)$。用与它们相位相同的周期鞍轨道 $p_\varepsilon(t+s)$ 作减法。两端的能量差都趋零，故有精确恒等式
$$
\begin{aligned}
D(s,\varepsilon)/\varepsilon
={}&\int_{-\infty}^0 [F(z^u(t),t+s)-F(p_\varepsilon(t+s),t+s)]\,dt\\
 &+\int_0^\infty [F(z^s(t),t+s)-F(p_\varepsilon(t+s),t+s)]\,dt .
\end{aligned}
\tag{20.3}
$$
指数跟踪给两积分尾部一致的可积上界；有限时间内，参数趋零时两支趋回 $z_h(t)$。因此控制收敛允许令 $\varepsilon\to0$，且周期鞍项趋于 $F(p,t+s)=0$，得到 $\partial_\varepsilon D(s,0)=M(s)$。减去相位一致的周期鞍轨道很重要：有扰动时不应假定 $F(p_\varepsilon(t+s),t+s)$ 本身在时间无穷远衰减。

由于 $D$ 至少 $C^2$ 且在 $\varepsilon=0$ 恒零，$D/\varepsilon=\int_0^1\partial_\varepsilon D(s,v\varepsilon)\,dv$ 延拓为 $C^1$ 函数。若 $M$ 有简单根，由隐函数定理得到连续的相位根，并且 $\partial_sD$ 在小非零 $\varepsilon$ 时不为零。扩展相位空间里，稳定与不稳定面切过 $\ell\times(\mathbb R/T\mathbb Z)$ 的两条曲线，在同一 $(H,s)$ 平面上斜率不同，故横截。流沿着共同的时间方向把该交点带到固定相位的时映射截面，保持横截同宿相交。若 $|M|$ 有正下界，紧区间上的一致收敛使 $D/\varepsilon$ 不会为零。若 $M$ 有重根或恒零，本计算不能替代对更高阶分离的检查。

## 习题

<div data-mb-exercise="ch20-ex01">

**习题 20.1。** 核对为什么任意非平凡同宿轨道上的有限时间点都满足 $\nabla H(z_h(t))\ne0$，并证明选择 $\ell$ 的方向为 $\nabla H(z_0)$ 确实既横截轨道又使 $H$ 成为局部坐标。

</div>

<div data-mb-exercise="ch20-ex02">

**习题 20.2。** 对 $H(x,y)=y^2/2+V(x)$，令 $g=(0,-\gamma y)$，$\gamma>0$。求 $M(s)$ 的符号，解释它排除了什么相交（不把局部结论夸大到其他分支）。

</div>

<div data-mb-exercise="ch20-ex03">

**习题 20.3。** 若扰动仍是自治 Hamiltonian 向量场 $g=J\nabla K(z)$，证明 $M(s)$ 恒零。该结论本身是否宣告有横截同宿相交？

</div>

<div data-mb-exercise="ch20-ex04">

**习题 20.4。** 对力学 Hamiltonian，假定 $p=(0,0)$、$x_h$ 为偶函数、$y_h=\dot x_h$ 为奇函数。若 $g=(0,A\cos\omega t)$，把 $M(s)$ 化为关于 $\sin(\omega s)$ 和 $x_h$ 的一个余弦积分。

</div>

<div data-mb-exercise="ch20-ex05">

**习题 20.5。** 把未扰动轨道重标为 $\widetilde z_h(t)=z_h(t+\tau)$。求相应 $\widetilde M(s)$ 与原 $M$ 的关系，并说明简单零点是否依赖这次计时起点的选择。

</div>

[本章习题解答](SOLUTIONS.md#第二十章)
