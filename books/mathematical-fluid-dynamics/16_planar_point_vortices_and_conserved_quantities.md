# 第十六章　把一团涡量缩成一个点以后，它会怎样移动

两团涡的旋转方向相同，常会彼此绕行；把其中一团的旋转方向反过来，它们却可能并排移动。有限个二维点涡把这个对比缩到可以逐步求解的一阶方程。这里从周期平面切换到整个平面，并先把点涡当作单独的理想模型；下一章再用有面积的涡团检查这种理想化到底保证了什么。

## 16.1　别的涡诱发速度，自己的点奇性不放进方程

在 $\mathbb R^2$ 中记 $J(x_1,x_2)=(-x_2,x_1)$。平面 Biot–Savart 核为
$$
K(x)=\frac{Jx}{2\pi |x|^2},\qquad x\ne0.
$$
它在绕原点逆时针的一圈上有单位环量，且 $K(-x)=-K(x)$。设 $n$ 个位置 $z_i$ 彼此不同、涡强 $\Gamma_i\ne0$ 为定值，点涡方程规定
$$
\dot z_i=\sum_{j\ne i}\Gamma_j K(z_i-z_j),\qquad 1\le i\le n.
\tag{16.1}
$$
把自身那一项去掉是模型的定义，不是把 $K(0)$ 设成了某个有限速度。离开碰撞集合，右端光滑，故标准常微分方程定理给出唯一的局部轨道。

**命题 16.1（能量式与两个矩）。** 在所有位置仍不同的时段，
$$
 H=-\frac1{2\pi}\sum_{i<j}\Gamma_i\Gamma_j\log |z_i-z_j|,\qquad
 P=\sum_i\Gamma_i z_i,\qquad M=\sum_i\Gamma_i|z_i|^2
$$
都保持不变。若 $\sum_i\Gamma_i\ne0$，环量加权中心 $P/\sum_i\Gamma_i$ 因而也不动。

**证明。** 对 $H$ 关于 $z_i$ 求梯度，有 $\dot z_i=-J\nabla_{z_i}H/\Gamma_i$；所以 $\dot H=0$，因为任意 $v$ 都有 $v\cdot Jv=0$。对 $\dot P$，有序的 $i,j$ 项和 $j,i$ 项抵消。对 $\dot M$，把这两项合并后的贡献为
$$
 2\Gamma_i\Gamma_j (z_i-z_j)\cdot K(z_i-z_j)=0.
$$
求和完成证明。在坐标 $z_i=(x_i,y_i)$ 里，若写 $\Omega=\sum_i\Gamma_i\,dx_i\wedge dy_i$，这个哈密顿符号的约定是 $\iota_{\dot z}\Omega=dH$。

## 16.2　两个点涡已经分出旋转与平移

令 $d=z_1-z_2$，由核的反对称性，
$$
 \dot d=(\Gamma_1+\Gamma_2)K(d),\qquad |d(t)|=|d(0)|=r.
\tag{16.2}
$$
因为 $\dot d$ 垂直于 $d$，分离距离不变。若总涡强 $\Gamma=\Gamma_1+\Gamma_2$ 不为零，$d$ 以角速度 $\Gamma/(2\pi r^2)$ 旋转，两点的位置为
$$
 z_1=P/\Gamma+\frac{\Gamma_2}{\Gamma}d,\qquad
 z_2=P/\Gamma-\frac{\Gamma_1}{\Gamma}d.
$$
如果两强度异号而大小不同，两点仍按同一个角速度转，但加权中心可以落在两点之外。若 $\Gamma_2=-\Gamma_1$，相对位置不动，两个点均以 $-\Gamma_1 K(d)$ 的速度直线平移；此时不能用 $P/\Gamma$ 来描述中心。这也是为什么只看每个涡强的绝对值，会遗漏这两种完全不同的运动。

**定理 16.2（同号点涡不会碰撞）。** 若 $\Gamma_i$ 全同号，任意互异初始位置的解在全实时间存在且始终互异。

**证明。** 单个点涡固定不动。对至少两个点，设 $\sigma$ 是共同符号。由守恒的 $\sigma M=\sum_i|\Gamma_i||z_i|^2$，可先把所有位置限制在某个固定闭球中。取 $D\ge1$ 为球中任意两点距离的上界。记 $\beta_{ij}=\Gamma_i\Gamma_j>0$ 和 $B=-2\pi H$，则对任一对 $i,j$，
$$
 \beta_{ij}\log |z_i-z_j|
 =B-\sum_{\substack{k<\ell\\(k,\ell)\ne(i,j)}}\beta_{k\ell}\log |z_k-z_\ell|
 \ge B-\sum_{\substack{k<\ell\\(k,\ell)\ne(i,j)}}\beta_{k\ell}\log D .
$$
右边是固定实数，故每一对距离都保有严格正的下界，轨道被限制在非碰撞开集的一个紧子集中。局部存在定理便可向两端延拓，不能有有限终止时刻。混合符号时，照搬证明不成立：带符号的 $M$ 不再控制所有位置，而对数项也不再同号。

## 16.3　在测试函数上看见两两抵消

单点位置处的全速度没有定义，但可以先问一个有意义的问题：任意平滑观察函数 $\varphi$ 给环量的读数如何变化？对紧支撑光滑 $\varphi$，记 $\langle\omega,\varphi\rangle=\sum_i\Gamma_i\varphi(z_i)$，则
$$
 \frac{d}{dt}\langle\omega,\varphi\rangle
 =\sum_{i<j}\Gamma_i\Gamma_j K(z_i-z_j)\cdot
       [\nabla\varphi(z_i)-\nabla\varphi(z_j)].
\tag{16.3}
$$
把 (16.1) 代入链式法则，再交换 $i,j$ 即得等式。每一个非对角项中，梯度差有一个 $|z_i-z_j|$ 因子，恰好与核的单次奇性相抵；因此单项绝对值至多为 $|\Gamma_i\Gamma_j|\sup\|D^2\varphi\|/(2\pi)$。这只是有界估计，不意味着在对角线有方向无关的极限。比如若 $\varphi$ 在原点邻域等于 $x_1^2/2$，取 $z_j=0,z_i=r(\cos\theta,\sin\theta)$，去掉涡强后的该乘积是 $-\sin\theta\cos\theta/(2\pi)$。不能用绝对值有界来替代模型中对自身项的约定；下一章只在可积的连续密度上使用相应的双积分。

## 习题

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 取 $\Gamma_1=\Gamma_2=2\pi$，$z_1(0)=(1,0)$、$z_2(0)=(-1,0)$。求两条轨道和同时回到初位的最小正周期。

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 保持习题 16.1 的初位置但改 $\Gamma_2=-2\pi$。求平移方向和速度；说明为何 $P$ 仍有定义，而用它除以总涡强不行。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 三个涡强都为 $1$，初始位置在单位圆的三个等距点。用 $M$ 及距离乘积的守恒，证明任意时刻的任意一对距离至少为 $\sqrt3/2$，不必解出完整轨道。

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 设 $z_i(t)$ 解 (16.1)，在位置放大 $\lambda>0$ 后找一个时间重标使方程仍成立。计算 $H$ 与 $M$ 的变化，并解释为何放大两倍不代表周期也只放大两倍。

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 假设互异的 $C^1$ 曲线 $z_i(t)$ 对任意紧支撑光滑 $\varphi$ 都满足 (16.3)，证明它们满足 (16.1)。提示：固定时刻分别指定每一点处的测试梯度。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
