# 第十四章　中间轴为什么不稳：看清离散步的迹

沿主轴的角动量不会转动；稍微推离主轴，偏差可能有界振荡，也可能指数放大。上一章的分裂即使一步不漏地保持球面和辛面积，也不自动给出正确的稳定性。本章在第三轴的正向定点上算出一个二阶矩阵，既解释真正的中间轴不稳定，也找出过大步长凭空制造的不稳定。

## 14.1 连续与离散的切向方程

仍用 $a=\alpha-\gamma,\ b=\beta-\gamma$，写 $m_*=\rho e_3$。用 $u=m_1,v=m_2$ 在该点附近作坐标。由于 $m_3=\sqrt{\rho^2-u^2-v^2}$，在零处 $m_3$ 的一阶变化为零。$A$ 的两个切向分量是 $(0,aum_3)$；$B$ 的是 $(-bvm_3,0)$。故连续方程在定点上线性化为
$$
\binom{\dot u}{\dot v}=
\begin{pmatrix}0&-b\rho\\ a\rho&0\end{pmatrix}\binom{u}{v}.
$$
当 $ab>0$，这是有界的振荡，频率为 $\varpi=\rho\sqrt{ab}$；当 $ab<0$，指数率为 $\nu=\rho\sqrt{-ab}$，有一条增长方向。这两种情况分别对应第三个逆惯量大于或小于另两个、以及第三个逆惯量夹在另两个中间。

两个子流都固定 $m_*$，其导数分别是上述两场的常系数剪切的时间流。取 $h>0$，写 $x=ha\rho,y=hb\rho,\sigma=xy$。从右边起乘，得到
$$
M_h=DS_h(m_*)=
\begin{pmatrix}1&0\\x/2&1\end{pmatrix}
\begin{pmatrix}1&-y\\0&1\end{pmatrix}
\begin{pmatrix}1&0\\x/2&1\end{pmatrix}
=\begin{pmatrix}1-\sigma/2&-y\\ x(1-\sigma/4)&1-\sigma/2\end{pmatrix}.
$$
这是切向量每步的更新，不是对整条非线性轨道的代替。

## 14.2 用迹分开四种情形

**定理 14.1（切向线性稳定性）。** 当 $0<\sigma<4$ 时 $M_h$ 的幂有界；$\sigma<0$ 或 $\sigma>4$ 时存在绝对值大于一的实特征值；$\sigma=4$ 时通常的模长一判据不够，此处确实出现非平凡的 Jordan 块。当 $\sigma=0$，矩阵为恒等或非平凡剪切。

**证明。** 三个因子的行列式均为一，迹为 $2-\sigma$。特征多项式为 $\lambda^2-(2-\sigma)\lambda+1$。若 $0<\sigma<4$，两根不同且互为共轭，乘积为一，故可在复数上对角化而且每个根模长均为一。若 $\sigma<0$ 或 $\sigma>4$，根为不同的实数且乘积为一，绝对值不可能都小于等于一。若 $\sigma=4$，$x,y$ 都不为零，矩阵为 $\bigl(\begin{smallmatrix}-1&-y\\0&-1\end{smallmatrix}\bigr)$，其幂中有线性增长的项。若 $\sigma=0$，$x$ 或 $y$ 为零，由矩阵式便见恒等或剪切。

于是固有的中间轴不稳定对任意正步长都存在。稳定主轴则要求 $h\varpi<2$；超过此阈值，数值法在线性层面制造了连续系统没有的指数增长。因此辛性不是步长可以任意扩大的理由。

## 14.3 稳定不等于振荡的节拍正确

当 $0<h\varpi<2$ 时，取特征角 $0<\theta<\pi$，由迹得 $\cos\theta=1-h^2\varpi^2/2$，即
$$
\frac{\theta}{h}=\frac{2}{h}\arcsin(h\varpi/2)
=\varpi+\frac{h^2\varpi^3}{24}+O(h^4).
$$
中间轴则有正实谱半径 $e^{h\nu_h}$；由 $\cosh(h\nu_h)=1+h^2\nu^2/2$，得到
$$
\nu_h=\frac{2}{h}\operatorname{arsinh}(h\nu/2)
=\nu-\frac{h^2\nu^3}{24}+O(h^4).
$$
两式分别来自 $\arcsin z=z+z^3/6+O(z^5)$ 与 $\operatorname{arsinh}z=z-z^3/6+O(z^5)$。真振荡稍被加快，真增长稍被减慢；这与是否出现不稳定是不同的问题。

## 习题

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 令 $a=1,b=4,\rho=1,h=1/2$。算出 $M_h$ 和其特征角；比较每单位时间的离散频率与真实频率。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 若 $\sigma=4$ 且初始切向量为 $(0,1)$，求第 $k$ 步的切向量。为什么不能说「所有谱都在单位圆上，所以稳定」？

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 令 $a=2,b=-1/2,\rho=1,h=1$。分别求精确连续线性流一步、分裂一步的谱半径。分裂有没有把不稳定轴改成稳定轴？

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 当 $0<\sigma<4$，证明 $J_h(u,v)=\tfrac12|a|(1-\sigma/4)u^2+\tfrac12|b|v^2$ 是 $M_h$ 的正定不变量。随着步长趋近稳定边界，哪个方向的控制会退化？

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 将分裂次序换成 $B_{h/2}\circ A_h\circ B_{h/2}$。比较两个切向矩阵的谱，并求新次序对应的正定不变量。

</div>

[本章习题解答](SOLUTIONS.md#第十四章)
