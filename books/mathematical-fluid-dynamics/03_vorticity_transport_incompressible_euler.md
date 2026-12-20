# 第三章　平面不可压 Euler 流的涡量输运

在一片平面流动中，给一小团液体染上颜色，再在一个固定位置放一只探头。眼睛可以跟着染色的液体走，探头却会先后遇见不同的液体。现在要比较的不是速率，而是涡量。设想相邻的两层液体都向右流，但上层比下层快。这种层间的速度差就能产生涡量。如果各层还有共同的向上速度，固定探头就会依次遇到原先处于不同高度的液体，读到的涡量也可能改变。这是同一团液体在途中改变了涡量，还是带着另一涡量的液体来到了探头前？

平面不可压 Euler 方程给出的答案是：质点带着自己的涡量走。推导这个结论时，压力确实可以用取旋度的办法消去，但计算并没有就此结束。速度方程里还有速度搬运速度的项，对它求导会多出几个乘积。算清这些乘积以后，我们再来看另一个问题：每个质点的涡量都不变，一个固定区域里加起来的涡量也一定不变吗？

## 3.1 取旋度时多出来的项

按命题 1.6，在无源、常正密度 $\rho_0>0$ 的模型中，质量守恒等价于 $\nabla\cdot\mathbf u=0$。常密度还让我们可以把物理压力除以 $\rho_0$，直接用所得的量写速度方程。

**定义 3.1（平面不可压 Euler 流与涡量）。** 设 $I$ 是开时间区间，$\Omega\subset\mathbb R^2$ 是开集。空间点记为 $z=(x,y)$，$\nabla$ 只对空间变量求导。设速度 $\mathbf u=(u,v)\in C^2(I\times\Omega;\mathbb R^2)$，除以常密度后的压力 $p:I\times\Omega\to\mathbb R$ 连续，且具有连续的一、二阶空间偏导。在没有体力的情形下，若在 $I\times\Omega$ 的每一点都有
$$
\partial_t\mathbf u+(\mathbf u\cdot\nabla)\mathbf u=-\nabla p,
\qquad \nabla\cdot\mathbf u=0,
\tag{3.1}
$$
就称 $(\mathbf u,p)$ 为平面不可压 Euler 流。其中 $\mathbf u\cdot\nabla=u\partial_x+v\partial_y$，作用于向量时逐分量计算。沿用定义 2.1 和定义 2.6 的符号，二维散度与标量涡量分别写成
$$
\nabla\cdot\mathbf u=u_x+v_y,\qquad \omega=v_x-u_y.
$$
这里涡量的正负按 $x,y$ 的标准顺序确定。

对压力梯度取旋度，两个空间混合偏导会相消。但在 $uv_x$ 这样的项里，导数既可以落到 $v_x$ 上，也可以落到前面的 $u$ 上。后一类项不能因为压力消失了就一并丢掉。

**命题 3.2（局部涡量输运）。** 设 $I$ 为开时间区间，$\Omega\subset\mathbb R^2$ 为开集。若 $\mathbf u=(u,v)\in C^2(I\times\Omega;\mathbb R^2)$，标量压力 $p$ 连续且具有连续的一、二阶空间偏导，并且二者在 $I\times\Omega$ 上满足式（3.1），则 $\omega=v_x-u_y$ 是 $C^1$ 标量场，并在每一点满足
$$
\partial_t\omega+u\partial_x\omega+v\partial_y\omega=0.
$$

**证明。** 将式（3.1）的动量方程写成两个分量：
$$
u_t+uu_x+vu_y=-p_x,\qquad
v_t+uv_x+vv_y=-p_y.
$$
对第二式取 $\partial_x$，减去对第一式取 $\partial_y$ 的结果。速度对时空联合 $C^2$，所以时间项为 $\partial_t(v_x-u_y)=\omega_t$。压力的空间二阶偏导连续，所以压力项 $\partial_y p_x-\partial_x p_y$ 为零。

对剩下的非线性项使用乘积法则，并交换速度的空间混合偏导，得到
$$
\begin{aligned}
&\partial_x(uv_x+vv_y)-\partial_y(uu_x+vu_y)\\
&\quad=u\partial_x(v_x-u_y)+v\partial_y(v_x-u_y)\\
&\qquad\quad+u_xv_x+v_xv_y-u_yu_x-v_yu_y.
\end{aligned}
$$
头两项合起来是 $\mathbf u\cdot\nabla\omega$。后四项中，把含 $u_x$ 的两项配在一起，再把含 $v_y$ 的两项配在一起，正好得到
$$
u_x(v_x-u_y)+v_y(v_x-u_y)=(u_x+v_y)\omega.
$$
因此，仅由动量方程就有
$$
\partial_t\omega+\mathbf u\cdot\nabla\omega
=-(u_x+v_y)\omega.
\tag{3.2}
$$
现在才用不可压条件：$u_x+v_y=0$，所以右端为零。这并不要求 $u_x$、$v_y$ 分别为零。整个计算只用到各点邻域内的方程与导数，不需要边界条件，也不必先求出流函数。

## 3.2 跟着质点求导

$\partial_t\omega$ 比较的是同一位置先后两次的读数。质点却一边经历时间变化，一边走到新的位置。命题 3.2 中的两项，正好对应这两种变化。要把它们合在一起，需要先说清楚随质点运动的曲线是什么。

**定义 3.3（物质轨迹与瞬时流线）。** 设 $\mathbf u:I\times\Omega\to\mathbb R^2$ 是连续速度场，$s\in I$，$z_0\in\Omega$。如果含有 $s$ 的开时间区间 $J\subset I$ 上有一条 $C^1$ 曲线 $Z:J\to\Omega$ 满足
$$
Z'(t)=\mathbf u(t,Z(t)),\qquad Z(s)=z_0,
\tag{3.3}
$$
就称 $Z$ 为从时刻 $s$ 的位置 $z_0$ 出发的物质轨迹，在定义 1.1 的 $C^1$ 情形下，它就是那里所说的随流轨迹。时刻 $s$ 的**瞬时流线**则是冻结速度后的积分曲线：它满足 $L'(\lambda)=\mathbf u(s,L(\lambda))$，其中 $\lambda$ 是曲线参数，不是流逝的物理时间。

在定常流中，若取 $\lambda=t-s$，这两个方程相同。在非定常流中，两条曲线即使在出发处有相同的速度方向，后来也可能分开。用方程（3.3）描述运动还有一个好处：即使某个速度分量为零，甚至整个速度为零，也不需要用速度作除数。

**命题 3.4（物质轨迹上的涡量守恒）。** 设 $I$ 为开时间区间，$\Omega\subset\mathbb R^2$ 为开集。设速度 $\mathbf u=(u,v)$ 对时空联合 $C^2$，标量压力 $p$ 连续且具有连续的一、二阶空间偏导，二者在 $I\times\Omega$ 上满足式（3.1）。对任意 $s\in I$ 和 $z_0\in\Omega$，式（3.3）有局部唯一的物质轨迹。对任意一条满足该初值的轨迹 $Z:J\to\Omega$，令 $\omega=v_x-u_y$，则对每个 $t\in J$ 都有
$$
\omega(t,Z(t))=\omega(s,z_0).
$$

**证明。** 在 $(s,z_0)$ 附近取一个闭时间小区间与闭圆盘的乘积，使其包含在 $I\times\Omega$ 内。速度的空间一阶导数在这个乘积上有界。沿圆盘内两点之间的线段积分，便得到一个与时刻无关的空间 Lipschitz 常数。这里使用 Picard–Lindelöf 定理的向量形式：右端在初值附近连续且对位置局部一致 Lipschitz 时，初值问题有局部唯一的 $C^1$ 解。它与《微分方程与计算》定理 2.2 的标量形式使用同一个 Picard 积分算子，只需把点间距离换成欧氏距离。

接着，在任意一条定义于 $J$ 的物质轨迹上，由链式法则和式（3.3），
$$
\frac{d}{dt}\omega(t,Z(t))
=\partial_t\omega(t,Z(t))
 +\nabla\omega(t,Z(t))\cdot\mathbf u(t,Z(t)).
$$
轨迹位于 $I\times\Omega$ 内，速度和压力满足命题 3.2 的正则性与方程条件，因此右端在 $J$ 上处处为零。用中值定理比较 $s$ 与 $t$ 两个时刻，就得到所述等式。

这里不需要假定每条轨迹都能延伸到整个 $I$。即使场始终光滑，质点也可能在有限时间内离开用来描述它的空间区域。守恒等式是在轨迹存在且仍位于该区域内的时间区间上成立的。

**例题 3.5（固定探头与随行探头）。** 在 $\mathbb R\times\mathbb R^2$ 上取
$$
\mathbf u(t,x,y)=((y-t)^2,1),\qquad p(t,x,y)=0.
$$
验证这是不可压 Euler 流。对任意初始时刻 $s$ 和初始点 $(a,b)$，求物质轨迹，并比较固定位置与沿轨迹测得的涡量。

**解。** 速度光滑，且 $u_x+v_y=0$。它的时间导数为 $(-2(y-t),0)$，输运项为 $(2(y-t),0)$，两者相加为零，等于 $-\nabla p$，故满足定义 3.1 的方程。

写 $Z(t)=(X(t),Y(t))$。由式（3.3），$Y'=1$，所以 $Y(t)=b+t-s$。于是 $X'=(Y(t)-t)^2=(b-s)^2$，从而
$$
X(t)=a+(b-s)^2(t-s),\qquad Y(t)=b+t-s.
$$
公式也包括 $b=s$ 的情形，此时质点竖直上移。涡量是 $\omega(t,x,y)=-2(y-t)$。在固定位置，涡量以变化率 $2$ 增长；沿轨迹代入 $Y(t)$，却始终得到 $-2(b-s)$。固定探头读数改变，是因为带着不同涡量的质点先后经过它，而不是因为某个经过它的质点改变了自己的涡量。

## 3.3 固定区域里的涡量通量

在一张流场图上圈出一块区域，圈里的质点未必从头到尾是同一批。要计算圈内的涡量积分，就要把局部输运方程变成一种能核算边界进出的形式。关键是用散度来写输运项，并保证时间求导可以移入积分。

**命题 3.6（固定区域的积分平衡与守恒）。** 设 $I$ 为开时间区间，$D\subset\mathbb R^2$ 是固定的有界区域，边界为 $C^1$，$\mathbf n$ 是外单位法向量。设在 $I\times D$ 上，速度 $\mathbf u=(u,v)$ 对时空联合 $C^2$，标量压力 $p$ 连续且具有连续的一、二阶空间偏导，二者满足式（3.1）。令 $\omega=v_x-u_y$。假定 $\mathbf u$ 和它的一阶空间偏导，以及 $\omega,\partial_t\omega,\nabla\omega$，都能连续延拓到 $I\times\overline D$。对每个 $\Phi\in C^1(\mathbb R;\mathbb R)$，积分
$$
M_\Phi(t)=\int_D\Phi(\omega(t,z))\,dA
$$
在 $I$ 上可微，并且对每个 $t\in I$ 都有
$$
M_\Phi'(t)=-\int_{\partial D}\Phi(\omega(t,z))\,
                    \mathbf u(t,z)\cdot\mathbf n(z)\,ds.
\tag{3.4}
$$
这里 $dA$ 是面积元，$ds$ 是弧长元。特别地，若对所有时刻及所有边界点都有 $\mathbf u\cdot\mathbf n=0$，则每个 $M_\Phi$ 都在 $I$ 上恒定。

**证明。** 令 $G=\Phi(\omega)$。命题 3.2 适用于 $I\times D$ 内部。结合链式法则、散度的乘积法则和不可压条件，得到
$$
\partial_tG+\nabla\cdot(G\mathbf u)
=\Phi'(\omega)(\partial_t\omega+\mathbf u\cdot\nabla\omega)
 +G\nabla\cdot\mathbf u
=0.
$$
取任意 $t\in I$，在它两侧取一个包含于 $I$ 的小闭时间区间。$\partial_tG$ 在该区间与 $\overline D$ 的乘积上连续，因而一致连续。由一元中值定理，$G$ 关于时间在 $t$ 处的差商一致收敛到 $\partial_tG(t,\cdot)$。由于积分区域固定且面积有限，可以把时间求导移入积分。

对固定的 $t$，向量场 $G\mathbf u$ 和它的一阶空间导数都连续延拓到闭域。此处使用命题 2.2 的矩形通量公式的平面推广，即散度定理：在有界的 $C^1$ 区域上，这样的向量场的散度积分等于它穿过边界的向外通量。因此
$$
M_\Phi'(t)=\int_D\partial_tG\,dA
=-\int_D\nabla\cdot(G\mathbf u)\,dA
=-\int_{\partial D}G\mathbf u\cdot\mathbf n\,ds.
$$
在无通量条件下，右端处处为零，故 $M_\Phi$ 在时间区间 $I$ 上恒定。

取 $\Phi(\xi)=\xi$，守恒的是带符号的涡量积分；取 $\Phi(\xi)=\xi^2/2$，守恒的是涡量平方积分的一半。无通量只限制法向速度，并不禁止流体沿壁滑动。这里要求的是速度和涡量的有关量能从内侧连续到达边界，不需要把 Euler 解延到壁外，也不需要另给压力的边界值。

## 3.4 固定边界不一定是封闭的壁

式（3.4）表明，对某个给定的 $\Phi$，真正要为零的是相应的边界通量积分。速度处处不穿过边界，当然足以做到这一点。但只知道流入和流出的体积相抵，还不知道进出的流体各带了多少涡量。

**例题 3.7（反例：穿过固定圆周的流动）。** 把例题 3.5 的全平面流动限制在单位圆盘 $D=\{(x,y):x^2+y^2<1\}$ 中观察。验证：虽然圆盘固定，且速度穿过圆周的总通量为零，$\int_D\omega\,dA$ 却不守恒。求带符号的涡量通量。

**解。** 例题 3.5 已验证方程，且速度、压力与涡量都是光滑的，满足命题 3.6 的正则性条件。由散度定理和 $\nabla\cdot\mathbf u=0$，速度的总通量是零。但圆周上 $\mathbf n=(x,y)$，在最高点 $(0,1)$ 有 $\mathbf u\cdot\mathbf n=1$，在最低点 $(0,-1)$ 则为 $-1$。圆周是观察线，不是不透水的壁。

由 $\omega=2t-2y$，圆盘的面积为 $\pi$，且关于 $y=0$ 对称，所以
$$
\int_D\omega(t,z)\,dA=2\pi t.
$$
也可以直接核算边界通量。$\mathbf u\cdot\mathbf n=x(y-t)^2+y$，乘上 $\omega$ 后，含因子 $x$ 的一项在关于 $x=0$ 的反射下变号，积分为零。剩下的部分给出
$$
\int_{\partial D}\omega\,\mathbf u\cdot\mathbf n\,ds
=\int_{\partial D}(2t-2y)y\,ds
=-2\pi.
$$
最后一步用了 $\int_{\partial D}y\,ds=0$，以及以 $y=\sin\theta$ 参数化圆周所得的 $\int_{\partial D}y^2\,ds=\pi$。这个向外通量代入式（3.4），正好给出圆盘内积分的变化率 $2\pi$。

圆盘内的涡量积分在增长，但没有哪个质点因此获得了新的涡量。例如从 $t=0$ 时的原点出发，质点沿 $X=0$、$Y=t$ 运动，带着零涡量在 $t=1$ 到达圆周。固定圆盘中的积分与沿同一质点的测量，本来就是两种不同的记录。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（去掉不可压条件）。** 在 $(-1,\infty)\times\mathbb R^2$ 上，取 $\mathbf u(t,x,y)=(x/(1+t),x/(1+t))$，$p=0$。验证它满足式（3.1）的动量方程，但不满足不可压条件。求从 $t=0$ 的 $(a,b)$ 出发的轨迹，并用式（3.2）解释为什么沿轨迹的涡量会改变。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（相切不等于重合）。** 在例题 3.5 的流场中，写出时刻 $s$ 过 $(a,b)$ 的瞬时流线，并与同一初值的物质轨迹比较。两条曲线在出发点的切线是否相同？它们是否在出发点附近重合？请包括 $b=s$ 的情形，并判断冻结在时刻 $s$ 的涡量沿该瞬时流线是否恒定。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（沿圆壁滑动）。** 在单位圆盘中令 $q=x^2+y^2$，取定常速度 $\mathbf u=q(-y,x)$。求一个满足 $p(0,0)=0$ 的定常压力，使它成为定义 3.1 的流动。验证圆周上速度非零但满足无通量条件，并计算 $\int_D\omega\,dA$ 和 $\frac12\int_D\omega^2\,dA$。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（由小圆盘的积分回到局部方程）。** 设 $I$ 为开时间区间，$\Omega\subset\mathbb R^2$ 为开集，$\mathbf u$ 和标量场 $f$ 在 $I\times\Omega$ 上均为 $C^1$。假定对每个闭包包含于 $\Omega$ 的正半径圆盘 $B$，以及每个 $t\in I$，都有
$$
\frac{d}{dt}\int_B f\,dA=-\int_{\partial B}f\,\mathbf u\cdot\mathbf n\,ds.
$$
证明 $\partial_tf+\nabla\cdot(f\mathbf u)=0$ 在 $I\times\Omega$ 上逐点成立。如果只对一个固定圆盘知道积分等式，举例说明局部方程可能在该圆盘内部失败。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（正负涡量分别核算）。** 在命题 3.6 的正则性与无通量条件下，证明 $\int_D|\omega|\,dA$ 守恒，再证明 $\int_D\max(\omega,0)\,dA$ 和 $\int_D\max(-\omega,0)\,dA$ 各自守恒。提示：先对 $\Phi_\varepsilon(\xi)=\sqrt{\xi^2+\varepsilon^2}$ 使用命题 3.6。不要假定 $\omega$ 在区域内不变号。

</div>
