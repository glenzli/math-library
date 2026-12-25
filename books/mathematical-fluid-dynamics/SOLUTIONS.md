# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。**　矩形面积为 $2$，故
$$
M_B(t)=2t+2\int_1^2 x\,dx+\int_1^3 y\,dy=2t+7.
$$
质量通量分量为 $J_1=t+x+y$ 和 $J_2=-2(t+x+y)$。按定义 1.2 的式（1.2），左右两边合计为
$$
\int_1^3[(t+2+y)-(t+1+y)]\,dy=2,
$$
上下两边合计为
$$
\int_1^2[-2(t+x+3)+2(t+x+1)]\,dx=-4.
$$
所以 $\Phi_B(t)=-2$，即净流入率为 $2$。任给 $0<t_1<t_2$，
$$
M_B(t_2)-M_B(t_1)=2(t_2-t_1)=-\int_{t_1}^{t_2}\Phi_B(s)\,ds.
$$
在整个 $I\times\Omega$ 上，$\rho$ 为正且 $\rho,v$ 都是 $C^1$ 函数。连续性方程的左端处处为 $1+1-2=0$，所以由命题 1.3，无源守恒对所有允许的固定矩形成立。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。**　式（1.1）给出 $X_2'(t)=t$ 和 $X_1'(t)=X_2(t)$。按这个次序用一元微积分基本定理积分，并代入初值，得到
$$
X_2(t)=y_0+\frac{t^2}{2},\qquad
X_1(t)=x_0+y_0t+\frac{t^3}{6}.
$$
任一满足初值的轨迹都必须有这两个分量；反过来，这两个分量的导数满足轨迹方程，故它们给出所求的全时段轨迹。

固定点读数是 $v(t,p_0)=(y_0,t)$，实际的速度是 $X'(t)=(y_0+t^2/2,t)$。两者仅在 $t=0$ 相同。用固定点读数积分得到的是
$$
p_0+\int_0^t v(s,p_0)\,ds
=\left(x_0+y_0t,\,y_0+\frac{t^2}{2}\right).
$$
它漏掉了横向位移 $t^3/6$：质点的高度已经改变，横向速度仍取初始高度处的值就不对了。最后，$v$ 是 $C^1$ 的，且 $\partial_x y+\partial_y t=0$；由命题 1.6，它与任一常正密度的无源守恒相容。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。**　若矩形 $B$ 不含原点，$F$ 在 $B$ 上恒为零。若 $B$ 含原点，任取 $\varepsilon>0$，用直线 $x=\pm\varepsilon$、$y=\pm\varepsilon$ 在落入 $B$ 的地方作分割。分割后，凡含原点的小矩形都包含在 $[-\varepsilon,\varepsilon]^2$ 内。即使原点在 $B$ 的边或角上，这一包含关系仍成立。

每个正面积小矩形都含有原点以外的点，因此所有小矩形上的下确界都是零，下和为零。只有含原点的小矩形对上和有贡献，且这些小矩形的面积之和至多为 $4\varepsilon^2$，所以上和至多为 $4\varepsilon^2$。由黎曼积分的达布判据，下和的上确界与上和的下确界同为零，故积分存在且等于零。

命题 1.3 的局部化用到了这一点：若连续的残差在某点为正，就能在该点附近找到一个正面积矩形，使残差处处有同一个正下界。此处 $F(0,0)=1$，但每个含原点的正面积矩形上都有 $F=0$ 的点。这正是不能照搬的那一步。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。**　给定的速度场为 $C^1$。对任一候选密度 $r$，有 $\rho_t=r'$，两个质量通量偏导分别是 $r\lambda$ 和 $r\mu$。由命题 1.3，无源守恒等价于对每个 $t\in I$ 都有
$$
r'(t)+(\lambda(t)+\mu(t))r(t)=0.
$$
令 $L(t)=\int_{t_0}^t(\lambda(s)+\mu(s))\,ds$。一元微积分基本定理和乘积法则给出
$$
\bigl(e^{L(t)}r(t)\bigr)'=e^{L(t)}\bigl(r'(t)+(\lambda(t)+\mu(t))r(t)\bigr)=0.
$$
因为 $I$ 是区间，积分得到 $e^{L(t)}r(t)=r_0$。因此唯一可能的解是
$$
r(t)=r_0\exp\!\left(-\int_{t_0}^t(\lambda(s)+\mu(s))\,ds\right).
$$
该式定义了非负 $C^1$ 函数，满足初值；直接求导也给出所需的微分方程，故由命题 1.3 确实满足守恒。

当且仅当 $r_0=0$ 时，$r$ 恒为零。若 $r_0>0$，指数因子使 $r$ 处处为正；此时微分方程表明，$r$ 为常数当且仅当 $\lambda+\mu$ 在 $I$ 上恒为零。整个求解过程没有除以 $r$，所以同样适用于零初值。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。**　例题 1.7 取 $\gamma=1$ 时给出随流轨迹，且 $\operatorname{div}v=0$。任给时刻 $t$ 和位置 $(x,y)$，到达这一位置的轨迹为
$$
X(s)=(x+(s-t)y,\,y).
$$
它在 $s=0$ 时位于 $(x-ty,y)$，在 $s=t$ 时位于 $(x,y)$。若 $\rho$ 满足所求条件，由式（1.5），$\rho(s,X(s))$ 的导数为零，因此
$$
\rho(t,x,y)=f(x-ty,y).
$$
这证明了唯一性。反过来，该式由 $C^1$ 函数复合得到，非负且满足初值。它的偏导满足 $\rho_t=-y f_x(x-ty,y)$、$\rho_x=f_x(x-ty,y)$，所以 $\rho_t+\partial_x(y\rho)+\partial_y(0)=0$。由命题 1.3，它满足无源守恒。

若 $f$ 不依赖 $x$，所得密度不随时间变化。反过来，若密度不随时间变化，在 $t=0$ 有 $y f_x(x,y)=0$。故 $y\ne0$ 时 $f_x(x,y)=0$；由 $f_x$ 的连续性，令 $y$ 趋向零也得到 $f_x(x,0)=0$。在每一个固定的 $y$ 上用一元微积分基本定理，知 $f$ 不依赖 $x$。因此，尽管 $y=0$ 上的质点各自不动，一份定义在整个平面上的 $C^1$ 静态密度仍不能在这条线上另行取沿 $x$ 变化的值。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 该场的分量是多项式，并且
$$
P_x+Q_y=2x+\lambda x=(2+\lambda)x .
$$
闭矩形 $K$ 包含在 $R$ 内，由命题 2.2，
$$
\Phi(K)=(2+\lambda)\int_{-1}^1\int_{-1}^1 s\,ds\,dt=0 .
$$
所以通过这一个矩形边界的净通量为零，对 $\lambda$ 没有限制。要在整个开矩形 $R$ 上有流函数，按命题 2.4，散度必须处处为零。由于 $R$ 中有横坐标不为零的点，这恰好要求 $\lambda=-2$。

在 $\lambda=-2$ 时，从原点按先横后竖的公式计算：
$$
\psi(x,y)=-\int_0^x s\,ds+\int_0^y(x^2+t)\,dt
=-\frac{x^2}{2}+x^2y+\frac{y^2}{2}.
$$
其偏导为 $\psi_y=x^2+y$、$-\psi_x=x-2xy$，且 $\psi(0,0)=0$。由命题 2.4，这是所求的唯一归一化流函数。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 这里 $P_x=Q_y=0$，而 $Q_x-P_y=0-(-2y)=2y$，故涡量为 $2y$。流函数须满足 $\psi_x=0$、$\psi_y=1-y^2$，在原点取零给出
$$
\psi(x,y)=y-\frac{y^3}{3}.
$$
这两个偏导验证了定义 2.3。由式 (2.2)，对任意题设曲线，右向净通量都是
$$
\psi(1,1)-\psi(0,-1)=\frac{2}{3}-\left(-\frac{2}{3}\right)=\frac{4}{3}.
$$
反向行进时，起点和终点互换，同一曲线的右侧也随之换边，故右向净通量变为 $-4/3$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 写 $A=\begin{pmatrix}a&b\\c&d\end{pmatrix}$。由 $P=ax+by$、$Q=cx+dy$ 得散度 $a+d$、涡量 $c-b$。因此条件是 $d=-a$、$c-b=\omega_0$。令 $s=(b+c)/2$，所有解恰为
$$
A=\begin{pmatrix}
a & s-\omega_0/2\\
s+\omega_0/2 & -a
\end{pmatrix},
\qquad a,s\in\mathbb R .
$$
在整个平面这个开矩形上，线性场为 $C^1$ 且无散，故命题 2.4 保证在原点取零的流函数唯一。积分 $\psi_x=-Q$ 和 $\psi_y=P$，得到
$$
\psi(x,y)=-\frac{\omega_0}{4}(x^2+y^2)+a xy+\frac{s}{2}(y^2-x^2).
$$
的确，它在原点为零，且 $\psi_y=ax+(s-\omega_0/2)y$、$-\psi_x=(s+\omega_0/2)x-ay$。

给定 $\omega_0$，确定的是 $c-b$，不是 $a$ 或 $s$。具体地，
$$
\frac12(A-A^{\mathsf T})
=\begin{pmatrix}0&-\omega_0/2\\ \omega_0/2&0\end{pmatrix}.
$$
它给出的速度是 $(-\omega_0 y/2,\omega_0 x/2)$，即例题 2.8 中角速度为 $\omega_0/2$ 的刚体转动。余下的矩阵 $\begin{pmatrix}a&s\\s&-a\end{pmatrix}$ 给出一个无散、无旋的场。即使已经指定涡量和流函数的归一值，这一部分仍可随 $a,s$ 改变。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 写 $f(x)=x\mu(x)$，于是 $\boldsymbol w=(f(x),yf(x))$。其散度是 $f'(x)+f(x)$。零散度等价于 $(e^x f(x))'=0$，因此在区间 $(0,2)$ 上，$e^x f(x)$ 是常数 $C$。由于 $x>0$ 且 $\mu(x)>0$，必须有 $C>0$。反过来，每个 $C>0$ 都给出满足条件的正 $C^1$ 因子
$$
\mu(x)=\frac{C e^{-x}}{x}.
$$
相应的流函数是 $\psi(x,y)=Cye^{-x}$，因为 $\psi_y=Ce^{-x}$、$-\psi_x=Cye^{-x}$，而且 $\psi(1,0)=0$。命题 2.4 给出这一归一化下的唯一性。

在扩大的矩形上，若 $\mu$ 是正 $C^1$ 函数，则 $f(0)=0$，由乘积法则有 $f'(0)=\mu(0)>0$。于是 $\boldsymbol w$ 在 $x=0$ 处的散度严格为正，不可能无散。因此不存在这样的正因子。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 记 $(p,q)=(x,y)/r^2$。由例题 2.10 中的偏导计算，在圆环上有 $p_x+q_y=0$、$q_x-p_y=0$。另一项的分量是 $(-q,p)$，其散度为 $-q_x+p_y=0$，涡量为 $p_x+q_y=0$。由求导的线性性，任意 $\alpha,\beta$ 对应的场都无散、无旋。

设 $r_0=3/2$，取 $\gamma(t)=r_0(\cos t,\sin t)$，$0\le t\le 2\pi$。沿圆有
$$
\boldsymbol v_{\alpha,\beta}(\gamma(t))
=\frac{\alpha}{r_0}(\cos t,\sin t)+\frac{\beta}{r_0}(-\sin t,\cos t).
$$
这个向量与 $(y',-x')=r_0(\cos t,\sin t)$ 的点积恒为 $\alpha$，与 $\gamma'=r_0(-\sin t,\cos t)$ 的点积恒为 $\beta$。故右向净通量为 $2\pi\alpha$，环量为 $2\pi\beta$。

若全圆环上存在流函数，由式 (2.2) 闭曲线的右向净通量必须为零，因此 $\alpha=0$。若 $\alpha=0$，取
$$
\psi(x,y)=-\beta\log(r/r_0).
$$
它在圆环上二阶连续可微，在 $(r_0,0)$ 处取零，且 $\psi_y=-\beta y/r^2$、$-\psi_x=\beta x/r^2$，正好给出 $\boldsymbol v_{0,\beta}$。若还有另一个同样归一的流函数，两者之差的梯度处处为零。从 $(r_0,0)$ 到圆环内任一点，可以先沿半径 $r_0$ 的圆走一段，再沿径向线段到达该点。这两段都在圆环内，差函数由链式法则在每段上恒定，所以它处处等于基点的值零。这证明了唯一性。特别地，$\alpha=0$、$\beta\ne0$ 时环量非零，仍然有全局流函数。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 两个速度分量的时间导数都是 $-x/(1+t)^2$，而两个分量的输运项都是 $x/(1+t)^2$。因此 $\partial_t\mathbf u+(\mathbf u\cdot\nabla)\mathbf u=0=-\nabla p$。不过，
$$
\nabla\cdot\mathbf u=\frac1{1+t},\qquad
\omega=v_x-u_y=\frac1{1+t}.
$$
散度不为零，所以这不是不可压 Euler 流。

由式（3.3），$X'=X/(1+t)$，故 $X/(1+t)$ 的导数为零，初值给出 $X(t)=a(1+t)$。再由 $Y'=X/(1+t)=a$，得到 $Y(t)=b+at$。这个推导没有除以 $X$，因而也包括 $a=0$。这里只检验动量方程，不把这个场当成常正密度的无源流。

沿任意一条这样的轨迹，涡量都是 $1/(1+t)$，其时间导数为 $-1/(1+t)^2$。式（3.2）是在尚未使用不可压条件时由动量方程推出的；它的右端在此恰为
$$
-(\nabla\cdot\mathbf u)\omega=-\frac1{(1+t)^2}.
$$
因此，正是不可压流中被消去的那一项，在这里给出了涡量的变化率。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 按定义 3.3，在时刻 $s$ 冻结速度，取曲线参数 $\lambda$，令 $L(0)=(a,b)$。冻结后的竖直分速度为 $1$，所以 $y=b+\lambda$。积分水平分速度 $(b+\lambda-s)^2$，得到瞬时流线的方程
$$
x=a+\frac{(y-s)^3-(b-s)^3}{3}.
$$
另一方面，例题 3.5 的物质轨迹满足 $Y(t)-b=t-s$，所以其几何图像为
$$
x=a+(b-s)^2(y-b).
$$
两条曲线在 $y=b$ 处的 $dx/dy$ 都是 $(b-s)^2$，所以切线相同。将两式相减，瞬时流线与物质轨迹的横坐标差为
$$
(b-s)(y-b)^2+\frac{(y-b)^3}{3}.
$$
这个多项式不会在 $y=b$ 的任何邻域内恒为零。即使 $b=s$，两条切线都竖直，三次项也仍然存在，故曲线并不局部重合。

冻结在时刻 $s$ 的涡量为 $-2(y-s)$。沿瞬时流线有 $y=b+\lambda$，该涡量随 $\lambda$ 以变化率 $-2$ 改变。命题 3.4 保证的是沿物质轨迹的涡量守恒，不是沿瞬时流线的涡量守恒。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 速度分量为 $u=-qy$、$v=qx$，故 $u_x+v_y=-2xy+2xy=0$。又因为
$$
(\mathbf u\cdot\nabla)q=2xu+2yv=0,
$$
所以
$$
(\mathbf u\cdot\nabla)\mathbf u
=q(\mathbf u\cdot\nabla)(-y,x)
=q(-v,u)=-q^2(x,y).
$$
取 $p=q^3/6$，则 $\nabla p=q^2(x,y)$ 且 $p(0,0)=0$。速度定常，时间导数为零，故动量方程也成立。速度和压力都是多项式，满足定义 3.1 的正则性要求。

在单位圆周上，$\mathbf n=(x,y)$，且 $q=1$。因此 $\mathbf u\cdot\mathbf n=0$，但 $\lvert\mathbf u\rvert=1$。这满足命题 3.6 的无通量条件，不需要速度在壁上为零。

涡量为
$$
\omega=(q+2x^2)-(-q-2y^2)=4q.
$$
用极坐标 $q=r^2$、$dA=r\,dr\,d\theta$，得到
$$
\int_D\omega\,dA=8\pi\int_0^1r^3\,dr=2\pi,\qquad
\frac12\int_D\omega^2\,dA=16\pi\int_0^1r^5\,dr=\frac{8\pi}{3}.
$$

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 对任一允许的圆盘 $B$，因为 $\overline B\subset\Omega$，$\partial_tf$ 在小闭时间区间与 $\overline B$ 的乘积上一致连续。和命题 3.6 的证明一样，时间求导可以移入积分。对 $C^1$ 场 $f\mathbf u$ 用散度定理，便有
$$
\int_B\bigl(\partial_tf+\nabla\cdot(f\mathbf u)\bigr)\,dA=0.
$$
固定任意 $t\in I$，把括号中的连续函数记作 $h(t,\cdot)$。若在某点 $z_0$ 有 $h(t,z_0)>0$，连续性保证在以 $z_0$ 为中心的充分小圆盘上，$h(t,\cdot)\ge h(t,z_0)/2$，且该圆盘的闭包包含于 $\Omega$。它的面积积分就严格为正，与上式矛盾。对 $-h$ 作同样论证可排除负值，所以 $h(t,z_0)=0$。时刻和点都是任取的，局部方程随之成立。

若只给一个圆盘，取 $I=\mathbb R$、$\Omega=\mathbb R^2$、$\mathbf u=0$、$f(t,x,y)=tx$，并选单位圆盘。由于 $x$ 关于 $x=0$ 是奇函数，$\int_B f\,dA=0$；边界通量也为零，故积分式对每个时刻都成立。但 $\partial_tf+\nabla\cdot(f\mathbf u)=x$，在圆盘内 $x\ne0$ 的点并不为零。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 对每个 $\varepsilon>0$，$\Phi_\varepsilon$ 是整个实轴上的 $C^1$ 函数，因此命题 3.6 保证 $\int_D\Phi_\varepsilon(\omega)\,dA$ 恒定。对任意实数 $\xi$，
$$
0\le \sqrt{\xi^2+\varepsilon^2}-|\xi|\le\varepsilon.
$$
右侧不等式可由 $\xi^2+\varepsilon^2\le (|\xi|+\varepsilon)^2$ 得到，也适用于 $\xi=0$。所以在任一时刻，$\int_D\Phi_\varepsilon(\omega)\,dA$ 与 $\int_D|\omega|\,dA$ 的差不超过 $\varepsilon |D|$，其中 $|D|$ 是 $D$ 的有限面积。比较任意两个时刻，绝对涡量积分的差的绝对值不超过 $2\varepsilon |D|$。令 $\varepsilon\to0$，便知两个时刻的积分相同。

再由命题 3.6 取 $\Phi(\xi)=\xi$，知 $\int_D\omega\,dA$ 也恒定。利用逐点恒等式
$$
\max(\omega,0)=\frac{|\omega|+\omega}{2},\qquad
\max(-\omega,0)=\frac{|\omega|-\omega}{2},
$$
两者的积分都是已知守恒积分的线性组合，因而分别守恒。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 令 $\theta=2x-y$。因为 $-\Delta\cos\theta=(2^2+(-1)^2)\cos\theta=5\cos\theta$，故
$$
\psi=\tfrac35\cos\theta,\qquad
\mathbf u=(2,-1)+\tfrac35(1,2)\sin\theta .
$$
这两个函数有要求的平均值，且 $\partial_y\psi=3\sin\theta/5$、$-\partial_x\psi=6\sin\theta/5$。对每个固定 $x$，沿一个 $y$ 周期，$\sin\theta$ 与 $\cos\theta$ 的平均值都为零，平方的平均值都为 $1/2$。因此
$$
\|\omega\|_2^2=\tfrac92,\qquad
\|\mathbf u-m\|_2^2=\tfrac{9}{25}\tfrac{1^2+2^2}{2}=\tfrac9{10}.
$$
由波动部分平均值为零，整体速度的交叉项消失，故 $\|\mathbf u\|_2^2=|m|^2+9/10=59/10$。这也由式（4.3）把涡量范数平方除以波数平方 $5$ 得到。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 速度不依赖空间，散度与涡量都为零，输运项也为零。于是式（4.4）的两项都为零，无论 $m(t)$ 怎样变化。动量方程却要求 $\nabla p(t,z)=-m'(t)$。若 $p$ 周期，对空间取平均得 $0=-m'(t)$，故 $m$ 在区间上为常向量。此时 $p=0$ 给出一个解，并且梯度为零的周期压力只能依赖时间，所以归一后必为零。

在 $\mathbb R^2$ 上不要求周期，$p(t,z)=-m'(t)\cdot z+c(t)$ 对任意光滑 $c$ 给出所需压力。反过来，满足同一梯度的两个函数的差在连通的平面上只能是空间常数，所以这些是全部解。遗漏的条件不是另一个旋度方程，而是周期梯度的平均值必须为零。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 写 $\eta=y-bt$，则散度为零，涡量为 $-F'(\eta)$。速度的时间导数是 $(-bF'(\eta),0)$，输运项是 $(bF'(\eta),0)$，所以 $p=0$ 满足动量方程和归一化。对起点 $(x_0,y_0)$，轨迹方程先给出 $Y(t)=y_0+bt$，再给 $X'(t)=a+F(Y(t)-bt)=a+F(y_0)$。因此在平面上的周期提升为
$$
X(t)=x_0+t(a+F(y_0)),\qquad Y(t)=y_0+bt ;
$$
把两个坐标按 $2\pi$ 取模得到周期平面上的轨迹。顺序积分也说明轨迹唯一。沿轨迹的涡量是 $-F'(y_0)$。在固定位置，$y-bt$ 随时间扫过整个周期；如果 $F'$ 为常数，周期性迫使该常数为零，从而 $F$ 恒定。因此在 $b\ne0$ 且 $F$ 非常数时，固定探头的涡量读数确实变化。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 令 $\mathbf u=(u_1,u_2)=(\psi_y,-\psi_x)$，则散度为零、涡量 $\omega=\lambda\psi$；于是 $\mathbf u\cdot\nabla\omega=0$。为求压力，逐分量比较非线性项和动能梯度：
$$
(\mathbf u\cdot\nabla)\mathbf u-\nabla(|\mathbf u|^2/2)
=\omega(-u_2,u_1)=\lambda\psi\nabla\psi .
$$
例如第一分量的差为 $u_2(\partial_yu_1-\partial_xu_2)=-\omega u_2$，第二分量的差为 $\omega u_1$。因此非线性项恰为 $\nabla(|\mathbf u|^2/2+\lambda\psi^2/2)$。取负号并减去空间平均即给归一化压力，且确实满足定常动量方程。

在所给例子中 $\lambda=4$，$\mathbf u=(-4\sin(2y),2\sin(2x))$。代入动能和流函数平方之和得
$$
|\mathbf u|^2/2+2\psi^2=10+8\cos(2x)\cos(2y).
$$
交叉项平均值为零，故归一后的压力是 $p=-8\cos(2x)\cos(2y)$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 由式（4.3）和傅里叶平方范数公式，
$$
\|\omega\|_2^2-\|\mathbf u-m\|_2^2
=\sum_{k\ne0}\bigl(1-|k|^{-2}\bigr)|\widehat\omega(k)|^2\ge0 .
$$
每项非负，因此恰当 $\widehat\omega(k)=0$ 对所有 $|k|>1$ 成立时取等；这包括 $\omega=0$，不是必须在第一壳层有能量。取正整数 $n$，令 $\mathbf u_n=(0,\sqrt2\sin(nx)/n)$。其散度为零、平均值为零；涡量为 $\partial_x(\sqrt2\sin(nx)/n)=\sqrt2\cos(nx)$。正弦、余弦平方的平均值均为 $1/2$，故 $\|\omega_n\|_2=1$ 而 $\|\mathbf u_n\|_2=1/n\to0$。只观测速度的平方平均，不能统一反向控制涡量的平方平均。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 写 $\theta=3(y-bt)$、$a_\nu=3e^{-9\nu t}$。速度场无散，漂流部分为 $m$。设 $g(t,y)=a_\nu\cos\theta$，则
$$
\partial_tg+b\partial_yg=-9\nu g,\qquad \nu\partial_y^2g=-9\nu g ,
$$
所以归一化压力为零。涡量为 $-\partial_y g=3a_\nu\sin\theta$，仅有的非零涡量偏导为 $\partial_y\omega=9a_\nu\cos\theta$。由平方平均为 $1/2$，
$$
E=\tfrac94 e^{-18\nu t},\qquad Z=\tfrac{81}{4}e^{-18\nu t},\qquad
D=\tfrac{729}{4}e^{-18\nu t}.
$$
直接求导得 $E'=-18\nu E=-2\nu Z$、$Z'=-18\nu Z=-2\nu D$。频率始终在 $|k|^2=9$ 的壳层，故 $\Lambda(t)=9$ 并不严格递减，尽管 $E$ 和 $Z$ 都在严格减小。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 这是水平剪切流，散度和 $\mathbf u\cdot\nabla\mathbf u$ 都为零，两个正弦分量的时间导数分别等于 $\nu$ 乘各自的二阶 $y$ 导数，故满足式（5.1）。令 $w_1=e^{-2\nu t}$、$w_3=4e^{-18\nu t}$ 为振幅平方。由正交性，
$$
E=(w_1+w_3)/4,\qquad Z=(w_1+9w_3)/4,\qquad D=(w_1+81w_3)/4.
$$
在 $t=0$ 得 $E=5/4$、$Z=37/4$、$D=325/4$，并由式（5.6）得到
$$
\Lambda'(0)=-2\nu\,\frac{5\cdot325-37^2}{5^2}=-\frac{512}{25}\nu .
$$
两波均分能量恰当 $w_1=w_3$，即 $e^{16\nu t}=4$，唯一时刻是 $t=(\log 4)/(16\nu)$。那时 $\Lambda=(1+9)/2=5$。这里均分的是振幅平方所对应的能量，而不是涡量平方能。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 该场无散，第二个速度分量为零，第一分量不依赖 $x$，所以非线性项为零。直接求导得 $\partial_t\mathbf u=\nu\Delta\mathbf u$，故 $p=0$ 合适。此时 $\omega=Ae^{-\nu t}\cos y$，因而
$$
\langle\omega^4\rangle=\frac38A^4e^{-4\nu t},\qquad
\|\omega\|_\infty=|A|e^{-\nu t} .
$$
这里 $\cos^4 y$ 的平均值是 $3/8$，由将 $\cos^2 y=(1+\cos(2y))/2$ 平方得到。直接对上述四次矩求导，得 $-(3/2)\nu A^4e^{-4\nu t}$。另一边，$\partial_y\omega=-Ae^{-\nu t}\sin y$，取 $\Phi(s)=s^4$ 后式（5.4）的右端是
$$
-12\nu A^4e^{-4\nu t}\langle\cos^2 y\sin^2 y\rangle
=-\tfrac32\nu A^4 e^{-4\nu t}.
$$
最后用了 $\cos^2 y\sin^2 y=\sin^2(2y)/4$，所以两种导数计算吻合，也包括 $A=0$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 设 $p_0$ 是练习 4.4 中由 $\mathbf u_0$ 得到的平均值为零的定常压力，令 $c(t)=e^{-\nu\lambda t}$。取
$$
\mathbf u(t)=c(t)\mathbf u_0,\qquad p(t)=c(t)^2p_0.
$$
由于 $\Delta$ 与 $\nabla^\perp$ 交换，$\Delta\mathbf u_0=-\lambda\mathbf u_0$，所以 $\partial_t\mathbf u=\nu\Delta\mathbf u$。非线性项则为 $c^2(\mathbf u_0\cdot\nabla)\mathbf u_0=-\nabla(c^2p_0)$。合并得到式（5.1）；散度、速度平均值、压力平均值均为零，而 $\mathbf u(0)=\mathbf u_0$。取 $-\Delta\psi_0=\lambda\psi_0$ 的系数可知，$\psi_0$ 的非零系数只能在 $|k|^2=\lambda$ 上，速度的非零系数也在那里。又 $\psi_0$ 不恒零且均值为零，故至少一项非零，$E(t)>0$。因此 $\Lambda=\lambda$ 不变。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 在所给剪切流类中，输运项恒为零。Euler 速度是 $U(t)=(F(y),0)$。对 Navier–Stokes，定义一维系数 $\widehat F(n)=(2\pi)^{-1}\int_0^{2\pi}F(y)e^{-iny}\,dy$，并取
$$
u_\nu(t,x,y)=\left(\sum_{n\in\mathbb Z\setminus\{0\}}e^{-\nu n^2t}\widehat F(n)e^{iny},\,0\right).
$$
$F$ 光滑，反复分部积分给出系数任意次多项式衰减，因此这个级数在 $t\ge0$ 上可逐项求时间和空间的任意阶导数，在 $t=0$ 取右导数。它给出实值、初始值为 $F$ 的剪切速度，且 $\partial_tu_\nu=\nu\Delta u_\nu$；零压力就满足动量方程。对所选剪切类，取每个频率的系数后，只剩一阶线性常微分方程，给定初态的零压力结果唯一。

对 $r\ge0$，有 $0\le1-e^{-r}\le\min(r,1)$，故 $(1-e^{-r})^2\le r$。将 $r=\nu n^2t$ 代入，用平方范数公式得
$$
\|U(t)-u_\nu(t)\|_2^2
=\sum_{n\ne0}(1-e^{-\nu n^2t})^2|\widehat F(n)|^2
\le\nu t\sum_{n\ne0}n^2|\widehat F(n)|^2
=\nu t\|F'\|_2^2 ,
$$
其中一维范数按归一化长度取，和把该函数看成只依赖 $y$ 的二维范数相同。为检查指数是否可以提高，令 $F_n(y)=\sqrt2\sin(ny)/n$、$\nu_n=1/n^2$。此时 $\|F_n'\|_2=1$，而在 $t=1$ 的差等于 $(1-e^{-1})/n=(1-e^{-1})\sqrt{\nu_n}$。若有一个对全部这些初态统一的 $o(\sqrt\nu)$ 上界，除以 $\sqrt{\nu_n}$ 后理应趋于零，与恒为 $1-e^{-1}$ 矛盾。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**解 6.1。** 矩阵乘法给 $\sigma\mathbf n=(-1/5,2/5)$。用给出的正交单位方向投影，法向标量是 $(-3+8)/25=1/5$，切向标量是 $(4+6)/25=2/5$。法向翻转后，牵引力向量为 $-\sigma\mathbf n$，在保持不变的切向 $\mathbf e$ 上的分量变成 $-2/5$；在**新的法向** $-\mathbf n$ 上的标量仍为 $1/5$，因为力与投影方向同时翻转。法向投影向量本身也翻转。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**解 6.2。** 速度为零，黏性应力消失。局部静力平衡为 $-\nabla p+(0,-g\rho(y))=0$，故 $p'(y)=-g\rho(y)$。从高度 $y$ 积到 $H$，得到 $p(y)=p(H)+g\int_y^H\rho(s)\,ds$。底面的外法向为 $(0,-1)$，所以流体受到的单位面积力是 $-p(0)(0,-1)=(0,p(0))$。在所给 $p(H)\ge0$、$\rho>0$、$H>0$ 下，这股力指向上方。它不是杯底所受的力，后者方向相反。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**解 6.3。** 按（6.2），给定剪切时 $S(A)_{12}=2\mu(1/2)=\mu$，故 $\mu=2$。若 $A=I$，则 $S(A)=(4+3\lambda)I=9I$，所以 $\lambda=5/3$、$\zeta=\lambda+2\mu/3=3$。对 $A=\operatorname{diag}(2,-1,0)$ 有 $|A|^2=5$ 与 $\operatorname{tr}A=1$，故
$$
S(A):A=2\mu|A|^2+\lambda(\operatorname{tr}A)^2=20+\frac53=\frac{65}3.
$$
也可由 $|A_0|^2=5-1/3=14/3$ 代回（6.3）核对。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**解 6.4。** 切应力为 $\tau_{12}=\mu(y)w'(y)$，因输运项、压强梯度、体力均为零，局部动量方程第一分量为 $(\mu w')'=0$。设恒定切应力为 $s_*$，则
$$
w(y)=s_*\int_0^y\frac{du}{\mu(u)}=\frac{s_*H}{\mu_0}\log(1+y/H).
$$
由 $w(H)=U$ 得 $s_*=\mu_0 U/(H\log 2)$，故 $w(y)=U\log(1+y/H)/\log 2$。对于 $U\ne0$，它不是直线，因为黏度变大处要由更小的速度梯度维持同一切应力。若写 $\mu w''=0$，就漏了 $\mu'w'$，会错误地一般给出直线。$U=0$ 的零解两种写法恰好一致，但不能据此更换方程。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**解 6.5。** 对第 $i$ 分量用乘积法则：
$$
\partial_t(\rho u_i)+\sum_j\partial_j(\rho u_i u_j)
=\rho(\partial_t u_i+\mathbf u\cdot\nabla u_i)
+u_i\bigl(\partial_t\rho+\operatorname{div}(\rho\mathbf u)\bigr).
$$
括号由连续性方程为零，得到所需保守形式。给定空间常速度 $\mathbf u=U(t)\mathbf e_1$，散度、空间黏性项及输运项都为零，而 $\mathrm D_t\mathbf u=U'(t)\mathbf e_1$。取 $p(t,\mathbf x)=-\rho_0 U'(t)x_1+p_0(t)$，则 $-\nabla p=\rho_0 U'(t)\mathbf e_1$，故满足（6.4）。任意时间函数 $p_0$ 不影响压力梯度；若要求空间周期且 $U'$ 不为零，上述线性压力就不能直接使用。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**解 7.1。** $\mu w''=0$，边值 $w(0)=0,w(H)=U$，故 $w(y)=Uy/H$。上壁外法向向上，切向牵引力为 $\mu U/H$；上壁的流体速度为 $U$，所以每周期得到的功率为 $L\mu U^2/H$。底壁速度为零，不做功。体耗散是
$$
2\mu L\int_0^H |D(\mathbf u)|^2\,dy
=\mu L\int_0^H |w'|^2\,dy
=\frac{L\mu U^2}{H},
$$
其中两个相同的非对角分量都是 $w'/2$。这虽然也是无相对滑移，但不同于第 7.2 节的固定无滑移壁面：移动壁面可以输入机械功。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**解 7.2。** 记 $\ell_0=\mu/\kappa_0$、$\ell_H=\mu/\kappa_H$，速度写作 $w(y)=-Gy^2/(2\mu)+Ay+B$。下壁条件为 $w(0)=\ell_0w'(0)$，故 $B=\ell_0 A$；上壁为 $w(H)=-\ell_Hw'(H)$，代入得
$$
A=\frac{G}{\mu}\frac{H^2/2+\ell_H H}{H+\ell_0+\ell_H},\qquad
w(y)=-\frac{G}{2\mu}y^2+A(y+\ell_0).
$$
$G>0$ 时抛物线严格向下，唯一最大值在 $y_*=\mu A/G=(H^2/2+\ell_HH)/(H+\ell_0+\ell_H)$。分子正，且 $H$ 乘分母再减分子等于 $H^2/2+H\ell_0>0$，故 $0<y_*<H$。增大 $\ell_0$ 只会增大分母，最大流速位置向下板靠近。若两壁滑移长度相同，代入得 $y_*=H/2$，回到对称结果。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**解 7.3。** 由（7.3），体力输入为
$$
LG\mathcal Q=LG^2\left(\frac{H^3}{12\mu}+\frac{H^2}{2\kappa}\right).
$$
梯度为 $w'(y)=G(H-2y)/(2\mu)$，故体内耗散
$$
\mu L\int_0^H(w')^2\,dy=\frac{LG^2H^3}{12\mu}.
$$
上下壁速度都为 $GH/(2\kappa)$，所以两壁总耗散为 $2\kappa L(GH/(2\kappa))^2=LG^2H^2/(2\kappa)$。两项相加正好等于输入。增大滑移长度后体内耗散不变；在相同体力下速度整体增加，额外输入恰通过把更多功耗在壁面上而平衡。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**解 7.4。** 梯度为常反对称矩阵，故散度为零、$D(\mathbf u)=0$、$\Delta\mathbf u=0$。在外法向 $(x,y)/R$ 的圆周，$\mathbf u\cdot\mathbf n=0$，黏性切向力也为零。输运项为 $-\omega^2(x,y)$，所以取 $p=\rho_0\omega^2(x^2+y^2)/2+p_0$ 得 $\rho_0(\mathbf u\cdot\nabla)\mathbf u=-\nabla p$，是无体力的稳态解。极坐标积分得到
$$
E=\tfrac12\rho_0\omega^2\int_0^{2\pi}\int_0^R r^3\,dr\,d\theta
=\frac{\pi\rho_0\omega^2R^4}{4}.
$$
能量不衰减；边界切向速度大小是 $|\omega|R>0$，所以不满足固定壁面的无滑移。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**解 7.5。** 用 Cauchy–Schwarz、Poincaré 及 Young，
$$
\int_\Omega\mathbf f\cdot\mathbf u
\le F C_P\|\nabla\mathbf u\|_2
\le\frac\mu2\|\nabla\mathbf u\|_2^2+\frac{C_P^2}{2\mu}F^2 .
$$
按命题 7.2，完整体耗散是 $\mu\|\nabla\mathbf u\|_2^2$，故能量式还保留它的一半。用 $\|\nabla\mathbf u\|_2^2\ge2E/(\rho_0 C_P^2)$ 得 $E'+aE\le(C_P^2/(2\mu))F^2$，其中 $a=\mu/(\rho_0 C_P^2)$。乘 $e^{at}$ 后从 $t_0$ 积到 $t$，
$$
E(t)\le e^{-a(t-t_0)}E(t_0)
+\frac{C_P^2}{2\mu}\int_{t_0}^t e^{-a(t-s)}F(s)^2\,ds .
$$
这里只知体力的模，估计并未假定体力每时刻的功率都为正。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** $|k|^2=25$，$k\cdot(1,2)=11$。梯度方向的投影为 $(11/25)(3,4)=(33/25,44/25)$，余下的无散系数是 $(-8/25,6/25)$。后者与 $k$ 的内积为 $(-24+24)/25=0$；梯度系数平行于 $k$，所以两个分量正交。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** $N<3$ 时初态全部被删掉，唯一截断解是零。$N\ge3$ 时两份初始频率都保留；$u_N=(ae^{-9\nu t}\sin(3y),0)$ 无散且 $u_N\cdot\nabla u_N=0$，傅里叶热衰减直接解出 (8.1)。此时 $\omega_N=-3ae^{-9\nu t}\cos(3y)$，所以 $\|\omega_N\|_2^2=(9a^2/2)e^{-18\nu t}$、$\|\nabla\omega_N\|_2^2=(81a^2/2)e^{-18\nu t}$。把第一式求导后乘 $1/2$，恰等于 $-\nu$ 乘第二式。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** $u=(2\sin(2y),-\sin x)$，$\omega=\Delta\psi=-\cos x-4\cos(2y)$，故
$$
u\cdot\nabla\omega=2\sin(2y)\sin x-8\sin x\sin(2y)=-6\sin x\sin(2y).
$$
其所有频率都是 $(\pm1,\pm2)$，模长为 $\sqrt5$，超过 $2$，所以 $S_2$ 结果为零。原始两种速度波都在截断内，非线性的混频产物未必在截断内。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 归一化面积下 $\|f_N\|_2^2=1/(2N^2)$，而 $\|\nabla f_N\|_2^2=1/2$。这给出一致的 $H^1$ 界和 $L^2$ 强收敛至零。对固定 $K$，$N>K$ 时全函数都在 $(I-S_K)$ 尾部，该尾部的 $L^2$ 范数仍趋零。但 $H^1$ 范数不趋零，且如有 $H^1$ 强极限，其 $L^2$ 极限必须是零。因此没有 $H^1$ 强收敛。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 对任意平方可积测试场，配对只读取它第二分量在 $(\pm N,0)$ 的傅里叶系数；这些系数由平方可和性趋零。另一方面
$$
u_N\otimes u_N=\tfrac12(1-\cos(2Nx))e_2\otimes e_2,
$$
与 $e_2\otimes e_2$ 的平均配对恒等于 $1/2$，不是零。这个例子不能否定相应非线性散度的收敛（这里散度本来就是零），但它表明一般不能仅由弱 $L^2$ 收敛推出二次张量的所需极限，这就是第八章另证强 $L^2$ 紧性的原因。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 速度无散，且 $\Delta u=-u$，所以 $\partial_tu=\nu\Delta u$。它的非线性部分为
$$
(u\cdot\nabla)u
=ABe^{-2\nu t}(\sin x\cos y,\cos x\sin y)
=-\nabla(ABe^{-2\nu t}\cos x\cos y).
$$
因此 $p=ABe^{-2\nu t}\cos x\cos y$，均值为零。速度平均值为零，涡量为 $e^{-\nu t}(B\cos x-A\cos y)$，于是 $E=Z=e^{-2\nu t}(A^2+B^2)/4$，与 $E'=-2\nu Z$ 一致。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 记 $y=x-mt$。取时间导数产生 $(\partial_tu)(t,y)-(m\cdot\nabla)u(t,y)$；输运项产生 $(u\cdot\nabla)u(t,y)+(m\cdot\nabla)u(t,y)$，正好抵消。散度、Laplace 算子和压力梯度都与平移交换；这些链式法则在给定解类中也可通过测试函数的平移换元验证。平移保留空间范数，而额外的 $m\cdot\nabla u$ 在有限区间属于 $L^2(0,T;L^2)$，故仍属该解类。新初值是 $u^{\rm in}+m$，新均值是原均值加 $m$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 令 $w=u-m$，它无散且平均值为零。差值方程里的 $(w\cdot\nabla)m$ 为零，而 $(u\cdot\nabla)w$ 与 $w$ 配对也为零。因此
$$
\frac{d}{dt}\|w\|_2^2=-2\nu\|\nabla w\|_2^2\le-2\nu\|w\|_2^2,
$$
最后一步由每个非零 Fourier 频率的平方长度至少为一。积分即得所求。通用的 (9.2) 只见到 $\|m\|_\infty=|m|$，并没有记下 $\nabla m=0$ 与差值无零频，所以至多给一个可能增长的上界。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 初始正弦项的幅度为 $j^{-2}$，因此 $H^1$ 的平方为 $\tfrac12\sum_{j\ge1}(1+j^2)/j^4<\infty$，而 $H^2$ 中各项至少为 $1/2$，级数发散。取
$$
u(t,x,y)=\left(0,\sum_{j\ge1}j^{-2}e^{-\nu j^2t}\sin(jx)\right).
$$
只沿 $x$ 变化却只有 $y$ 向分量，所以非线性为零，压力可取零。逐项计算能量，用非负项换序，
$$
\int_0^T\|\Delta u(t)\|_2^2\,dt
=\frac12\sum_{j\ge1}\int_0^T e^{-2\nu j^2t}\,dt
=\frac1{4\nu}\sum_{j\ge1}\frac{1-e^{-2\nu j^2T}}{j^2}<\infty.
$$
逐项热方程也给 $\partial_tu=\nu\Delta u$ 在 $L^2(0,T;L^2)$ 中；初值由傅里叶系数的平方可和性强取到。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 写 $v=u_\mu$、$w=u_\nu-v$。差值方程与证明 (9.2) 的区别，是右侧出现 $(\nu-\mu)\Delta v$。与 $w$ 配对后，非线性项与新增黏性项分别受 $\|v\|_\infty\|w\|_2\|\nabla w\|_2$ 和 $|\nu-\mu|\|\nabla v\|_2\|\nabla w\|_2$ 控制。对两项分别用 $ab\le(\nu/4)b^2+a^2/\nu$，得到
$$
\frac{d}{dt}\|w\|_2^2+\nu\|\nabla w\|_2^2
\le \frac{2}{\nu}\|v\|_\infty^2\|w\|_2^2
+\frac{2|\nu-\mu|^2}{\nu}\|\nabla v\|_2^2.
$$
设共同初值为 $u_0$。(9.1) 控制 $\sup_t\|\nabla v(t)\|_2^2\le\|\nabla u_0\|_2^2$，并且
$$
\int_0^T\|v\|_{H^2}^2\,dt\le 2T\|u_0\|_2^2+\nu_*^{-1}\|\nabla u_0\|_2^2,
$$
因为 $(1+|k|^2)^2\le2(1+|k|^4)$，用涡量耗散给二阶项积分界。再由 (8.3) 可知指数中的系数有统一时间积分上界。对 $\|w\|_2^2$ 从零初值用 Grönwall 估计，至多为 $|\nu-\mu|^2$ 乘一个只依赖 $T,\nu_*,\|u_0\|_{H^1}$ 的常数；开平方即得结论。这个常数的推导用了正下界 $\nu_*$ 来吸收空间梯度，不能令它为零来得出无黏极限。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 正弦模式在归一化测度下两两正交、平方范数均为 $1/2$，故动能平方范数是 $\tfrac12\sum n^{-2}<\infty$，而梯度平方范数会是 $\tfrac12\sum 1=\infty$。剪切形状 $u=(0,g(x))$ 有 $(u\cdot\nabla)u=g(x)\partial_yu=0$，所以
$$
u(t)=\left(0,\sum_{n\ge1}\frac{e^{-\nu n^2t}}{n}\sin(nx)\right).
$$
级数在 $L^2$ 中接住初值（由可求和的初始平方系数作支配），而
$$
\int_0^T\|\nabla u(t)\|_2^2\,dt
=\frac{1}{4\nu}\sum_{n\ge1}\frac{1-e^{-2\nu n^2T}}{n^2}<\infty.
$$
因此它属于能量解类、逐 Fourier 模式满足弱方程，由唯一性即是所求解。任意固定 $t>0$ 时，指数 $e^{-\nu n^2t}$ 抵消任意多项式权，故所有所列 $H^s$ 范数有限。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 将能量等式写为 $A'(t)=-2\nu\|\nabla u(t)\|_2^2$（几乎处处）。零均值的 Poincaré 不等式给 $A'\le-2\nu A$，积分即得指数界。任意均值 $m$ 是常量，未衰减的零频大小为 $|m|^2$，所以此式不能对一般 $u$ 的全部能量成立。应将它改写成对 $u-m$ 的能量上界。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 非线性仍为零，故 $u^{(n)}(t)=(0,\sqrt2e^{-\nu n^2t}\sin nx)$。于是 $\|\nabla u^{(n)}(t_n)\|_2^2=n^2 e^{-2}$。若在固定 $\nu$ 且单位初始范数下有与 $n$ 无关的上界 $C t^{-\beta}$，则
$$
n^2 e^{-2}\le C(\nu n^2)^\beta.
$$
当 $n\to\infty$ 且 $\beta<1$，两边之比按 $n^{2-2\beta}$ 发散，所以这种统一改进不可能。这里每个固定模式自身在零时刻的梯度有限，失败来自对整个 $L^2$ 单位球要求同一个常数。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 取初值 $u_0-m$ 的零均值解 $v(t,x)$，令 $u(t,x)=v(t,x-mt)+m$。时变平移的时间导数附带 $-m\cdot\nabla v$，而 $(u\cdot\nabla)u$ 多出的 $m\cdot\nabla v$ 恰好抵消；扩散和平移交换。该计算可在分布意义下通过平移测试函数导出，或先对平滑速度计算再用能量类近似。每个时刻的空间平移保持所有 Sobolev 范数，常量项不影响梯度，因此
$$
\|\nabla u(t)\|_2^2=\|\nabla v(t)\|_2^2
\le\frac{\|u_0-m\|_2^2}{2\nu t}.
$$
若反向做平移也能从原解恢复零均值解，故原问题的唯一性随之成立。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 对比较中的 $v$，能量等式给 $\int_0^t\|\nabla v\|_2^2\,dr\le\|v(0)\|_2^2/(2\nu)$，所以
$$
\|u(t)-v(t)\|_2
\le \exp\!\left(\frac{C_L^2\|v(0)\|_2^2}{4\nu^2}\right)\|u(0)-v(0)\|_2,
$$
其中开平方后指数也要除以二。以 $v$ 为固定极限初值的解、$u$ 为收敛初值列的各解，这个常数对 $t\ge0$ 和该列均相同，故取所有时刻的上确界后也趋零。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 对 $u(t,x,y)=(0,b(t)\sin kx)$，非线性 $(u\cdot\nabla)u=b(t)\sin(kx)\partial_yu$ 恒为零，且速度和体力都是无散、零均值。方程化为 $b'+\nu k^2 b=a$。因此 $b_*=a/(\nu k^2)$ 给定常流，而
$$
b(t)=\frac{a}{\nu k^2}+\left(b_0-\frac{a}{\nu k^2}\right)e^{-\nu k^2t}.
$$
它们直接满足完整投影方程，没有丢弃一项小而非零的非线性。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 记 $M=\Phi^2/\nu^2$。由命题 11.1，
$$
B(t)\le M+(B(s)-M)e^{-\nu(t-s)}.
$$
若 $B(s)\le R^2$，右边是 $M$ 和 $B(s)$ 的凸组合，所有 $t\ge s$ 已满足要求。若 $B(s)>R^2>M$，取
$$
t-s\ge\frac1\nu\log\!\left(\frac{B(s)-M}{R^2-M}\right)
$$
即可。若 $R^2=M$ 且 $B(s)>M$，该上界在有限时间内始终比 $M$ 大，只能保证逼近，不能由此推断有限时间进入；若初始就在范围内，上界当然维持它。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 对周期方程取空间平均。周期 Laplacian 与梯度积分为零，$\operatorname{div}(u\otimes u)$ 同样积分为零；投影 $P$ 在零频为恒等，所以 $m'(t)=\langle f\rangle$。时间不变的 $f$ 遂给 $m(t)=m(0)+t\langle f\rangle$。定常速度必须有常平均值，故当 $\langle f\rangle\ne0$ 时不存在这样的周期定常解。这不排除通过改用加速坐标消除均值后得到另一个问题。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 令 $R=(\Phi/\nu+\nu/C_L)/2$，则 $\Phi/\nu<R<\nu/C_L$。由习题 11.2，存在 $T_0>0$ 使得 $t\ge T_0$ 时 $\|\nabla v(t)\|_2\le R$。令 $w=u-v$，差方程中的非线性配对只有 $\langle(w\cdot\nabla)v,w\rangle$。此项绝对值不超过 $C_LR\|w\|_2\|\nabla w\|_2\le C_LR\|\nabla w\|_2^2$。因此对 $t\ge T_0$，与定理 11.3 相同地用动能和 Poincaré 得
$$
\|u(t)-v(t)\|_2
\le e^{-(\nu-C_LR)(t-T_0)}\|u(T_0)-v(T_0)\|_2.
$$
给出的速率为 $\nu-C_LR=(\nu-C_L\Phi/\nu)/2>0$，并未先构造定常解，也不声称从零时刻就能用同一个收缩率。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 令 $w=U_f-U_g$，把非线性差写成 $(U_f\cdot\nabla)w+(w\cdot\nabla)U_g$。第一项在与 $w$ 配对时消失，第二项按第十章乘积界及 Poincaré 控制为 $C_L\|\nabla U_g\|_2\|\nabla w\|_2^2$。定理 11.2 给 $\|\nabla U_g\|_2\le\|g\|_2/\nu$，而外力差的配对不超过 $\|f-g\|_2\|w\|_2\le\|f-g\|_2\|\nabla w\|_2$。因此
$$
(\nu-C_L\|g\|_2/\nu)\|\nabla w\|_2^2
\le\|f-g\|_2\|\nabla w\|_2 .
$$
若梯度范数非零，可约去它并除以正系数；梯度为零时结论显然。小量只用于吸收相对于参考解 $U_g$ 的那项，不需控制 $U_f$ 的涡量大小，此估计对定理 11.2 保证存在的任意 $U_f$ 都成立。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 剪切场始终形如 $(H(y,t),0)$，因此对流项 $H\partial_x(H,0)$ 为零；取压力为零。无黏时 $H=\sqrt2\sin(ky)$ 不变，黏性时 $H=\sqrt2 e^{-\nu k^2t}\sin(ky)$。归一化面积上这时初速度范数为 $1$，所以误差是 $1-e^{-\nu k^2t}$。由 $\lim_{a\downarrow0}(1-e^{-a})/a=1$，所求极限即 $k^2t$。因此固定光滑初值的线性黏度阶一般不能改成 $o(\nu)$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 两份速度只有第一分量，依赖 $y$ 但不依赖 $x$，所以非线性的分布散度为零；惟一的可能非零张量项是 $(1,1)$ 分量，取它的 $x$ 导数就是零。无黏解不变；黏性解的第一分量在频率 $j\in\mathbb Z$ 为 $e^{-\nu j^2 t}\widehat h(j)$。按 Parseval，
$$
\sup_{0\le t\le T}\|u_\nu(t)-U(t)\|_2^2
=\sum_j (1-e^{-\nu j^2 T})^2|\widehat h(j)|^2\to0.
$$
等号是因为每项随 $t$ 单调，极限用可和的 $|\widehat h(j)|^2$ 支配。反过来在单位球内，取依赖 $\nu$ 的 $h_\nu(y)=\sqrt2\sin(j_\nu y)$，其中 $j_\nu=\lceil\nu^{-1/2}\rceil$，就有 $\nu j_\nu^2\to1$，误差趋向 $1-e^{-T}>0$（$T>0$）。这不是对固定粗初值强收敛的反例，而是对一致速率的反例。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 所有空间导数都为零，两个速度等于各自初值加体力在时间的积分。误差向量为 $w_0+\int_0^t(f_\nu-f)(s)\,ds$；归一化空间范数等于该向量的长度。定理此时给出的正是三角不等式。若有固定单位向量 $e$，使 $w_0=\alpha e$、$(f_\nu-f)(s)=b(s)e$，其中 $\alpha\ge0$、$b\ge0$，则全程同向，界取等号。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** $DU$ 唯一可能非零的项是第 $1$ 行第 $2$ 列 $\cos y$。$S_U$ 的特征值为 $\pm\cos y/2$，所以 $L=1/2$；$\Delta U=-U$，归一化范数为 $1/\sqrt2$。代入定理，界是
$$
\|u_\nu(t)-U\|_2\le
\frac{\nu}{\sqrt2}e^{t/2}\int_0^t e^{-s/2}\,ds
=\sqrt2\,\nu(e^{t/2}-1).
$$
实际误差是 $(1-e^{-\nu t})/\sqrt2$，不超过 $\nu t/\sqrt2$；通用上界时间因子更大，因为它没有利用误差自身仍是剪切场、且恰好不受应变二次型作用。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 命题 12.1 的交叉测试仍合法，只是黏性相关项全为零；同力同初值使右端只剩 $-\int_0^t((w\cdot\nabla)U,w)_2ds$。故 $r(t)^2\le 2\int_0^t L(s)r(s)^2ds$。Grönwall 得几乎处处 $r=0$，再由弱连续性得到处处 $r=0$。这叫弱解对光滑解的唯一性：既没有证明每个粗初值都产生光滑解，也没有证明在光滑比较解不可用时、两个任意弱解也必须相同。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 取流函数 $\psi(x,y)=-B\cos y$，满足 $-\Delta\psi=-B\cos y$，且均值为零。因此 $u=(m_1+B\sin y,m_2)$。沿提升到平面的轨迹，$y(t)-y(0)=m_2t$。若 $m_2=0$，则 $x(t)-x(0)=(m_1+B\sin y(0))t$；若 $m_2\ne0$，则
$$
x(t)-x(0)= m_1t+\frac{B}{m_2}
[\cos y(0)-\cos(y(0)+m_2t)].
$$
回到周期区域时对坐标取模。由于 $\sin y$ 的导数有界，这个特定速度的差直接由 $|B|d(x,x')$ 控制，不需要对数；一般有界涡量只保证定理 13.2 的较弱界。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 对任意 $\tau\ge0$，令 $x(t)=0$ 当 $0\le t\le\tau$，而 $t>\tau$ 时设
$$
x(t)=((1-\alpha)(t-\tau))^{1/(1-\alpha)}.
$$
右支直接求导得 $x^\alpha$。其在 $\tau$ 处右导数为零，故与左支光滑到一阶；恒零函数也是解。原因可从到达正距离所需时间看出：$\int_0^r s^{-\alpha}ds=r^{1-\alpha}/(1-\alpha)$ 有限。对数连续模的倒数在零点不可积，按定理 13.3 的比较无法从零分离。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 与定理相同，$r_\epsilon=r+\epsilon$ 且 $\rho$ 递增，给 $r_\epsilon'\le C H(t)\rho(r_\epsilon)$。令 $q_\epsilon=\log(D/r_\epsilon)$，于是 $q_\epsilon'\ge-CH(t)q_\epsilon$。因 $H$ 可积，乘绝对连续的积分因子 $\exp(C\int_0^t H(s)ds)$ 并积分，得 $q_\epsilon(t)\ge e^{-C\int_0^t H(s)ds}q_\epsilon(0)$。恢复距离后令 $\epsilon\downarrow0$，所需指数就是 $\exp(-C\int_0^t H(s)\,ds)$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 取 $q=\log(D/r)$，方程化为 $q'=-cq$，故
$$
r(t)=D\left(\frac{r(0)}D\right)^{e^{-ct}}.
$$
它对所有正时刻保持在 $(0,D)$。若固定 $t>0$ 后把指数提高为 $\beta>e^{-ct}$，则此等号解与 $r(0)^\beta$ 的比趋向无穷（让 $r(0)\downarrow0$）。所以仅凭这条标量不等式不能改进指数；这不声称有界涡量的所有流都会达到标量最坏情形。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 因流保持面积，
$$
\int|h(t,x)|\,dx=\int |h_0(a)|\,da.
$$
给定在 $t=T$ 附近消失的光滑时空测试函数 $\varphi$，用同一换元 $x=X(t;a)$ 得
$$
\begin{aligned}
\int_0^T\!\!\int h(\partial_t\varphi+u\cdot\nabla\varphi)\,dx\,dt
&=\int h_0(a)\int_0^T \frac{d}{dt}\varphi(t,X(t;a))\,dt\,da\\
&=-\int h_0(a)\varphi(0,a)\,da .
\end{aligned}
$$
链式法则在每条轨迹上成立，而 $u$ 有界、$\varphi$ 导数有界、$h_0$ 可积，给出 Fubini 所需的支配。这是带初值的分布守恒方程，不要求 $h_0$ 有空间导数。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 记 $c=m_1+m_2$。设 $\omega(t,x,y)=-A\cos(x+y-ct)$，则流函数为 $-\tfrac A2\cos(x+y-ct)$，因为 $-\Delta$ 在波向量 $(1,1)$ 上乘 $2$。所以
$$
u(t,x,y)=m+\tfrac A2\sin(x+y-ct)(1,-1).
$$
沿粒子轨迹，两坐标之和的速度为 $c$，故相位 $x+y-ct$ 保持为 $a_1+a_2$，得到
$$
X_t(a)=a+tm+\tfrac{tA}{2}\sin(a_1+a_2)(1,-1)\pmod{2\pi}.
$$
其逆可先根据坐标和恢复 $a_1+a_2$，再减去两项位移；两坐标和不受最后一项的影响。Jacobi 矩阵是恒等矩阵加 $\tfrac{tA}{2}\cos(a_1+a_2)(1,-1)^{\mathsf T}(1,1)$，秩一增量的迹为零，故行列式为 $1$。相位守恒给涡量确为初值的拉回。任取 $m$ 都有同样的初始涡量，而常向量的旋度为零，因此平均漂流必须另给。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 对固定 $a,b$，两个核自变量差的长度至多为 $2\|Y_1-Y_2\|_\infty$。乘上全局梯度界再用 $\int|\omega_0|=\|\omega_0\|_1$，即得 Lipschitz 常数 $2\|DK_\epsilon\|_\infty\|\omega_0\|_1$。另一方面，流保持面积后
$$
|u_\epsilon(t,x)-m|
\le H\int |K_\epsilon(x-X^\epsilon_t(b))|\,db
=H\|K_\epsilon\|_1\le H\|K\|_1 .
$$
前一界足以对每份光滑近似用常微分方程存在定理，但其中的核梯度没有统一上界；后一界不用核梯度，故能一致控制近似流在时间上的位移。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 写统一逆连续模为 $d(a,b)\le h(d(X_j(a),X_j(b)))$，其中 $h(r)\to0$ 当 $r\to0$。若 $X(a)=X(b)$，令 $j\to\infty$ 即得 $a=b$。为证满射，对固定 $x$ 取 $a_j=X_j^{-1}(x)$，由紧致取极限点 $a$；一致收敛给 $X(a)=x$。紧致空间到 Hausdorff 空间的连续双射有连续逆。由一致收敛和连续测试函数的有界性，$\int g\circ X=\lim_j\int g\circ X_j=\int g$，故 $X$ 保持原有限测度。

若只要求自同胚，在 $[0,1]$ 令 $F(x)=\max(0,(3x-1)/2)$，并取 $F_j(x)=(1-1/j)F(x)+x/j$。各 $F_j$ 连续严格递增，端点不变，均为自同胚；它们一致趋于 $F$，后者把 $[0,1/3]$ 压为一点。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 先分别用 $J$ 代替 $K_1,K_2$。对第一份误差，绝对值至多 $H\int|K_1-J|(x-X(b))\,db=H\|K_1-J\|_1$；第二份同理为 $H\|K_2-J\|_1$。剩下核相同，且两个自变量距离至多 $\delta$，故 $|\int[J(x-X(b))-J(x-Y(b))]\omega_0(b)\,db|\le\beta_J(\delta)\|\omega_0\|_1$。总界是
$$
H(\|K_1-J\|_1+\|K_2-J\|_1)+\beta_J(\delta)\|\omega_0\|_1.
$$
它与 $x$ 无关，不需要原核在每个点连续。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 直接求导得 $\omega=b\cos x-a\cos y$，于是
$$
u\cdot\nabla\omega=(a\sin y)(-b\sin x)+(b\sin x)(a\sin y)=0 .
$$
同时
$$
(u\cdot\nabla)u=ab(\sin x\cos y,\cos x\sin y)=-\nabla(ab\cos x\cos y).
$$
所以零均值压力为 $p=ab\cos x\cos y$，与动量式中的符号一致。也可核对 $-\Delta p=2ab\cos x\cos y$，等于 $\sum_{i,j}\partial_i\partial_j(u_i u_j)$ 的两项混合导数之和。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 取 $0<\varepsilon<1-\int_0^Tg$，并把尚未发生的扰动计入 $Z(t)=A(t)+\varepsilon+\int_t^Tg(s)\,ds$。有 $Z'\le c(t)\rho(A)\le c(t)\rho(Z)$，且 $Z$ 落在 $\rho$ 递增的区间内。对 $\log(D/Z)$ 积分得
$$
Z(t)\le D\left(\frac{A(0)+\varepsilon+\int_0^Tg}{D}\right)^{\exp[-\int_0^t c(s)\,ds]} .
$$
令 $\varepsilon\downarrow0$，左侧为 $A(t)+\int_t^Tg$。若初始预算 $A(0)+\int_0^Tg$ 为零，右侧也是零（幂指数严格为正），故 $A$ 恒为零。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 解为 $f(t,x)=f_0(x-tm)$，空间位置按周期理解。将 $x=a+tm$ 换入弱式，$\partial_t\phi+m\cdot\nabla\phi$ 成为 $\frac{d}{dt}\phi(t,a+tm)$，时间积分只剩 $-\phi(0,a)$，与初值项抵消。对两候选解之差磨平，交换子因 $u(t,x)-u(t,x-y)=m-m=0$ 而严格消失。平滑的差满足同一搬运式及零初值，沿直线求导得它为零；令平滑尺度趋零，原差也为零。这里无须估计一般交换子误差。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 令 $\delta_j=\sup_a d(X_j(a),X(a))$。对给定 $x$，把 $a=X_j^{-1}(x)$ 代入，有 $d(X(a),x)\le\delta_j$，所以 $d(X_j^{-1}(x),X^{-1}(x))$ 不超过 $X^{-1}$ 的连续模在 $\delta_j$ 处的值。因而逆也一致收敛，任何连续 $g$ 的两份搬运结果都一致靠近。任取连续 $g$ 逼近 $f$ 于 $L^p$，保面积给
$$
\|f\circ X_j^{-1}-f\circ X^{-1}\|_p
\le 2\|f-g\|_p+\|g\circ X_j^{-1}-g\circ X^{-1}\|_p .
$$
先取 $j\to\infty$ 再改善逼近，得所求。若 $X$ 为恒等而 $X_j$ 在第一坐标平移 $1/j$，取 $f(x,y)=\mathbf1_{(0,\pi)}(x)$。两指示函数在宽度为 $1/j$ 的条带上相差 $1$，故本质上确界距离始终为 $1$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 在同一 $x$ 比较，可把核的主要差写为 $\int[K(x-X_t(b))-K(x-Y_t(b))]\omega_0(b)\,db$。先对 $x$ 积分并用 (15.2)，给 $CH\int\rho(d(X_t(b),Y_t(b)))\,db$；除以 $\mathsf A$ 后用凹性 Jensen，得到 $CH\rho(A(t))$。平均速度差给 $|m-n|$，另一份初值的差通过 $K$ 的 $L^1$ 范数给 $\|K\|_1\|\omega_0-\zeta_0\|_1/\mathsf A$，和为 $\delta$。此处没有观察点从 $X_t(a)$ 移到 $Y_t(a)$ 的误差，因为观察位置一开始就相同。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 取
$$
\omega^m(t,x)=\omega^0(t,x-tm),\quad u^m(t,x)=m+u^0(t,x-tm),\quad
X^m_t(a)=X^0_t(a)+tm\pmod{2\pi}.
$$
平移和卷积交换，所以重建式成立，平移也不改变涡量范数且速度平均确为 $m$。给 $\omega^0$ 的弱式使用测试函数 $\psi(t,y)=\phi(t,y+tm)$；其时间导数多出 $m\cdot\nabla\phi$，还原变量 $x=y+tm$ 后正是 $\omega^m$ 的弱式，初值不变。对流求导得 $\dot X^m_t(a)=m+u^0(t,X^0_t(a))=u^m(t,X^m_t(a))$。流是面积保持同胚的复合，推论 15.3 的唯一性使它成为给定平均漂流的唯一解。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**习题 16.1 解。** 加权中心为原点，总涡强为 $4\pi$，相对距离为 $2$。于是角速度为 $4\pi/(2\pi\cdot 4)=1/2$，从 $d(0)=(2,0)$ 开始逆时针转。代回两个位置得
$$
 z_1(t)=(\cos(t/2),\sin(t/2)),\qquad z_2(t)=-z_1(t).
$$
要让每个有标号的涡同时回到自己的初始位置，相位变动必须是 $2\pi$ 的整数倍，故最小正周期为 $4\pi$；半周期处两者的位置对调而非复原。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**习题 16.2 解。** 总涡强为零，所以 $d=(2,0)$ 恒定。$K(d)=(0,1/(4\pi))$，两个涡的速度均为 $-2\pi K(d)=(0,-1/2)$，因此
$$
 z_1(t)=(1,-t/2),\qquad z_2(t)=(-1,-t/2).
$$
$P=2\pi(z_1-z_2)=(4\pi,0)$ 依然是有定义的守恒向量，却不能除以零总涡强来得到一个中心；两点的普通中点实际也在向下移动。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**习题 16.3 解。** 初始 $M=3$，故 $|z_i-z_j|^2\le 2(|z_i|^2+|z_j|^2)\le6$。初始三个距离都为 $\sqrt3$，当涡强都是 $1$ 时，$-2\pi H=\log(r_{12}r_{13}r_{23})$，故距离乘积始终为 $3\sqrt3$。任取其中一对，另外两个距离的乘积至多为 $6$；把总乘积除过去，得到所选距离至少是 $(3\sqrt3)/6=\sqrt3/2$。证明只用守恒量和不等式，不用实际跑轨道。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**习题 16.4 解。** 令 $\tilde z_i(t)=\lambda z_i(t/\lambda^2)$，其时间导数为 $\lambda^{-1}\dot z_i(t/\lambda^2)$；而 $K(\lambda x)=\lambda^{-1}K(x)$，故右端也缩为原值的 $\lambda^{-1}$ 倍。变换后
$$
 \tilde H=H-\frac{\log\lambda}{2\pi}\sum_{i<j}\Gamma_i\Gamma_j,\qquad
 \tilde M=\lambda^2 M .
$$
位置放大两倍时，若初轨道有正周期，其最小正周期放大四倍。长度更远的同时，诱发速度也更低，因而不是只按长度倍数重标时间。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**习题 16.5 解。** 把 (16.3) 右边重新拆成有序项并移到链式法则的左边，得到
$$
 \sum_i\Gamma_i\,\nabla\varphi(z_i)\cdot
 \left[\dot z_i-\sum_{j\ne i}\Gamma_j K(z_i-z_j)\right]=0 .
$$
固定时刻和目标位置 $z_i$，取光滑截断 $\eta$，使它在该点邻域等于一且支撑不含其余位置。对任意向量 $v$，令 $\varphi(x)=\eta(x)v\cdot(x-z_i)$。于是只有目标项留下，系数 $\Gamma_i\ne0$；随 $v$ 任取，方括号只能为零。每个位置、每个时刻都可如此检验，所以得到 (16.1)。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**习题 17.1 解。** 连续性方程给自诱发项 $\Gamma\iint K(x-y)\cdot\nabla\varphi(x)\,d\mu_t(x)d\mu_t(y)$。交换变量，会把核换成它的负值；将两种写法取平均，得
$$
 \frac{\Gamma}{2}\iint K(x-y)\cdot[\nabla\varphi(x)-\nabla\varphi(y)]\,d\mu_t(x)d\mu_t(y).
$$
有界紧支撑密度确保原式在对角线附近可积；而在平均后的写法里，被积函数绝对值至多是 $\sup\|D^2\varphi\|/(2\pi)$。利用 $\mu_t$ 的质量为一，自诱发总项至多为 $|\Gamma|\sup\|D^2\varphi\|/(4\pi)$，不依赖峰值密度。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**习题 17.2 解。** 外场速度差为 $a(t)J(x-z)$；与 $x-z$ 的内积为零。故定理的微分恒等式给 $\dot I_z=0$，不是仅有上界。同理，在中心矩恒等式里改用 $b$，外场项仍为零，故 $I_b$ 也恒定。外场是仿射场，质心恰满足 $\dot b=c(t)+a(t)Jb$，初始位置由密度的第一矩给定。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**习题 17.3 解。** 取 $r=\sqrt{\epsilon}$，由 (17.1) 得在整个时窗上，球外质量至多为 $e^{2LT}\epsilon$。但这不是支撑界。令 $z_0=0$、$F=0$，取归一化的非负光滑小隆起，中心在原点与 $2e_1$，半径都为 $\epsilon/4$。给第二个隆起质量 $\epsilon^2/16$，其余质量放在第一个。原点中心矩不超过
$$
 \frac{\epsilon^2}{16}+\frac{\epsilon^2}{16}(2+\epsilon/4)^2
 \le\frac{1+(9/4)^2}{16}\epsilon^2
 <\epsilon^2.
$$
远处隆起有正质量，却已经在初始时刻远超 $\sqrt{\epsilon}$。因此相同的矩条件只能控制远区的质量，不能把所有粒子关在对应的球内。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**习题 17.4 解。** 以 $s=r^2/\epsilon^2$ 作径向积分变量，$f_\epsilon(r)\,2\pi r\,dr=3(1-s)^2\,ds$。所以半径 $r\le\epsilon$ 内的质量为 $1-(1-r^2/\epsilon^2)^3$，在 $r=\epsilon$ 正好为一，其后恒为一。对径向分布，质心在原点，平方半径的平均为
$$
 \epsilon^2\int_0^1 3s(1-s)^2\,ds=\epsilon^2/4.
$$
因此例 17.3 的速度式给 $u_\theta(\epsilon)=\Gamma/(2\pi\epsilon)$；边界角速度为 $\Gamma/(2\pi\epsilon^2)$，中心矩却仍很小。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**习题 17.5 解。** 取半径 $\epsilon$ 的光滑非负单位质量径向隆起 $g_\epsilon$，其第一矩为零，二阶矩 $m_\epsilon\le\epsilon^2$。将它平移到题中各中心，再乘给定质量 $c_j$ 后相加。总质量为 $1+1-4-4+7=1$。二阶矩是 $\sum_j c_j(|x_j|^2+m_\epsilon)=8-8+m_\epsilon\to0$，因为平移产生的交叉项积分为零。可是可取一个固定光滑测试函数，在 $2e_1$ 附近恒为一，在其余四个中心附近恒为零。对充分小的 $\epsilon$，它读到的值恰是 $1$，而对原点的点质量读到 $0$。这说明符号抵消可以使二阶读数很小，却不意味着集中。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

对任意方向 $h$，先对模长的平方求导，得到
$$
 DK(w)[h]=\frac{1}{2\pi|w|^2}Jh-\frac{w\cdot h}{\pi|w|^4}Jw
 =\frac{1}{2\pi|w|^2}J(I-2ee^{\mathsf T})h,\qquad e=w/|w|.
$$
右侧两个矩阵因子都正交，所以算子范数恰为 $1/(2\pi|w|^2)$。在 (18.1) 规定的连线内 $|w|\ge d/2$，就得到 $L=2/(\pi d^2)$。但例如点 $w$ 与 $-w$ 远离原点，它们的线段经过原点；不能只核对两端的导数，再假定整条线段有同一个界。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

代入 $d=2$ 得 $L=1/(2\pi)$，而 $G=4\pi$，故 $4LG=8$。各团均方误差至多 $\epsilon^2 e^{8t}$。因为 $\mathbf 1_{\{|x-z_i|\ge r\}}\le |x-z_i|^2/r^2$，相应的质量不超过 $\min\{1,\epsilon^2e^{8t}/r^2\}$。对 Lipschitz 常数为 $1$ 的观测，误差是平均的一次距离所控制，至多 $\epsilon e^{4t}$，不是把均方上界原样代进去。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

对 $\Gamma_i b_i$ 求导，得 $\Gamma_i\sum_j\Gamma_j\iint K(x-y)\,d\mu_i(x)d\mu_j(y)$。对 $j=i$，交换 $x,y$ 使同一个积分变号，故结果为零；对 $j\ne i$，相应的有序 $\,(i,j)$ 与 $\,(j,i)$ 两项在交换变量后也互为相反数。因此每一对的贡献严格抵消，有 $\frac d{dt}\sum_i\Gamma_i b_i=0$。关键是 $K(-w)=-K(w)$，乘积 $\Gamma_i\Gamma_j$ 总是对称，与强度符号无关。两团越近时各项可能大，但不改这一代数抵消。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

记两个独立隆起样本的差为 $\xi$，则 $|\xi|\le2\epsilon^3$。第一团关于零点的均方至多 $\epsilon^6+\epsilon^2(1+\epsilon^2+\epsilon^3)^2$，第二团关于 $e_1$ 的均方至多 $\epsilon^6$，均趋于零。远对的核为 $K(-e_1+\xi)$，与 $K(-e_1)$ 的差一致为 $O(\epsilon^3)$，因为这一区域始终远离零。近对的核为 $K(\epsilon^2e_1+\xi)$。对 $\epsilon\le1/4$，其自 $\epsilon^2e_1$ 起的连线都距零至少 $\epsilon^2/2$，故差的范数不超过 $[2/(\pi\epsilon^4)]2\epsilon^3=4/(\pi\epsilon)$。乘上这个近对的质量 $\epsilon^2$，才得到 $O(\epsilon)$ 的总误差。于是光滑平均核值与第 18.3 节的原子结果 $\epsilon^2 e_2/(2\pi)$ 相差 $O(\epsilon)$，极限仍是零。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

在 $|w|\le\delta/2$ 内令 $K_\delta=0$。在转换环带内，导数的两项由 $|\chi'|\delta^{-1}|K(w)|$ 与 $|\chi|\|DK(w)\|$ 控制，两者分别为 $O(\delta^{-2})$；在外侧确切等于 $DK$，同样有该界。故 $K_\delta$ 在整个平面光滑且 Lipschitz 常数至多 $C_\chi \delta^{-2}$。给定相应修正方程的正则解时，分团自己的核仍用 $K$，原自诱发抵消完整保留；估计不同团时把全局的 $K_\delta$ Lipschitz 界代入原证明，无需支撑分离。但原始互诱的 $K$ 不具有此全局界，且 $C_\chi\delta^{-2}$ 随 $\delta\downarrow0$ 发散，所以这不能直接推出未截断方程的同样结论。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

第一团的质心为 $d_0$，第二团的质心为零，且 $q_1=a^2,q_2=0$。平均两个核值为
$$
 C_{12}=\frac{\mathrm i}{2\pi}\frac12\left(\frac1{d_0+a}+\frac1{d_0-a}\right)
 =\frac{\mathrm i}{2\pi}\frac{d_0}{d_0^2-a^2}.
$$
故当 $a\to0$、$d_0$ 固定时，偏差为 $\mathrm i a^2/(2\pi d_0^3)+O(a^4)$，正是 (19.4) 的二阶项。奇次项全部消失来自这两点的中心对称性，不是一般仅有零均值时的结论。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

四个位移的平方分别为 $a^2,a^2,-a^2,-a^2$，故其平均 $q_1=0$。沿实轴两点的倒数和是 $2d_0/(d_0^2-a^2)$；沿垂直方向两点用共轭后的倒数，和为 $2d_0/(d_0^2+a^2)$。合在一起有
$$
 C_{12}=\frac{\mathrm i}{2\pi}\frac{d_0^3}{d_0^4-a^4}
 =K(d_0)+\frac{\mathrm i a^4}{2\pi d_0^5}+O(a^8).
$$
由于 $0<a<d_0$，精确偏差不为零，首项为四次。这份离散测度只有四重旋转对称，并不是对任意转角都不变。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

同时绕原点旋转时，$\Delta$ 变为 $e^{\mathrm i\theta}\Delta$，而 $q_i$ 变为 $e^{2\mathrm i\theta}q_i$。故 (19.4) 二阶项的分子获得 $e^{-2\mathrm i\theta}$，分母获得 $e^{-3\mathrm i\theta}$；二者相除，结果是乘 $e^{\mathrm i\theta}$，与速度本身的旋转一致。若只旋转第一团而固定两质心，$q_1$ 乘 $e^{\mathrm i\pi}=-1$，$\Delta,q_2$ 均不变。第一团的四极贡献改变符号；当整项还含第二团的四极时，总和不一定整体变号。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

两团绕质心圆对称，且 $r_1+r_2<d_0$，所以整个互相平均的核值恰等于质心间的点值。由 (19.1) 得
$$
 \dot b_1=-\frac{\Gamma_2}{2\pi d_0}e_2,\qquad
 \dot b_2=\frac{\Gamma_1}{2\pi d_0}e_2.
$$
当 $\Gamma_2=-\Gamma_1$，两速度相同。半径只用于保证几何级数一致收敛；由于所有正阶复矩随后都被角向平均消掉，结果的常数项只剩质心间距离。但实际流动可以拉伸圆盘，这一瞬间的等式不是两团永久平移的证明。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

因 $q_1=q_2=0$，(19.4) 中二阶修正消失。对所有支撑点均有 $|W|\le2\epsilon$，故 $|C_{ij}-K(b_i-b_j)|\le64\epsilon^3/(\pi d^4)$。像定理 19.1 一样将质心间点值与参考点的点值比较，得到 $\max_i|\dot b_i-\dot z_i|\le 2LG R+64G\epsilon^3/(\pi d^4)$；结合 $R(0)=0$ 与积分型 Grönwall，
$$
 R(t)\le \frac{32\epsilon^3}{\pi L d^4}(e^{2LGt}-1).
$$
每个时刻的输入项都要使用当下的 $q_i$；若只在初时为零，外部速度中的方向差异可能立即产生非零的二阶矩差，后续便不能再用三阶余项替换全部误差。

</div>

## 第二十章　线性 Couette 的无黏阻尼

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1** 链式法则给
$$
 \partial_y\omega(t,x,y)
 =(\partial_y\omega_{\mathrm{in}}-t\partial_x\omega_{\mathrm{in}})(x-ty,y).
$$
剪切是面积保持变换，所以除以 $t$ 后，范数等于 $\|t^{-1}\partial_y\omega_{\mathrm{in}}-\partial_x\omega_{\mathrm{in}}\|_2$，它因首项趋零而趋于 $\|\partial_x\omega_{\mathrm{in}}\|_2$。由此可以同时有涡量范数守恒、速度衰减、梯度增长。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2** $u=(v(y),0)$ 散度为零，扰动涡量为 $-v'(y)$，只依赖 $y$，所以仅含 $k=0$。它满足 $\partial_t\omega+y\partial_x\omega=0$ 且保持不动；直接在动量方程也有 $y\partial_xu=0$、$u_2=0$，可取常压力。因此 $u$ 的 $L^2$ 范数恒为 $\|v\|_2>0$，不符合均值零子空间的阻尼结论。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3** 将动量方程与 $u$ 点乘后积分。压力项的积分由散度为零及边界条件消失；剪切项 $y\partial_x(|u|^2/2)$ 的积分由 $x$ 周期性消失。剩下
$$
 \frac{\mathrm d}{\mathrm dt}\tfrac12\|u\|_2^2
       =-\int u_1u_2 .
$$
右边来自扰动与背景剪切的交换，不是梯度平方。由 (20.2)，单个模态的交叉项 Fourier 乘子为 $-k\eta/(k^2+\eta^2)^2$，可因谱支撑选择在 $k\eta>0$ 或 $k\eta<0$ 而变符号；同时加入共轭模态保持实值，不改变该乘子的符号。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4** 对 $k=1$、$|\zeta-t_*|\le1$，初始时的平方增益不超过 $1/(1+(t_*-1)^2)$，在 $t_*$ 时分母为 $1+(\zeta-t_*)^2\le2$，平方增益至少为 $1/2$。共轭模态的分母完全相同。由于两次积分使用同一份非零初始涡量频谱，逐点增益的比值下界也给出积分比值下界 $(1+(t_*-1)^2)/2$。这不是黏性的逆转，而是暂态频率向低处对齐。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5** 对两个活跃模态都有 $k^2=4$，故 (20.4) 的右端等于 $\|\omega_{\mathrm{in}}\|_2^2/4$。取平方根，
$$
 \lim_{t\to\infty}t\|u_1(t)\|_2
 =\lim_{t\to\infty}t^2\|u_2(t)\|_2
 =\tfrac12\|\omega_{\mathrm{in}}\|_2.
$$
两个极限系数相同并不表示衰减阶相同，纵向分量多一个 $t^{-1}$ 因子。

</div>

## 第二十一章　Couette 剪切增强耗散

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1** 展开积分为 $t\zeta^2-kt^2\zeta+k^2t^3/3$。对 $\zeta$ 求导 $2t\zeta-kt^2$，故最小在 $\zeta=kt/2$，代回给 $k^2t^3/12$。此时路径 $\zeta-ks$ 在 $s=t/2$ 过零，正负两半互相平衡；若只要求末端为零，选 $\zeta=kt$，积分反而为 $k^2t^3/3$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2** 对 $t>0$，该比值是
$$
 \frac{k^2t+t\zeta^2-kt^2\zeta+k^2t^3/3}{k^2t^3}
   =\frac13+\frac1{t^2}-\frac{\zeta}{kt}
                         +\frac{\zeta^2}{k^2t^2}.
$$
对固定 $k\ne0$，后三项在 $|\zeta|\le R$ 上一致趋零。最坏算子范数要求把频带中心 $\zeta$ 选在 $kt/2$ 附近，随 $t$ 走到无穷，不属于这里固定的频带。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3** 所有乘子模不超过一，故算子范数至多一。在 $k=0$ 上剪切项消失，乘子为 $e^{-\nu\eta^2 t}$。取归一化的频谱全支撑在 $k=0,|\eta|\le\varepsilon$，则输出范数至少为 $e^{-\nu\varepsilon^2t}$；对固定 $t$ 令 $\varepsilon\downarrow0$ 得到下界一。这说明没有均值零限定时，不可能给出严格小于一的统一 $L^2$ 衰减因子。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4** 令 $z=\nu r^3/12$，于是 $\mathrm dr=(12/\nu)^{1/3}z^{-2/3}\,\mathrm dz/3$，所以
$$
 \int_0^\infty e^{-\nu r^3/12}\,\mathrm dr
        =\frac{12^{1/3}}3\Gamma(1/3)\nu^{-1/3}.
$$
用这个积分界给所有 Duhamel 时刻的输入贡献统一上界，确实是 $\nu^{-1/3}F_*$ 的量级；删去线性时间的衰减项，只让积分上界变大。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5** 路径变为 $\eta(s)=\zeta-\alpha k s$，配方给
$$
 \int_0^t(\zeta-\alpha ks)^2\,\mathrm ds
   =t(\zeta-\alpha kt/2)^2+\alpha^2 k^2t^3/12.
$$
和定理 21.1 同样最小化，得到范数 $\exp[-\nu(t+\alpha^2t^3/12)]$。当 $\alpha=0$，固定衰减时标为 $\nu^{-1}$。若 $\alpha$ 固定非零并令 $\nu$ 趋零，则三次项先起主导作用，时标为 $(\nu\alpha^2)^{-1/3}$（常数 $12$ 只改变具体目标的倍数）。若 $\alpha$ 也随 $\nu$ 变化，不能把固定非零的渐近结论无条件照搬，要重新比较指数中的两项。

</div>

## 第二十二章

[返回第二十二章习题](22_couette_resolvent_and_sharp_forced_response.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 固定 $\lambda_0$，对 $e^{-(\lambda-\lambda_0)t}$ 作幂级数展开。在 $|\lambda-\lambda_0|\le R$ 上，各项的算子范数之和由
$$
        e^{(R-\operatorname{Re}\lambda_0)t-\nu k^2(t+t^3/12)}
$$
控制，该函数可积。按范数交换求和和积分后，得到以 $\lambda_0$ 为中心、在每个有限圆盘内收敛的算子值幂级数。一次项给
$$
         R'_k(\lambda_0)=-\int_0^\infty t e^{-\lambda_0t}S_k(t)\,dt .
$$
因 $\lambda_0$ 任意，得到整函数；这里的可微是在算子范数意义下，不只是对每个固定外力的点态可微。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 取外力为 $e^{i\beta t}M_\beta f_0$。由 (22.2)，$R_k(i\beta)M_\beta f_0=M_\beta R_k(0)f_0=M_\beta u_0$。两边范数保持，是因为 $M_\beta$ 为酉算子。对固定 $f_0$ 则应当先代入 $M_\beta^{-1}f_0$，不能漏掉这一步。事实上若 $\beta\ne0$ 且 $R_k(i\beta)f_0=R_k(0)f_0=w$，把两条逆方程相减得 $i\beta w=0$，所以只有 $f_0=0$ 才可能相等。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 由半群积分扔掉三次项，得 $\|R_k(i\beta)\|\le1/(\nu k^2)$. 取正文中的固定归一化 $\phi$，下界为 $1/[\mu(C_\phi+a)]$。乘 $\nu k^2=\mu a$ 后，下界变为 $a/(C_\phi+a)\to1$，上界为一。所有不等式都经 (22.2) 与 $\beta$ 无关，所以也允许 $\beta$ 随 $a$ 改变。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 把 (21.2) 中的输出纵向频率写成 $\xi$ 变量。在缩放时间 $\tau=\mu t$ 中，频移为 $\xi\mapsto\xi+\tau$，吸收指数为 $-a\tau-\int_0^\tau(\xi+r)^2\,dr$。因此 $B_a^{-1}=\int_0^\infty e^{-a\tau}\mathcal S(\tau)\,d\tau$。配方给 $\|\mathcal S(\tau)\|=\exp(-\tau^3/12)$；差的范数至多
$$
        \int_0^\infty (1-e^{-a\tau})e^{-\tau^3/12}\,d\tau
        \le a\int_0^\infty \tau e^{-\tau^3/12}\,d\tau .
$$
后一积分有限。取一个在 $(-1,1)$ 内严格为正、在其余各点非负的紧支光滑 $f$。对 $\xi\in(-1,0)$，存在一整段正时间使 $\xi+\tau\in(-1,1)$，该段的 $\mathcal S(\tau)f(\xi)$ 严格为正，所以极限算子非零。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 设 $u=R_k(i\beta)f$；特解为 $e^{i\beta t}u$，其初值是 $u$。从零初值出发的受迫解
$$
                       \omega(t)=e^{i\beta t}u-S_k(t)u
$$
恰好用齐次项抵消了这个初值。由 (21.4) 的精确范数，差的范数至多 $e^{-\nu k^2(t+t^3/12)}\|u\|_2$。这也可从 Duhamel 中换元，注意 $\int_t^\infty e^{-i\beta r}S_k(r)f\,dr=e^{-i\beta t}S_k(t)u$。

</div>

## 第二十三章

[返回第二十三章习题](23_time_dependent_shear_variance_and_uniform_dissipation.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 此时 $B(r)=br$、$\overline B_{s,s+T}=b(s+T/2)$，所以
$V_{s,s+T}=b^2\int_{-T/2}^{T/2}u^2\,du=b^2T^3/12$。给定非零 $k$，最弱耗散频带中心为 $\zeta=k(\overline B_{s,s+T}-B(s))=kbT/2$；全均值零范数为 $e^{-\nu(T+b^2T^3/12)}$。当 $b=0$ 时中心是零，范数是 $e^{-\nu T}$，只有最小非零横向波数的热耗散。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** $B(r)=\sin r$，积分为 $\cos s-\cos(s+T)$，而平方的积分应从 $\sin^2r=(1-\cos(2r))/2$ 求出。由 $V=\int B^2-(\int B)^2/T$ 得
$$
 V_{s,s+T}=\frac T2-\frac{\sin(2s+2T)-\sin(2s)}4
                  -\frac{[\cos s-\cos(s+T)]^2}{T}.
$$
若 $T=2\pi m$，两个校正项均为零。末端无净频移，此时加进耗散指数的 $V$ 仍为 $T/2$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 对任意 $r,q$，积分剪切率给 $b_0|r-q|\le|B(r)-B(q)|\le b_1|r-q|$。代入 (23.3)；以从大变量一侧积分的方式算得
$$
       \frac1{2T}\int_s^{s+T}\int_s^{s+T}(r-q)^2\,dq\,dr
          =\frac1T\int_0^T\frac{u^3}{3}\,du=\frac{T^3}{12}.
$$
故两个界均成立。取 $T=\tau\nu^{-1/3}$，归一化指数的三次部分介于 $b_0^2\tau^3/12$ 与 $b_1^2\tau^3/12$，热项 $\nu T$ 趋零，并且界独立于起点。因此达到固定比例的衰减所需时间一致为 $\nu^{-1/3}$ 量级。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** $B(r)=br$ 于 $0\le r\le T$，$B(r)=b(2T-r)$ 于 $T< r\le2T$。两个半区间的均值都为 $bT/2$，方差积分各为 $b^2T^3/12$。用 (23.4) 或直接相加得 $V_{0,2T}=b^2T^3/6$，最弱耗散的频带中心为 $\zeta=kbT/2$。虽然 $B(2T)-B(0)=0$，频率路径在中间仍来回经过长为 $|kb|T$ 的区间，所以只要 $b\ne0$，范数就比 $e^{-2\nu T}$ 小。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 从零数据的解为 $\int_0^t S(t,s)f(s)\,ds$，可先用时间分段连续的 $L^2$ 外力推导，再以局部可积的强可测外力作范数积分。用 (23.2) 和给定区间一致界，范数至多
$$
    F\int_0^t e^{-\nu c(t-s)^p}\,ds
       \le F(\nu c)^{-1/p}\int_0^\infty e^{-v^p}\,dv .
$$
最后积分定义 $C_p$，换元 $r=v^p$ 也可写成 $\Gamma(1/p)/p$，其中 $\Gamma(s)=\int_0^\infty e^{-r}r^{s-1}\,dr$。若估计只对 $s=0$ 成立，就不能逐项应用到较晚注入的外力，这也是区间一致性不可省略之处。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 背景涡量 $-U'$ 的纵向梯度是 $-U''$，乘扰动的纵向速度 $-\partial_x\psi$，给 $+U''\partial_x\psi$。所以 $(\partial_t+U\partial_x)(-\Delta\psi)+U''\partial_x\psi=0$。代入正波数模态，有 $-\Delta\psi=-(\phi''-k^2\phi)e^{ik(x-ct)}$；消去共同的 $ik e^{ik(x-ct)}$ 后重新整理得 (24.1)。壁面法向分量为 $-ik\phi e^{ik(x-ct)}$。$k>0$ 时令它为零等价于 $\phi=0$；$k=0$ 时该分量恒为零，壁面不可穿透本身不限制这个模态的流函数边值。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** $U''=6\eta y$ 在通道内取正、负两种值，所以通过 Rayleigh 的符号必要条件。但 $U(0)=0$，取 $U_*=0$ 后
$$
 (U-U_*)U''=6\eta y^2(1+\eta y^2)\ge0
$$
在全通道成立，与 Fjørtoft 条件要求的某处严格为负相矛盾。因此没有所定义的增长模态；不是仅看到拐点就报告失稳。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** $\widetilde U-(c+V_0)=U-c$，且 $\widetilde U''=U''$，故整个微分方程及边界条件不变。两端速度极值各加 $V_0$，半圆圆心的实坐标加 $V_0$，半径不变；$c_r$ 同样加 $V_0$。因 $V_0$ 实，虚部和增长率 $k c_i$ 都不变。这是把所有剖面速度一起平移，不是改变速度差或剪切率。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 取期望，
$$
 \mathbb E[(U-m)(M-U)]
  =(M-\bar U)(\bar U-m)-\operatorname{Var}U .
$$
左端非负，只有当乘积几乎处处为零时取等号。如果 $m<M$，这要求 $U$ 的分布集中于两端值（可以只集中一个，也可以是两点混合）；若 $m=M$，方差当然为零。在本章模态由 $w$ 归一化的分布下，非恒定连续剖面经过中间值的一段开区间，且 $w$ 在那里严格为正，因此乘积的期望严格为正。半圆弧界不会在该类光滑增长模态中取到。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 对给定的范围 $[-2,4]$，$c_r=3$ 给 $c_i^2\le(4-3)(3+2)=5$，即上界 $\sqrt5$。若不指定实部，只用半圆最高点，则上界是 $(4-(-2))/2=3$。任何可能的增长模态都要遵守这些界，但坐标落在界内不保证有非零 $\phi$ 满足 (24.1)，所以不能用来判定存在。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** $g=e^{-k|y-y_0|}$ 的一阶导数在 $y_0$ 左为 $k$、右为 $-k$，故
$$
 g''-k^2g=-2k\delta_{y_0}.
$$
选择 $A_\pm=-[\phi']_{\pm1}/(2k)$（分别对应各自界面），相减就抹去两个跳跃，且差仍连续，因而是全轴上的齐次解 $C_1e^{ky}+C_2e^{-ky}$。右侧衰减迫使 $C_1=0$，左侧衰减迫使 $C_2=0$。这给出唯一表示，没把其他独立的全轴解漏掉。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** $k=1/2$ 时 $D=0,p=e^{-1}$。上半平面根满足 $2kc=ip$，因 $2k=1$ 得 $c=i e^{-1}$，$\sigma=(1/2)e^{-1}$。矩阵第一行 $ip A_- -p A_+=0$，所以 $A_+=i A_-$，两个尾系数模相同，不过相差四分之一周期。它们不是相同相位的两份拷贝。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 写 $\widetilde y=y/a$、$k=a\kappa$、$\widetilde c=(c-U_0)/V$。在物理 Rayleigh 方程里，每个二阶导数带 $a^{-2}$，速度差和速度二阶导数都含 $V$；约去公共因子 $V/a^2$ 后得到原模型及无量纲波数 $k$。所以 $\kappa_* =k_*/a$，物理时间增长率
$$
 \kappa\,\operatorname{Im}c
   =\kappa V\,\operatorname{Im}\widetilde c
   =\frac Va\,\sigma(a\kappa).
$$
$U_0$ 只平移实相速度，对增长率无影响。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 近零处 $Q(k)=e^{-4k}-(2k-1)^2=4k^2+O(k^3)$，故 $\sigma(k)/k\to1$。在截止处 $Q(k_*)=0$，且
$$
 Q'(k_*)=-4[e^{-4k_*}+2k_*-1],
$$
因此 $Q(k)/(k_*-k)\to4[e^{-4k_*}+2k_*-1]$，所求第二个极限是 $\sqrt{e^{-4k_*}+2k_*-1}$。两个极限的平方根都是 (25.2) 的正实根，是从 $0<k<k_*$ 定义的；越过截止，行列式不再给上半平面相速度，不能把虚数结果报告成实增长率。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 逐片求导得 $(U-c)^2F'=(U-c)\phi'-U'\phi$。它的跳跃为 $(U(y_0)-c)[\phi']_{y_0}-[U']_{y_0}\phi(y_0)=0$；再用 $F$ 连续，分片积分的界面边界项相消。也可从 $\operatorname{Im}c=\sqrt{Q(k)}/(2k)$ 直接复核：
$$
 e^{-4k}<1-4k+8k^2=(2k-1)^2+4k^2\qquad(k>0),
$$
因为 $e^{-x}$ 在零处二阶 Taylor 展开的三阶 Lagrange 余项为负。故 $0<Q(k)<4k^2$，虚部严格小于一，与速度区间的半圆相符。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1　解。** $U\equiv U_0$ 时 $\bar U=U_0$、$f=0$，所以 $C=0$ 且截面问题的唯一零均值解为 $\chi=0$。式 (26.4) 给 $D_{\rm eff}=D_\parallel$。又 (26.1) 直接化为 $X_t=U_0t+\sqrt{2D_\parallel}\,W_t$，因此对所有时刻方差即为 $2D_\parallel t$，不必等到长时。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2　解。** $\bar U=U_0$、$f(y)=\gamma y$，积分 $-D_\perp\chi''=\gamma y$ 并给两端零导数，得
$$
 \chi'(y)=\frac{\gamma}{2D_\perp}(a^2-y^2).
$$
从而 $D_\perp\langle(\chi')^2\rangle=\gamma^2 a^4(1-2/3+1/5)/(4D_\perp)=2\gamma^2 a^4/(15D_\perp)$。增量只含 $\gamma^2$，所以反转剪切方向不改变弥散系数。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3　解。** 两个 $e_n$ 都零均值且在均匀测度下平方平均为一，因此 $\langle f^2\rangle=A^2$ 一样。其相关函数分别是 $A^2e^{-D_\perp\lambda_1 t}$ 与 $A^2e^{-9D_\perp\lambda_1 t}$，故增强分别为 $A^2/(D_\perp\lambda_1)$ 与 $A^2/(9D_\perp\lambda_1)$。第三个模态的混合时间只有第一个的 $1/9$，同样大小的初始速度方差保留得更短。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4　解。** 由给出的 $\chi'$，有
$$
 D_\perp\langle(\chi')^2\rangle
 =\frac{U_m^2 a^2}{9D_\perp}\left(\frac13-\frac25+\frac17\right)
 =\frac{8U_m^2 a^2}{945D_\perp}.
$$
又 $U_m=(3/2)\bar U$、$a=(2a)/2$，将中心速度和半宽换成平均速度和全宽，得到 $\bar U^2(2a)^2/(210D_\perp)$。若两方向分子扩散都等于 $D$，总系数仍应在这个增量上加纵向的 $D$，不是只保留由剪切产生的一项。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5　解。** 因 $\lambda_n\ge\lambda_1>0$ 且 $f_n^2\ge0$，
$$
 D_{\rm eff}-D_\parallel
 =\frac1{D_\perp}\sum_{n\ge1}\frac{f_n^2}{\lambda_n}
 \le\frac1{D_\perp\lambda_1}\sum_{n\ge1}f_n^2
 =\frac{\langle f^2\rangle}{D_\perp\lambda_1}.
$$
区间的非零谱严格递增；非零 $f$ 要达等号，必须所有 $n>1$ 的系数为零。因此 $f$ 恰为第一余弦模态的某个非零实倍数。$f=0$ 时也平凡地取等号。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1　解。** 当 $\eta>0$，
$$
 \int_0^t(t-s)e^{-\eta s}ds
  =\frac{t}{\eta}-\frac{1-e^{-\eta t}}{\eta^2}.
$$
例如先对 $t$ 求导，右边与左边导数同为 $(1-e^{-\eta t})/\eta$，且零点值一致。代入各余弦项后，所有线性项加上直接分子扩散正好是 $2D_{\rm eff}t$，余下即 (27.4) 的负项。每个 $1-e^{-\eta_n t}$ 在 $[0,1]$ 内，且 $\eta_n\ge\eta_1$，故
$0\le2D_{\rm eff}t-\operatorname{Var}X_t\le2\sum f_n^2/\eta_1^2=2\langle f^2\rangle/\eta_1^2$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2　解。** 由上一章 $\chi'=\gamma(a^2-y^2)/(2D_\perp)$。零均值的原函数为
$$
 \chi(y)=\frac{\gamma}{2D_\perp}\big(a^2y-y^3/3\big),
$$
因为它是奇函数。导数在区间内有固定符号（或恒零），所以 $\|\chi\|_\infty=|\gamma|a^3/(3D_\perp)$，端点差的绝对值始终不超过 $2|\gamma|a^3/(3D_\perp)$。这项用 $\sqrt t$ 归一时随时间消失。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3　解。** 对任意固定 $D_\perp>0$，剪切贡献由 (27.4) 只线性增长，先除以 $t^2$ 再让 $t\to\infty$ 得零；继续让 $D_\perp\downarrow0$ 仍为零。反过来，固定 $t>0$，由 $\sum f_n^2<\infty$ 及 (26.3) 的支配收敛，$C(s)\to\langle f^2\rangle$，并可在 (26.2) 的积分内取极限。剪切贡献于是趋向 $2\langle f^2\rangle\int_0^t(t-s)ds=\langle f^2\rangle t^2$。先除以 $t^2$ 后再让 $t\to\infty$，极限仍为 $\langle f^2\rangle>0$，两次序不同。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4　解。** 令 $x=\eta_n t$，由 (27.4) 剪切贡献恰等于
$$
 \frac{2A^2}{\eta_n^2}(x-1+e^{-x}).
$$
当 $x\ll1$，括号为 $x^2/2+O(x^3)$，主项为 $A^2t^2$。当 $x\gg1$，括号为 $x-1+O(e^{-x})$，主项为 $2A^2 t/\eta_n$，还有固定负偏移 $-2A^2/\eta_n^2$。过渡由横向混合时间 $1/\eta_n$ 控制。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5　解。** 两个鞅项的期望为零，因为积分被积函数有界，故 (27.1) 给
$\mathbb E X_t-\bar U t=\mathbb E\chi(Y_0)-\mathbb E\chi(Y_t)$。绝对值至多为 $2\|\chi\|_\infty$。这个有界偏移除以 $t$ 会趋零，所以长期速度仍为 $\bar U$；但非均匀投放下，两条 $\chi$ 的期望在有限时间一般不相等，实际有限时间均值不必恰好为 $\bar U t$。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** 写 $s_h=\sqrt{gh}$，由质量方程得 $(\partial_t+u\partial_x)s_h=-s_hu_x/2$，动量方程给 $(\partial_t+u\partial_x)u=-2s_h(s_h)_x$。用二式加减得 $(\partial_t+(u\pm s_h)\partial_x)(u\pm2s_h)=0$。令 $u-2s_h=-2c_0$，右行速度就是 $3s_h-2c_0$；在 $h=h_0+\eta$ 处展开给 $c_0+3c_0\eta/(2h_0)+O(\eta^2)$。若只展开 $s_h$，一阶系数为 $c_0/(2h_0)$，缺少由背景流速 $u=2(s_h-c_0)$ 带来的另两份。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** $\beta/(c_0h_0^2)=(1-3B)/6$，三个值依次为 $1/6,\ 1/12,\ -1/12$。在前两种情形，局域行波要求 $s>0$，且振幅 $3s/\alpha>0$，是比 $c_0$ 快的隆起；第三种要求 $s<0$，为比 $c_0$ 慢的凹陷。这里速度比较特指相对于水渠的同一个长波速度参考。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** 令 $x=kh_0$。在 $B=1/3$ 时，
$$
 (\omega/(c_0k))^2=(1+x^2/3)\frac{\tanh x}{x}
  =1+(2/15-1/9)x^4+O(x^6)=1+x^4/45+O(x^6).
$$
开平方有 $\omega/(c_0k)=1+x^4/90+O(x^6)$，第一修正为 $\omega$ 中的 $+c_0h_0^4k^5/90$。式 (28.3) 的线性项只有一阶和三阶空间导数，不能生成这个五次波数项；其三阶系数此时确为零。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** 非零衰减剖面必须在有限位置取 $|Q|$ 的正最大值，那里 $Q'\!=0$。由一阶积分得 $Q=3s/\alpha$，若 $s=0$ 与最大值非零矛盾。若 $s/\beta<0$，非零剖面在有限处不能穿过 $Q=0$（否则也有 $Q'=0$，唯一性推出恒零）。因此远端小而非零的 $Q$ 必须满足 $(Q'/Q)^2=s/\beta-(\alpha/(3\beta))Q$，右端在远端趋于负数，矛盾。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 给定的参数产生 $Q(\xi)=\frac12\operatorname{sech}^2(\xi/4)$。取半高需 $\cosh(|\xi|/4)=\sqrt2$，所以全宽为 $8\operatorname{arcosh}(\sqrt2)$。若 $s=1$，中心振幅为 $1$，是原来的两倍，新的全宽为 $4\sqrt2\operatorname{arcosh}(\sqrt2)$，即原来的 $1/\sqrt2$。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解。** 用 $y=\sqrt c\,x/2$，
$$
 M(Q_c)=\tfrac12\frac{c^2}4\frac{2}{\sqrt c}
                  \int_{\mathbb R}\operatorname{sech}^4 y\,dy
             =c^{3/2}/3.
$$
驻值条件里的导数是对剖面的变分导数。将它与 $\partial_c Q_c$ 配对，得到标量关系 $\frac d{dc}E(Q_c)=-c\,\frac d{dc}M(Q_c)=-c^{3/2}/2$。当 $c\downarrow0$，$Q_c\to0$ 于 $H^1$，所以 $E(Q_c)\to0$；积分给 $E(Q_c)=-c^{5/2}/5$。速度不同的波是不同的解，守恒只说沿每条解 $E$ 不随演化时间变化。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解。** 设 $e(y)=\operatorname{sech}^3 y$，由 $e'=-3e\tanh y$ 得 $e''=9e-12e\operatorname{sech}^2 y$，故 $[-\partial_y^2+4-12\operatorname{sech}^2 y]e=-5e$。乘回 $c/4$，本征值为 $-5c/4$。$e(y)$ 处处正、没有节点；$Q_c'$ 恰经过一个零点，对应 Sturm 排序的第二个特征值 $0$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解。** 按负本征向量和正谱子空间分解，$B_c(v,w)=-\ell a d+B_c(v_+,w_+)$。为零时，平方并在正谱形式内用 Cauchy–Schwarz：
$$
 (\ell a d)^2\le B_c(v_+,v_+)B_c(w_+,w_+).
$$
除以 $\ell a^2>0$ 即得 $\ell d^2\le r B_c(v_+,v_+)$。普通内积条件 $\langle v,w\rangle=0$ 对应的是 $ad+\langle v_+,w_+\rangle=0$，并不等于带谱权重的式子。几何上的约束来自 $\langle v,Q_c\rangle=0$，$Q_c=L_cw$，所以正确的相消恰是在二阶变分形式中发生。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解。** 展开质量等式得 $\langle Q_c,v\rangle=-\|v\|_2^2/2$，故
$$
 \tilde v=v+\frac{\|v\|_2^2}{2\|Q_c\|_2^2}Q_c .
$$
二者相差的 $H^1$ 范数为 $O(\|v\|_{H^1}^2)$；由于 $\langle Q_c,Q_c'\rangle=0$，投影也保留对平移模的正交。二次型差是 $B_c(v+\tilde v,v-\tilde v)$，由其在 $H^1$ 上的有界性估为 $O(\|v\|_{H^1}^3)$。故投影只在三阶余量中改变能量，不能破坏领先的二阶下界。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解。** 匹配条件为 $c_*^{3/2}/3=c^{3/2}/3+\delta$，所以
$$
 c_*=(c^{3/2}+3\delta)^{2/3}
     =c+\frac{2\delta}{\sqrt c}+O(\delta^2).
$$
整体平移保持平方积分不变，给 $\delta=0$，故 $c_*=c$ 严格成立。平移改变的是位置，不是用质量确定的速度参数。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

用 $\tau=e^h$，$\tau_x/\tau=h_x$，$\tau_{xx}/\tau=h_{xx}+h_x^2$，$\tau_{xxx}/\tau=h_{xxx}+3h_xh_{xx}+h_x^3$，以及
$$
 \tau_{xxxx}/\tau=h_{xxxx}+4h_xh_{xxx}+3h_{xx}^2
                       +6h_x^2h_{xx}+h_x^4 .
$$
代入 (30.1)：$h_xh_{xxx}$ 的系数是 $4-4=0$，$h_x^2h_{xx}$ 的系数是 $6-12+6=0$，$h_x^4$ 的系数是 $1-4+3=0$，而 $h_{xx}^2$ 的系数为 $3+3=6$。又 $\partial_x(6h_{xx}^2)=12h_{xx}h_{xxx}$，乘二后等于 $6uu_x$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

各指数项与常数项的配对各自满足色散式；剩下的有序配对 $(\theta_1,\theta_2)$ 及反向，所以双线性左侧等于
$$
             -6 k_1k_2(k_1-k_2)^2 e^{\theta_1+\theta_2},
$$
处处严格为负。将它除以 $2\tau^2$ 得 $h_{xt}+h_{xxxx}+6h_{xx}^2$；对固定 $t$，该值在 $x\to-\infty$ 时趋零，且在有限 $x$ 处为负，故不是 $x$ 的常数。其 $x$ 导数便不可能恒为零；这由原方程的残差等于其 $2\partial_x$ 直接排除了 KdV 解。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

速度分别为 $16,4$，振幅分别为 $8,2$。$\gamma=(2/6)^2=1/9$，故快波前移 $(\log9)/4$，慢波后移 $(\log9)/2$。后一支波的位移绝对值是前者的两倍，虽然它的振幅更小。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

固定 $(x,t)$ 时，$\gamma\to0$；在紧的时空区域，包含 $\gamma$ 的项及任意固定阶导数也一致趋零。因此
$$
 \tau \longrightarrow 1+(e^{-k\xi_1}+e^{-k\xi_2})e^{k(x-k^2t)}
                      =1+e^{k(x-k^2t-\xi_{\rm eff})},
 \qquad
 \xi_{\rm eff}=-k^{-1}\log(e^{-k\xi_1}+e^{-k\xi_2}) .
$$
对数的分母始终至少为一，故 $u$ 一致趋向中心为 $k^2t+\xi_{\rm eff}$ 的单波。两组位移先令 $|t|\to\infty$、给定不同速度才定义；当速度差趋零时，分开两支波所需的时间不能按原来的有界范围统一控制。自然不能把这两种极限交换。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

速度 $k^2$ 的波积分为 $(k^2/2)(2/k)\int_{\mathbb R}\operatorname{sech}^2 z\,dz=2k$。因此 $2k_1\Delta_1+2k_2\Delta_2=0$，虽然两处位移各自不为零。另一方面，KdV 可写 $u_t=-\partial_x(3u^2+u_{xx})$；在能微分积分且边界项消失的衰减条件下，
$$
      \frac{d}{dt}\int_{\mathbb R}xu\,dx
                      =\int_{\mathbb R}(3u^2+u_{xx})\,dx
                      =3\int_{\mathbb R}u^2\,dx .
$$
这个一阶矩一般不是守恒量；上面的相移抵消说的是两支渐近轨迹截距的加权改变量。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

非零的几项对易子为
$$
\begin{aligned}
 [-4D^3,-u]&=12u_xD^2+12u_{xx}D+4u_{xxx},\\
 [-6uD,-D^2]&=-12u_xD^2-6u_{xx}D,\\
 [-3u_x,-D^2]&=-6u_{xx}D-3u_{xxx},\\
 [-6uD,-u]&=6uu_x .
\end{aligned}
$$
其余为常系数项之间或乘法项之间的对易子，各为零。二阶与一阶系数分别合成 $12-12=0$ 和 $12-6-6=0$；零阶合成 $u_{xxx}+6uu_x$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

$\psi(x)=\sqrt{\kappa/2}\,\operatorname{sech}(\kappa(x-a))$。因为 $\int\operatorname{sech}^2(\kappa(x-a))\,dx=2/\kappa$（积分跨整条实线），故其平方积分为一。$A^*\psi=0$，由 $AA^*=\widetilde L+\kappa^2$ 得 $\widetilde L\psi=-\kappa^2\psi$。若另有负本征值 $\lambda\ne-\kappa^2$，则 $A^*\psi_\lambda$ 非零，并且是自由算子在 $\lambda$ 的平方可积态；但自由算子 $\int |v_x|^2\,dx$ 的二次型非负，矛盾。同能量的其他解也不能给出另一个独立束缚态，因为 $\ker A^*$ 只由 $1/f$ 生成。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

把 $A=D-\kappa\tanh(\kappa(x-a))$ 作用于 $e^{ikx}$，所求解是
$$
             e^{ikx}\,\frac{ik-\kappa\tanh(\kappa(x-a))}{ik+\kappa}.
$$
向左端 $\tanh\to-1$，前向分量系数为一，后向分量为零；向右端 $\tanh\to1$，系数为 $(ik-\kappa)/(ik+\kappa)$。从 $k\to\infty$ 连续取趋零的相位，正实 $k$ 上它为 $2\arctan(\kappa/k)=2\kappa/k+O(k^{-3})$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

$g/\cosh\alpha=a-b\tanh\alpha\tanh\beta\ge a-b>0$，所以无零点；在两端 $\tanh\alpha\tanh\beta\to1$，$g$ 像 $(a-b)\cosh\alpha$ 指数增长。积 $f_bg$ 里 $e^{\alpha+\beta}$ 和 $e^{\alpha-\beta}$ 的系数分别是 $(a-b)/4$ 和 $(a+b)/4$。提出 $(a-b)e^{-\alpha-\beta}/4$ 后，单指数项均乘 $r^{-1}$。把 $2\alpha-\log r$ 写成 $2a(x-4a^2t-\xi_1)$，给出 $\xi_1=z_a+(\log r)/(2a)$；同理 $\xi_2=z_b+(\log r)/(2b)$。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

辅助算子是 $-D^2-2\kappa^2\operatorname{sech}^2(\kappa x)$，唯一负本征值 $-\kappa^2$。行波能量 Hessian 则为
$$
        L_c=-D^2+4\kappa^2-12\kappa^2\operatorname{sech}^2(\kappa x).
$$
令 $w=\operatorname{sech}^3(\kappa x)$；$w'/w=-3\kappa\tanh(\kappa x)$，故 $w''/w=9\kappa^2-12\kappa^2\operatorname{sech}^2(\kappa x)$，直接得 $L_cw=-5\kappa^2 w$。$w>0$，由一维节点定理是最低态；第二十九章证明 Hessian 仅有一道负方向。这里两种不同的负特征值不矛盾：前者是辅助散射势的运动标签，后者来自围绕行波对能量求二阶变分。

</div>

## 第三十二章

[返回第三十二章](32_miura_transform_signs_and_kink_to_soliton.md#习题)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

两式之和是 $2q^2$，求导得 $4q q_x$；两式之差是 $2q_x$，因此 $(V_++V_-)_x=2q(V_+-V_-)$. 在差不为零的区间，$q=(V_++V_-)_x/[2(V_+-V_-)]$。当差为零，分子也为零，这条商式不提供 $q$。例如两份势都等于常数 $c>0$ 时，$q=\sqrt c$ 或 $q=-\sqrt c$，两者的导数都为零。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

取反 $q$ 交换 $V_+$ 与 $V_-$，所以此时 $L_+$ 承载原来的势阱和零模。令 $\zeta=x+2\kappa^2t-x_0$，则
$$
 f(x)=\sqrt{\kappa/2}\,\operatorname{sech}(\kappa\zeta).
$$
用 $\int_{\mathbb R}\operatorname{sech}^2(\kappa\zeta)\,dx=2/\kappa$ 即知范数为一。原方程里的因子零能级在消掉常背景 $\kappa^2$ 后降至 $-\kappa^2$，坐标平移不会改变能级。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

周期情形积分直接给 $-cL=\int_0^L q^2\,dx+q(L)-q(0)=\int_0^L q^2\,dx\ge0$，矛盾。实线上若存在全局光滑的 $q$，(32.3) 使 $-\partial_x^2-c$ 在紧支撑试验函数上的二次型非负。任取非零 $\chi\in C_c^\infty(\mathbb R)$，令 $f_R(x)=\chi(x/R)$，则
$$
 \int_{\mathbb R} (|f_R'|^2-c|f_R|^2)\,dx
 =R^{-1}\|\chi'\|_2^2-cR\|\chi\|_2^2<0
$$
在足够大的 $R$ 成立。故不存在所要求的全局光滑逆；这并不否定局部初值存在。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

$\mathcal K(V)=0$ 蕴含 $V_t=(3V^2-V_{xx})_x$，故 $\int V$ 不变。又
$$
 \frac{d}{dt}\int V^2
 =12\int V^2 V_x-2\int V V_{xxx}=0;
$$
前一项是全导数，后一项积分分部后为 $\int V_x V_{xx}$ 的倍数，同样是全导数。用 $V_\pm$，周期积分使 $\int q_x=0$、$\int q^2 q_x=0$。于是这两条守恒量变成 $\int q^2$ 和 $\int(q_x^2+q^4)$。推导不要求两份 Miura 像是同一份势。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

令 $R(x,t)=\mathcal M(q)(x,t)$。由 (32.2)，$R_x+2qR=0$，所以
$$
 R(x,t)=R(0,t)\exp\!\left(-2\int_0^x q(y,t)\,dy\right).
$$
若该时刻的平均 $m(t)=L^{-1}\int_0^L q$ 不为零，一周乘子 $e^{-2Lm(t)}$ 不等于 $1$，周期的 $R$ 只能为零。又 $\int_0^L R=Lm'(t)$，因为 $-6q^2q_x+q_{xxx}$ 是空间全导数。于是所有时刻都有 $m m'=0$：平均非零时 $R=0$，平均为零时该乘积自动为零。因此 $m^2$ 在连通时间区间上恒定，连同 $m$ 的连续性推出 $m$ 也恒定。平均恒为零的情形中，$\int_0^L R=0$，而 $R$ 等于一个严格正函数乘 $R(0,t)$，只有系数为零才能使积分为零。故此时也有 $\mathcal M(q)=0$。

</div>

## 第三十三章

[返回第三十三章](33_periodic_miura_inverse_via_positive_floquet_solutions.md#习题)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

取
$$
 q_0=\phi'/\phi=-a k\sin(kx),\qquad
 V=E_*+\phi''/\phi
   =E_*-a k^2\cos(kx)+a^2 k^2\sin^2(kx).
$$
它保证 $H\phi=E_*\phi$；且 $H-E_*=(\partial_x+q_0)(-\partial_x+q_0)$ 非负，所以其能量没有低于 $E_*$ 的本征值，故确实是基态。在等号处，任何周期 Miura 逆都必须让 $-\phi'+q\phi=0$，因此 $q=q_0$。如果 $a=0$，这也回到常势阈值的零解。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

$c=V_*-\lambda>0$，$w''=cw$，第二变量 $z=w'$。记 $\eta=\sqrt c$，则
$$
 T_c=\begin{pmatrix}
 \cosh(\eta L)& \sinh(\eta L)/\eta\\
 \eta\sinh(\eta L)&\cosh(\eta L)
 \end{pmatrix}.
$$
本征值 $e^{\pm\eta L}$ 对应 $w=e^{\pm\eta x}$。它们严格为正，所以对数导数恰为两个常数 $\pm\eta$，同平均公式 $\pm L^{-1}\log\rho_+$ 一致。该矩阵在 $c\to0$ 时趋于 $\begin{pmatrix}1&L\\0&1\end{pmatrix}$，不可把两个不同本征向量延续成两条独立的阈值逆像。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

$T_c$ 的右上元严格正，第一分量为零的非零向量不可能是本征向量。将首分量选正后，按定理证明，$w(0)$、$w(L)=\rho_-w(0)$ 都正，而 $(pw')'=cpw$ 不允许中间有两个零点，故 $w>0$。此时 $z'=cpw>0$，且 $z(L)=\rho_-z(0)$，所以 $(\rho_--1)z(0)>0$，即 $z(0)<0$。因 $z(L)=\rho_-z(0)<0$ 且 $z$ 递增，整周期都有 $z<0$，从而 $w'=z/p<0$。移过任意整数个周期，$w,z$ 只是乘同一个正因子 $\rho_-^j$，此结论延伸到全线。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

当 $c=0$ 时，$T_0=\begin{pmatrix}1&I_-\\0&1\end{pmatrix}$。当 $m$ 很小，(33.5) 给 $c=O(m^2)$，故 $T_c=T_0+O(m^2)$。用 $\rho=e^{mL}$ 与 $w(0)=1$，本征向量第一行给
$$
 z(0)=\frac{e^{mL}-(T_c)_{11}}{(T_c)_{12}}
     =\frac{m L}{I_-}+O(m^2).
$$
初值接近 $(1,0)$，由积分方程在 $[0,L]$ 上一致有 $w=1+O(m)$、$z=z(0)+O(c)$。对 $\psi=\phi_0 w$ 取对数导数，得 $q-q_0=z/(pw)=m L/(I_-p)+O(m^2)$。首项平均的积分是 $m I_-/I_-=m$，与定理吻合。由于首项权重与 $p$ 成反比，差别在基态幅度小的局部更明显。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

左式取等要求 $\delta=q-q_0$ 为常数乘 $p^{-1}$，且 $m\ne0$ 使这个常数非零。这时 $(p\delta)'=0$，Riccati 差式变成 $\delta^2=c$；$p>0$ 且 $p\delta$ 是非零常数，只能有 $p$ 常数，进一步 $\phi_0$ 常数、$V=E_0$。

右式取等要求 $f$ 是最低本征态，故 $f$ 与 $\phi_0$ 成正比。将它送回 $-f''-2mf'+Vf=E_0 f$，用基态方程相减，得 $2m f'=0$；因此同样是常数基态、常势。反过来在常势上 $I_+I_-=L^2$，且由习题 33.2 的常势解有 $c=m^2$，两边均取等。

</div>

## 第三十四章

[返回第三十四章](34_periodic_kdv_floquet_monodromy_and_isospectral_flow.md#习题)

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

记 $a=V-E,\ b=2V+4E,\ c=ba-V_{xx}$。直接相乘得
$$
 [X,B]=
 \begin{pmatrix}c-ba&2V_x\\-2aV_x&ab-c\end{pmatrix}
 =\begin{pmatrix}-V_{xx}&2V_x\\-2(V-E)V_x&V_{xx}\end{pmatrix}.
$$
在 $-B_x$ 中，对角两项和右上项恰好抵消上述位置的系数。剩下左下项 $V_t-c_x-2(V-E)V_x$。因 $c_x=(4V+2E)V_x-V_{xxx}$，其中的 $E$ 项与后项抵消，得到 $V_t-6VV_x+V_{xxx}$。所以零曲率条件恰等价于第 34.1 节的演化方程。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

解 $T_t=B(0,t,E)T$，初始取 $I$。由 $\operatorname{tr}B=0$ 和行列式微分，$\det T$ 恒为一。从 (34.7) 直接微分 $T^{-1}MT$，导数为零。故每个时刻 $M-I$ 都与初始 $M-I$ 相似，乘子 $1$ 的本征空间维数保持为一。严格周期振幅的初始数据须在这个核里，所以仍只有一条振幅线。初始若 $M=I$，则共轭后仍为 $I$，任意初始数据都会给严格周期振幅，维数是二。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

Cayley–Hamilton 关系为 $M^2-2\Delta M+I=0$，取半迹得 $\Delta_{2\ell}=2\Delta^2-1$。对实 $\Delta$，$|2\Delta^2-1|\le1$ 当且仅当 $|\Delta|\le1$，整线谱不变。若 $\Delta=0$，$M^2=-I$；每个初始数据走两圈都会换号。这是双倍周期下标记为反周期的双解点，不是在原来允许的能量区间里凭空出现的新谱隙。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

$X$ 此时是常矩阵，$M=e^{\ell X}$，而 $X^2=(V_*-E)I$。逐项求指数的半迹得
$$
 \Delta(E)=
 \begin{cases}
 \cos(\ell\sqrt{E-V_*}),&E>V_*,\\
 1,&E=V_*,\\
 \cosh(\ell\sqrt{V_*-E}),&E<V_*.
 \end{cases}
$$
故谱为 $[V_*,\infty)$。在 $E<V_*$ 时，两条严格正解可取 $e^{\pm x\sqrt{V_*-E}}$，乘子是 $e^{\pm \ell\sqrt{V_*-E}}$；它们的对数导数正是第 33 章的两个常数逆像。指数衰减只能选一个方向，这两条都不是整线的有界 Bloch 振幅。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

从 $a$ 送到 $a+\ell$ 的矩阵是 $F(a+\ell)F(a)^{-1}=F(a)M F(a)^{-1}$。对新势 $V(x+a)$，归一化基解是 $\widetilde F(x)=F(x+a)F(a)^{-1}$，因此它的传递矩阵正是上式，共轭关系保留乘子。若 $M v=\rho v$，平移后的本征向量可取 $F(a)v$，通常并不等于 $v$。因此乘子相同只说经过一圈的缩放相同，不说在给定的坐标原点有同样的振幅与导数。

</div>

## 第三十五章

[返回第三十五章](35_cnoidal_kdv_lame_one_gap_and_commuting_operator.md#习题)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

$V_m'=4m\,s c d$，平方后用 $s^2=V_m/(2m),\ c^2=1-s^2,\ d^2=1-ms^2$，得 $\tfrac12(V_m')^2=V_m(2m-V_m)(2-V_m)$。微分并在非转向点约去 $V_m'$，得第二式；其余点由连续性成立。再微分得 $V_m'''=[6V_m-4(1+m)]V_m'$，故 $v=4(1+m)$。物理水面 $u=-V_m$ 在 $x=0$ 的波峰随 $x+vt=0$ 移动，即 $x=-vt$ 模 $\ell$，向负方向平移。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

依次微分 $s'=cd,\ c'=-sd,\ d'=-msc$，并消去 $c^2=1-s^2,\ d^2=1-ms^2$，得
$$
 s''=-(1+m)s+2ms^3,\qquad
 c''=(2ms^2-1)c,\qquad
 d''=(2ms^2-m)d .
$$
代入 $-\partial_x^2+2ms^2$ 恰得 $1+m,1,m$ 三个本征值。平移 $\ell=2K$ 相当于 $\phi$ 增加 $\pi$。$s,c$ 因此换号，$d$ 保号；对应恒等式对任意 $x$ 成立，微分后导数也满足同一符号关系。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

此时 $v=6,\ V_m''(0)=2$，所以
$$
 N(0,E)=\begin{pmatrix}0&4E-6\\-E(4E-6)-2&0\end{pmatrix},\qquad
 \det N=16(E-\tfrac12)(E-1)(E-\tfrac32).
$$
四个能量的行列式依次是 $-12,3/4,-3/4,12$。迹为零，行列式负时特征值为一正一负的实数，行列式正时为共轭纯虚数。在 $E=0$ 能量低于第一带；在 $3/4$ 位于下带内部；在 $5/4$ 位于唯一的有限隙；在 $2$ 位于上带。负行列式对应的能量确实不在谱内，还使用了引理 35.1 排除 $M=\pm I$，不能只用本表省略这一步。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

设 $\kappa=n\pi/\ell$。基本解是 $y_1=\cos(\kappa x)$ 和 $y_2=\sin(\kappa x)/\kappa$，从它们与导数在 $\ell$ 的值读出 $M=(-1)^n I$。交叉积积分为零，故 $G=\operatorname{diag}(\ell/2,\ell/(2\kappa^2))$、$\det G=\ell^2/(4\kappa^2)$。直接对 $\cos(\ell\sqrt{E_n+\delta})$ 展开，以 $\ell\sqrt{E_n+\delta}=n\pi+\ell\delta/(2\kappa)+O(\delta^2)$ 得
$$
 \Delta(E_n+\delta)=(-1)^n\left[1-\frac{\ell^2}{8\kappa^2}\delta^2+O(\delta^3)\right],
$$
与引理一致。对 $E=0$，基本解为 $1,x$，一周期矩阵 $\begin{pmatrix}1&\ell\\0&1\end{pmatrix}$ 不等于 $I$，只有常数解周期；判别式的开头是 $1-\ell^2 E/2+O(E^2)$，谱只在一边。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

令 $\widetilde u(x,t)=u(x-6\beta t,t)+\beta$。$\widetilde u_t=u_t-6\beta u_x$，而 $6\widetilde u\widetilde u_x=6uu_x+6\beta u_x$，相加恰好抵消新增项，三阶导也只挪动自变量。取 $\beta=2m$ 后，
$$
 \widetilde u(x,t)=2m\,\operatorname{cn}^2\big(x-4(2m-1)t\,|\,m\big).
$$
这既平移原势，又给辅助势 $\widetilde V=-\widetilde u$ 加常数 $-2m$。平移不改谱；加常数将三条边各减 $2m$，故新带边是 $-m,1-2m,1-m$。带间距离不因选择零刻度而变。

</div>
<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1　解。** 平移后总环量 $G$ 不变，$P'=P+Ga$，而 $M'=M+2a\cdot P+G|a|^2$。故 $GM'-|P'|^2=GM+2Ga\cdot P+G^2|a|^2-|P|^2-2Ga\cdot P-G^2|a|^2=GM-|P|^2$。若 $G=0$，$S=-|P|^2$，即使各位置平移也不变。这时不能再用 $P/G$ 当作中心。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2　解。** $b_1=5,b_2=1,b_3=4,A=1$。由 (36.1) 得 $\dot b_1=3/(2\pi)$、$\dot b_2=1/(5\pi)$、$\dot b_3=8/(5\pi)$。此时 $S=-2b_1-b_2+2b_3$，所以 $\pi\dot S=-3-1/5+16/5=0$。能量导数去掉公共因子 $-1/(4\pi)$ 后是 $-2\dot b_1/5-\dot b_2+2\dot b_3/4=(-3/5-1/5+4/5)/\pi=0$，与守恒一致。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3　解。** 三条边均为一，$G=1+1-2=0$，且 $P=(0,0)+(1,0)-2(1/2,\sqrt3/2)=(0,-\sqrt3)$。由命题 36.3，三个点速度相同，均为 $-JP/(2\pi)=(-\sqrt3/(2\pi),0)$。这是刚性平移，边长不变；因为权重之和为零，定义中心所需的分母 $G$ 为零，并不存在该形式的环量加权中心。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4　解。** 全部 $\Gamma_i=1$ 时，$S=b_1+b_2+b_3=S_0$，且 $-4\pi H=\log(b_1b_2b_3)$，故乘积 $C>0$ 也常定。给定 $b_1$ 后，$b_2,b_3$ 是 $t^2-(S_0-b_1)t+C/b_1=0$ 的两根
$[S_0-b_1\pm\sqrt{(S_0-b_1)^2-4C/b_1}]/2$；所以 $(b_2-b_3)^2=(S_0-b_1)^2-4C/b_1$。这只确定两根的无序集合。若要得到 $\dot b_1$ 等速度，还要选择哪一根是 $b_2$、哪一根是 $b_3$，并保留 (36.1) 的有向面积符号；它们改变速度方向而不改变两个不变量。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5　解。** 例如 $b_1\downarrow0$、$b_2,b_3\to b>0$。式 (36.3) 中 $\Gamma_2\Gamma_3\ne0$，故第一对数项绝对值趋于无穷；另两个对数项却各趋有限值，不可能让给定有限 $H$ 保持不变。换其余指标也一样。这并没有排除三条边同时缩短的情况：此时三项都可能发散，若环量系数混合正负，就可能抵消；下一章的判据正是为一类可核查的这种运动准备的。上述论证也未处理第三个点同时逃向无穷远。

</div>

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1　解。** 初始 $b=(1,3,2)$、$A_0=\sqrt2/2$。由 (36.1) 得 $\dot b_1=(\sqrt2/\pi)(1/3-1/2)=-\sqrt2/(6\pi)$；$\dot b_2=(\sqrt2/\pi)(1/2-1)=-\sqrt2/(2\pi)$；$\dot b_3=-(\sqrt2/(2\pi))(1-1/3)=-\sqrt2/(3\pi)$。所以 $\dot b_1/1=\dot b_2/3=\dot b_3/2=\kappa=-\sqrt2/(6\pi)$。因两代数条件满足，比例一直线性，令 $1+\kappa t_c=0$ 得 $t_c=3\sqrt2\pi$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2　解。** 镜像保留每条初始平方边长，$\mathcal V,S_0,\beta$ 也不变；但 $A_0$ 变成 $-\sqrt2/2$，所以新的比例是 $\widetilde s(t)=1+\sqrt2 t/(6\pi)$，新的有向面积 $\widetilde A(t)=-(\sqrt2/2)\widetilde s(t)$。未来边长越来越大，不再有未来收缩终点；向过去到 $t=-3\sqrt2\pi$ 时比例才消失。镜像之后若不同时翻转环量，运动不是同向的镜像复制，恰体现原方程含平面定向。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3　解。** 初始边 $d=(\sqrt2,0)$ 与速度差 $\dot d=(-1/(6\pi),5\sqrt2/(12\pi))$。横向分量给 $\omega_0=(Jd)\cdot\dot d/|d|^2=5/(12\pi)$，平行分量给 $\kappa/2$。于是 $\omega(t)=5/[12\pi s(t)]$、$\theta(t)=-5\log s(t)/(2\sqrt2)$。当 $s=1/2$ 时，$\theta=5\log2/(2\sqrt2)$。在 $s\downarrow0$ 时，$\omega$ 和 $\theta$ 都趋无穷，但前者按倒数，后者仅按对数发散。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4　解。** $S_0=-(u+v)/2+c_3=0$，所以 $c_3=(u+v)/2$。代入面积公式得 $16A_0^2=(-u^2+14uv-v^2)/4$。正边长组成非共线三角形当且仅当这一量严格为正（等价于严格三角不等式），除以 $v^2$ 得 $(u/v)^2-14(u/v)+1<0$，即 $7-4\sqrt3<u/v<7+4\sqrt3$。当 $u=v$，第三条边也等于它们，此为等边相对平衡；区间内其余比值都满足非等边相似运动判据，未来缩放方向由面积方向与 (37.3) 一并决定。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5　解。** 由 $s=|\kappa|(t_c-t)$，$z_i-Z=\sqrt s R_\theta w_i$，故其大小精确为 $\sqrt{|\kappa|(t_c-t)}|w_i|$。又 $\dot z_i=s^{-1/2} R_\theta[(\kappa/2)w_i+\omega_0Jw_i]$，若 $w_i\ne0$，括号的范数为 $\sqrt{\kappa^2/4+\omega_0^2}|w_i|>0$，所以速度按 $(t_c-t)^{-1/2}$ 增长。至少一个 $w_i\ne0$，因为初始三点互异，故至少一个这样的速度增长必然出现。到 $s=0$ 时原点涡方程的间距分母为零，局部存在唯一性定理的光滑定义域已失效，不能由此前相似律取得碰撞后的轨道定义。

</div>

## 第38章　二维理想周期流的两个守恒量为何能锁住最低谱壳

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

波数为 $k=(m/2,n)$，本征值 $m^2/4+n^2$。最小正本征值 $1/4$ 由 $(m,n)=(\pm1,0)$ 给出，对应实空间 $\operatorname{span}\{\cos(x/2),\sin(x/2)\}$，维数为二。下一不同本征值为 $1$，由 $(\pm2,0),(0,\pm1)$ 取得。故稳定性常数为 $(1-(1/4)/1)^{-1/2}=2/\sqrt3$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

归一化面积下每个余弦的平方平均为 $1/2$，两个互相正交。$\lambda_1=1,\lambda_2=2$，另一初始模态 $\cos(2y)$ 的本征值为 $4$。因此 $E=a^2/4+b^2/16$、$Z=(a^2+b^2)/4$、$\mathcal D=3b^2/16$。初距恰为 $|b|/\sqrt2$。由 (38.3) 得任意光滑时刻的距离平方至多 $2\mathcal D/(1-1/2)=3b^2/4$，距离至多 $\sqrt3|b|/2$。若仅使用 (38.4)，上界为 $|b|$，所以知道精确谱差时可略紧。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

速度重构给
$$
 \|(I-P_1)\mathbf u\|_2^2
 =\sum_{\lambda_k>\lambda_1}|\omega_k|^2/\lambda_k .
$$
乘以 $\lambda_2-\lambda_1$ 后，逐项因 $\lambda_k\ge\lambda_2$ 有
$(\lambda_2-\lambda_1)|\omega_k|^2/\lambda_k
 \le(1-\lambda_1/\lambda_k)|\omega_k|^2$。
求和即 $\le2\mathcal D$；Euler 谱差守恒给所述统一上界。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

代入得 $E_a=(4-2)/(4-1)=2/3$，$E_b=(2-1)/(4-1)=1/3$。取 $f_a=\sqrt2\cos x$、$f_b=\sqrt2\cos(2y)$，分别为实归一化本征函数。令
$\omega=\sqrt{4/3}f_a+\sqrt{8/3}f_b$。
由正交性和 (38.1)，$E=2/3+1/3=1$，$Z=2/3+4/3=2$，且没有任何 $\lambda_*=2$ 壳的分量。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

在最低壳中，(38.1) 给 $Z=\lambda_1 E_*$，即 $\|\omega\|_2^2=2\lambda_1 E_*$、$\|\mathbf u\|_2^2=2E_*$，所以 $\|\omega\|_2=\sqrt{\lambda_1}\|\mathbf u\|_2$。反向若 $Z=\lambda_1 E$，则 $\mathcal D=0$。由每个高壳系数的权严格为正或 (38.3)，$\|(I-P_1)\omega\|_2=0$，因此初态属于最低壳（零解也包括在内）。

</div>

## 第39章　加入黏性后，最低谱壳为什么可能成为长时间流态的首项

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

$\lambda=4$，所以 $\omega(t)=a e^{-4\nu t}\cos(2x)$，因同壳条件输运项恒为零。由 (38.1) 与 $\lambda_1=1$，
$$
 Z(t)=a^2e^{-8\nu t}/4,\quad
 E(t)=a^2e^{-8\nu t}/16,\quad
 \mathcal D(t)=3a^2e^{-8\nu t}/16.
$$
它从始至终没有最低壳分量，故 $\omega_\infty=0$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

与第38.2题相同，$\mathcal D(0)=3b^2/16$。$\lambda_1=1,\lambda_2=2$，所以
$$
 \|(I-P_1)\omega(t)\|_2
 \le \frac{\sqrt3|b|}{2}e^{-2\nu t}.
$$
在无黏性时，相同谱差给 $\sqrt3|b|/2$ 的时间统一上界，不带指数衰减因子。若只用 (38.4) 则得到稍大的 $|b|$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

$\mathcal D(0)=0$ 由 (39.1) 强迫高壳处处为零，故全解始终处于最低壳，其非线性输运为零。因此 $\partial_t\omega=-\nu\lambda_1\omega$，解为 $e^{-\nu\lambda_1t}\omega(0)$。缩放后的最低壳系数恒为原初态，故 $\omega_\infty=\omega(0)$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

当 $\omega_\infty=0$，(39.3) 直接给全涡量的 $O(e^{-\nu\lambda_2 t})$ 界。由 $\|\mathbf u\|_2\le\|\omega\|_2/\sqrt{\lambda_1}$，速度具有相同上界。不能据此保证第二壳非零：例如取任意 $\lambda>\lambda_2$ 的单壳初态（方形环面可取 $\omega_0=\cos(2x)$，$\lambda=4>\lambda_2=2$），精确解是 $e^{-\nu\lambda t}\omega_0$，其第二壳也一直为零。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

直接由周期分部积分，
$|\langle(\mathbf u\cdot\nabla\omega)\varphi_j\rangle|
 \le\|\nabla\varphi_j\|_\infty\|\omega\|_2\|\mathbf u\|_2$。
用 $\|\mathbf u\|_2\le\|\omega\|_2/\sqrt{\lambda_1}$、全涡量指数界和有限维投影，得到非线性输入至多 $C e^{-2\nu\lambda_1 t}$。乘 $e^{\nu\lambda_1 t}$，仍在时间上可积，故 $\omega_\infty$ 存在。尾积分乘回 $e^{-\nu\lambda_1t}$ 后只给
$\|\omega_1(t)-e^{-\nu\lambda_1t}\omega_\infty\|_2=O(e^{-2\nu\lambda_1t})$。
因 $\lambda_1+\lambda_2>2\lambda_1$，(39.4) 更强；它利用了纯低壳非线性恰为零的结构。

</div>

## 第40章　将二维 Euler 方程只保留有限个 Fourier 模态，哪些守恒结构仍然完整

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

$\psi_p=\omega_p/|p|^2$，$\mathbf u_p=i p^\perp\omega_p/|p|^2$；$\nabla\omega$ 在波数 $q$ 处的系数为 $iq\omega_q$。乘积得到 $(\mathbf u\cdot\nabla\omega)_k=-\sum_{p+q=k}(p^\perp\cdot q)\omega_p\omega_q/|p|^2$。方程再取负号并保留 $k\in\mathcal K$，即 (40.2)。当三个波数同时取负，实系数不变，$\omega_{-p}\omega_{-q}=\overline{\omega_p\omega_q}$，故右端的负频率也为正频率的共轭。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

同壳时 $-\Delta\omega=\Lambda\omega$，流函数 $\psi=\omega/\Lambda$，故 $\mathbf u\cdot\nabla\omega=\Lambda\mathbf u\cdot\nabla\psi=0$。于是 (40.1) 的右端为零，所有初态保持原值，不论初态是否仅含一个方向的模式。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

含 $\omega_k$ 的组合只能是 $(p,q)=(k,0)$ 或 $(0,k)$，因零波数不在集合而不存在。含 $\omega_{-k}$ 时只能为 $(-k,2k)$ 或 $(2k,-k)$；若有这两个波数，二者平行使 $p^\perp\cdot q=0$。两类全部消失。由于实值约束把 $\omega_{-k}$ 与 $\omega_k$ 共轭联系，若仅将复变量形式当作独立而检查 $\omega_k$ 的导数，可能漏掉涉及共轭的自身坐标项；本题直接排除两种项给实坐标上确切散度证明。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

$Z=|z|^2$ 在 $2m$ 维半径 $R$ 球体上均匀，极坐标径向密度为 $2m r^{2m-1}/R^{2m}$（$0\le r\le R$）。故 $\mathbb EZ=(2m/R^{2m})\int_0^Rr^{2m+1}dr=\frac{m}{m+1}R^2$。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

不存在任意可行三元组 $p+q=k$ 时，(40.2) 的每个求和为空，所以 $\dot\omega_k=0$。例取 $\mathcal K=\{(1,0),(-1,0)\}$，两波数之和只可能为 $0,\pm(2,0)$，均不在集合。该流为恒等流，任何初态都保持在单点；例如相空间球体上的归一均匀测度含许多概率严格介于零与一的不变子集，所以并不遍历。这区分了不变性和遍历性。

</div>

## 第41章　有限 Euler 统计平衡为什么可以是 Gaussian，低谱壳何时吸收绝大部分能量

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

$|k|^2=1$ 有 $(\pm1,0),(0,\pm1)$，半集合数 $m_1=2$；$|k|^2=2$ 有 $(\pm1,\pm1)$ 四个方向，半集合数 $m_2=2$。当 $\beta>0$，归一化条件 $\alpha>-\beta$。由 (41.5)，$\mathbb E E=2/(\alpha+\beta)+2/(\alpha+2\beta)$，$\mathbb E Z=2/(\alpha+\beta)+4/(\alpha+2\beta)$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

$\alpha=0$ 时 $a_k=\beta$ 对全部模式一致，所以 $S_k$ 都独立服从率 $\beta$ 的指数分布，均值 $1/\beta$。然而模态动能是 $S_k/\lambda_k$，故其均值为 $1/(\beta\lambda_k)$，随波数平方增大而减小。相同的涡量平方权重并不是动能均分。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

$\delta E_1$ 恰为形状 $m_1$、率一 Gamma，其均值 $m_1$、方差 $m_1>0$，与 $\delta$ 无关。其法对所有 $\delta>0$ 已经完全相同且非退化，所以不可能依概率趋于某个确定常数；它的弱极限仍是同一 Gamma 分布。这说明能量占整个系统的比例趋一并不意味着低壳自身幅值按尺度后变为确定值。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

由命题41.4，$P_1\sim U[0,1]$、$P_2=1-P_1$，故各自均值 $1/2$、方差 $1/12$，互相协方差 $\operatorname{Cov}(P_1,1-P_1)=-1/12$。这些与 $\delta$ 无关。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

记 $\delta=\alpha+\beta\lambda_1>0$，由 (41.5) $\mathbb EE=m_1/\delta+\sum_{\lambda_k>\lambda_1}1/[\beta(\lambda_k-\lambda_1)+\delta]$，第一项发散。高壳涡量平方能期望 $\mathbb E Z_h=\sum_{\lambda_k>\lambda_1}\lambda_k/[\beta(\lambda_k-\lambda_1)+\delta]$，固定有限集合使每项有有限极限且可求和，结果为 $\sum_{\lambda_k>\lambda_1}\lambda_k/[\beta(\lambda_k-\lambda_1)]$。随着集合增加，不同模式数及其期望总量可能发散；尤其高频中单模涡量平方期望接近 $1/\beta$，无统一可和值，因此固定集合的有限极限不能自动推广到无限截断。

</div>
