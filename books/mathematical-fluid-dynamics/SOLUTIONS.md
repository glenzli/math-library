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
