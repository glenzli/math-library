# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

由 $dx^2+9(d\theta+2\,dx)^2$，坐标度量矩阵和它的行列式为
$$
\begin{pmatrix}37&18\\18&9\end{pmatrix},\qquad
37\cdot9-18^2=9 .
$$
向量 $(1,b)$ 的平方长度是 $1+9(b+2)^2$，在唯一的 $b=-2$ 处达到最小值 $1$。这就是 $\partial_x$ 的水平提升。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

两条水平边的 $dy=0$，积分为零。右边从 $y=0$ 到 $2$，$x=4$，贡献 $16$。左边从 $y=2$ 到 $0$，$x=1$，贡献 $-4$。总积分为 $12$，回转为 $e^{-12i}$。另一方面 $F=2\,dx\wedge dy$，矩形面积为 $6$，曲率积分也为 $12$。反向走使积分反号，因此回转变为 $e^{12i}$，即原复数的逆。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

两种回转的比为 $e^{-2\pi i(\alpha-\alpha')}$，它等于 $1$ 当且仅当 $\alpha-\alpha'\in\mathbb Z$。令 $k=\alpha-\alpha'$，取 $\chi(x)=kx\bmod2\pi$，这是底空间圆上的全局角值函数。新角 $\theta'=\theta+kx\bmod2\pi$ 给出 $A-d\chi=(\alpha-k)\,dx=\alpha'\,dx$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

因为 $A=d(xy)$，对每条闭合曲线的积分都为零，回转为 $1$。取 $\chi(x,y)=xy\bmod2\pi$，则 $A'=A-d\chi=0$。在原角度坐标中，水平提升满足 $\dot\theta=-\tfrac{d}{dt}(xy)$，因此从 $(0,0)$ 到 $(2,3)$ 的角变化是 $-6\bmod 2\pi$，与具体路线无关。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

记 $X_x=\partial_x-P\partial_\theta$、$X_y=\partial_y-Q\partial_\theta$。由 $P,Q$ 都与角无关且坐标向量场互相交换，
$$
[X_x,X_y]=-\partial_x Q\,\partial_\theta+\partial_y P\,\partial_\theta
=-(\partial_x Q-\partial_y P)\partial_\theta .
$$
若 $P=0,Q=Bx$，则括号等于 $-B\partial_\theta$。当 $B\ne0$，两者的括号是非零的纯纤维向量，方向与逆时针小矩形的积累角符号一致。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

底空间是一维，故 $F=0$。投影以恒速度 $1$ 前进，$x(t)=t$。重建给出 $\dot\theta=6/9-2=-4/3$，因此 $\theta(t)=-4t/3\bmod2\pi$。度量平方速度为
$$
g(\dot x,\dot x)+a^2\eta(\dot q)^2
=1+\frac{p^2}{a^2}=1+\frac{36}{9}=5,
$$
其中 $q=(x,\theta)$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

有 $b=pB=-2$。圆心为 $(0,-v_0/b)=(0,3/2)$，半径是 $v_0/|b|=3/2$。位置从非零半径开始以角频率的模 $2$ 绕圆运动，最短正周期是 $2\pi/2=\pi$。初始 $\ddot y=-b\dot x=6>0$，所以向 $y$ 的正方向弯曲。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

这里 $x(t)=t\bmod2\pi$，且 $\dot\theta=p/a^2-\tfrac13\dot x=-1/3$。故 $\theta(t)=-t/3\bmod2\pi$。正的返回时间必须是 $2\pi k$，$k$ 为正整数，并使 $-2\pi k/3$ 是 $2\pi$ 的整数倍。最小的 $k$ 为 $3$，所以总空间最短正周期是 $6\pi$。底空间先走一圈时，纤维改变 $-2\pi/3$，由此未能同时返回。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

常值底空间曲线使定理的方程两边都为零。重建为 $q(t)=(x_0,\theta_0+(p/a^2)t\bmod2\pi)$，速度的模是 $a|p/a^2|=|p|/a$。当 $p\ne0$，最快返回需转过恰一整圈，周期为 $2\pi a^2/|p|$。当 $p=0$，轨道恒定，每个正数都是周期，因此不存在最短正周期。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

总速度守恒给出 $\dot r^2+p^2/r^2=p^2/r_0^2$。令 $s=r^2$。使用径向方程，
$$
s''=2\dot r^2+2r\ddot r=2(\dot r^2+p^2/r^2)=2p^2/r_0^2 .
$$
连同 $s(0)=r_0^2$ 和 $s'(0)=0$，积分得到 $s(t)=r_0^2+(p^2/r_0^2)t^2$。它保持为正，取正平方根可给出整个参数轴上的解。$t=0$ 时 $r''(0)=s''(0)/(2r_0)=p^2/r_0^3$，与径向方程一致。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

$n=1$ 时本征值为 $(m-1/2)^2+1/4$。最近的两个整数是 $0,1$，最小值是 $1/4+1/4=1/2$。$n=2$ 时本征值为 $(m-1)^2+1$，只在 $m=1$ 取得最小值 $1$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

由 $\theta'=\theta+kx\bmod2\pi$，旧模态写成 $e^{i((m-nk)x+n\theta')}$。规范参数变为 $\alpha'=\alpha-k$，底标号变为 $m'=m-nk$，故
$$
(m'-n\alpha')^2+\frac{n^2}{a^2}
=(m-n\alpha)^2+\frac{n^2}{a^2}.
$$
这次变化把 $\alpha$ 减小 $k$。若把它增大 $k$，取逆坐标变换，底标号随之增大 $nk$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

这里 $D_x^{(n)}=\partial_x$、$D_y^{(n)}=\partial_y-inBx$，且 $g^{ij}$ 是单位矩阵，$\sqrt G=1$。所以
$$
L_n=\partial_x^2+\partial_y^2-2inBx\,\partial_y-n^2B^2x^2-n^2/a^2 .
$$
没有来自 $\partial_y x$ 的项。代入 $v(x)e^{i\ell y}$，得到
$$
L_n u=e^{i\ell y}\left[v''(x)-(\ell-nBx)^2v(x)-\frac{n^2}{a^2}v(x)\right].
$$

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

若 $D^{(n)}u=0$，则 $du=inAu$。沿任意曲线这是一条线性常微分方程，解的模保持常量。连通流形可由分片光滑曲线连接各点，故非零解在每一点都非零。对该等式再取外微分，
$$
0=in\,d(Au)=in(Fu-A\wedge du)=inFu,
$$
最后一式利用 $A\wedge A=0$。当 $n\ne0$ 且某点 $F\ne0$ 时，该点必有 $u=0$，与非零解的性质冲突。在紧底空间上，命题 3.2 的下界因此无法由非零本征函数达到，该模态的每个本征值都严格大于 $n^2/a^2$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

余弦是 $(m,n)$ 与 $(-m,-n)$ 两个相反模态的平均。二者的本征值相同，均为 $\lambda=(m-n\alpha)^2+n^2/a^2$，所以 $-\Delta_{\widetilde g}f=\lambda f$。由于 $(m,n)\ne(0,0)$，非平凡模态 $\cos(2mx+2n\theta)$ 在环面上的积分为零。由 $\cos^2 t=(1+\cos(2t))/2$，有 $\int_E f^2\,\mathrm d\operatorname{vol}_{\widetilde g}=(2\pi)^2a/2=2\pi^2a$。分部积分给出所求能量为 $2\pi^2 a\lambda$。

</div>
