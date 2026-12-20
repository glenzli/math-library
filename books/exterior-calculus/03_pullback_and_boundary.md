# 第三章　把曲线换个参数为什么不改积分

一支笔沿着曲线 $y=x+x^3$ 从原点画到 $(1,2)$。第一种走法让横坐标随时间匀速增加；第二种走法让横坐标等于时间的平方，所以笔尖起步时速度为零。现在沿途记账：每走一小段，就把当时的纵坐标乘上这一小段的横向位移，再把所得的数加起来。两种走法会记出同一个总数吗？如果只在等长的时间小段上累加纵坐标，走得慢的地方就会被多算几次。线积分里是哪一项补偿了快慢的差别？反过来，从终点沿原路描回去，纸上留下的仍是同一道墨迹，所得的数还该一样吗？要回答这些问题，既要看笔经过哪里，也要看每一次位移的大小和方向。

## 3.1 速度不同，位移也不同

本章的平面坐标记作 $(x,y)$，曲线的参数记作 $t$。在闭区间或闭矩形上说一个函数或映射是 $C^k$ 的，是指它在某个开邻域上有 $C^k$ 延拓。参数区间的长度取正，但曲线可以停顿，甚至可以是常值曲线。

**定义 3.1（曲线拉回与线积分）。** 设 $U\subset\mathbb R^2$ 是开集，$\gamma(t)=(X(t),Y(t))$ 是从 $I=[a,b]$ 到 $U$ 的 $C^1$ 曲线，其中 $a<b$。对连续函数 $f:U\to\mathbb R$ 和系数连续的一形式 $\omega=P\,dx+Q\,dy$，定义
$$
\gamma^*f=f\circ\gamma,\qquad
\gamma^*\omega=g(t)\,dt,\qquad
g=(P\circ\gamma)X'+(Q\circ\gamma)Y'.
$$
这里的 $\gamma^*$ 叫作沿 $\gamma$ 的**拉回**。线积分定义为 $\int_\gamma\omega=\int_a^b g(t)\,dt$。同样，若 $\varphi:J\to I$ 是两个闭区间之间的 $C^1$ 映射，则连续一形式 $g(t)\,dt$ 的拉回为
$$
\varphi^*(g(t)\,dt)=g(\varphi(s))\varphi'(s)\,ds.
$$

对函数，拉回只需沿曲线取值。对一形式，还要把位移搬到参数轴上。例如，$y\,dx$ 搬过去就是 $Y(t)X'(t)\,dt$。沿着曲线向左走时，$X'$ 为负；若把它换成绝对值，算的就不再是原来那笔有方向的账。

**命题 3.2（换参数时的端点公式）。** 设 $U\subset\mathbb R^2$ 是开集，$\gamma:[a,b]\to U$ 是 $C^1$ 曲线，$\omega$ 是 $U$ 上系数连续的一形式。若 $\varphi:[\alpha,\beta]\to[a,b]$ 为 $C^1$，其中 $a<b$、$\alpha<\beta$，并且 $\gamma^*\omega=g(t)\,dt$，则
$$
(\gamma\circ\varphi)^*\omega=\varphi^*(\gamma^*\omega),\qquad
\int_{\gamma\circ\varphi}\omega
=\int_{\varphi(\alpha)}^{\varphi(\beta)}g(t)\,dt.
$$
若新旧参数的起点和终点分别对应，积分不变；若两个端点对调，积分变号；若 $\varphi(\alpha)=\varphi(\beta)$，积分为零。

**证明。** 由链式法则，复合曲线的横坐标导数为 $(X'\circ\varphi)\varphi'$，纵坐标导数为 $(Y'\circ\varphi)\varphi'$。代入定义 3.1，拉回的系数正是 $(g\circ\varphi)\varphi'$。再令 $G(t)=\int_a^t g(r)\,dr$。因为 $g$ 连续，微积分基本定理给出 $G'=g$，所以
$$
\int_\alpha^\beta g(\varphi(s))\varphi'(s)\,ds
=G(\varphi(\beta))-G(\varphi(\alpha))
=\int_{\varphi(\alpha)}^{\varphi(\beta)}g(t)\,dt.
$$
最后一个积分按上下限的顺序带符号，三种端点情形随即得到。

对 $C^1$ 曲线，这放宽了第一章命题 1.2 的换参条件：不要求 $\varphi'$ 处处非零，也不要求 $\varphi$ 单调或满射。沿同一条参数曲线来回走，有些路段会被正反各算一次。要紧的是，新走法确实写成了 $\gamma\circ\varphi$。仅仅认出纸上是同一道墨迹，并不能保证参数端点按原顺序对应。

**例 3.3（起步速度为零，积分仍不变）。** 取开头的曲线 $\gamma(t)=(t,t+t^3)$ 和一形式 $\omega=y\,dx$，令 $\varphi(s)=s^2$，两个参数都取在 $[0,1]$。由定义 3.1，
$$
\int_\gamma \omega=\int_0^1(t+t^3)\,dt=\frac34,\qquad
\int_{\gamma\circ\varphi}\omega
=\int_0^1(s^2+s^6)\,2s\,ds=\frac34.
$$
第二个积分里，$2s$ 把时间增量换成横向位移。尽管 $\varphi'(0)=0$，命题 3.2 仍然适用。若改用 $\varphi(s)=1-s$，像集一点没变，但起点和终点对调，积分是 $-3/4$。

## 3.2 先拉回，还是先做外微分

第二章命题 2.2 已经给出了有原函数的一形式的端点公式，允许路径分段 $C^1$。这里用参数区间的有向边界来重写端点差，并考察两种运算是否可以交换：先在平面上求 $df$ 再拉回，或者先拉回 $f$ 再求导。

**定义 3.4（坐标中的外微分）。** 对平面开集上的 $C^1$ 函数 $f,P,Q$，外微分用下列坐标公式给出：
$$
df=f_x\,dx+f_y\,dy,\qquad
d(P\,dx+Q\,dy)=(Q_x-P_y)\,dx\wedge dy.
$$
在参数平面 $(u,v)$ 中使用同样的公式。在区间上，$dh=h'(t)\,dt$。符号 $\wedge$ 按双线性展开，同一个坐标微分与自身相乘为零，交换两个因子的次序则变号。例如 $dy\wedge dx=-dx\wedge dy$。

平面的二形式写成 $H\,dx\wedge dy$。其中 $dx\wedge dy$ 作用在一对有序向量上，给出以这两个向量为列的行列式。区间里只有一个坐标微分，$dt\wedge dt=0$。因此，把 $dx,dy$ 分别换成 $X'\,dt,Y'\,dt$ 所得的曲线拉回为 $\gamma^*(H\,dx\wedge dy)=0$；区间上的 $C^1$ 一形式也满足 $d(g\,dt)=0$。此外，区间的有向边界 $\partial I$ 把终点 $b$ 记为正、起点 $a$ 记为负，故 $\int_{\partial I}h=h(b)-h(a)$。

**命题 3.5（区间上的交换）。** 设 $I=[a,b]$，$a<b$，$U\subset\mathbb R^2$ 是开集，$\gamma:I\to U$ 和 $f:U\to\mathbb R$ 均为 $C^1$。则
$$
\gamma^*(df)=d(\gamma^*f),\qquad
\int_\gamma df=\int_I d(\gamma^*f)
=\int_{\partial I}\gamma^*f=f(\gamma(b))-f(\gamma(a)).
$$
若 $\gamma$ 为 $C^2$，且 $\omega$ 是 $U$ 上系数为 $C^1$ 的一形式，则还有 $\gamma^*(d\omega)=d(\gamma^*\omega)=0$。

**证明。** 由定义 3.1、定义 3.4 和链式法则，
$$
\gamma^*(df)
=\big[(f_x\circ\gamma)X'+(f_y\circ\gamma)Y'\big]\,dt
=(f\circ\gamma)'\,dt
=d(\gamma^*f).
$$
对 $(f\circ\gamma)'$ 用微积分基本定理即得有向端点差。对一形式，$\gamma$ 为 $C^2$ 保证 $\gamma^*\omega$ 的系数为 $C^1$；两边都为区间上的二形式，按定义 3.4 为零。

最后这个零并不是平面上的闭条件。例 3.3 的 $y\,dx$ 就满足 $d(y\,dx)=-dx\wedge dy\ne 0$。一条曲线只能提供一个参数方向；要在拉回之后还看得见这项，得有两个参数。

## 3.3 两个参数怎样带出有向面积

在参数矩形里，沿 $u$ 方向和沿 $v$ 方向迈出的小步，可以被映成两支斜交的箭头。只知道两支箭头的长度还不够：它们围出的面积取决于夹角，它们的先后次序也决定了符号。

**定义 3.6（矩形上的拉回）。** 设 $R=[a,b]\times[c,d]$，$a<b$、$c<d$，$U\subset\mathbb R^2$ 是开集，$F=(X,Y):R\to U$ 为 $C^1$。对于 $U$ 上的连续函数 $f$ 和系数连续的形式 $\omega=P\,dx+Q\,dy$、$\eta=H\,dx\wedge dy$，定义
$$
\begin{aligned}
F^*f&=f\circ F,\\
F^*\omega&=(P\circ F)\,dX+(Q\circ F)\,dY,\\
F^*\eta&=(H\circ F)\,dX\wedge dY,
\end{aligned}
$$
其中 $dX=X_u\,du+X_v\,dv$，$dY=Y_u\,du+Y_v\,dv$。用定义 3.4 的交替规则展开，得到
$$
dX\wedge dY=(X_uY_v-X_vY_u)\,du\wedge dv
=(\det DF)\,du\wedge dv.
$$
这里用的是带符号的行列式，不是它的绝对值。若两支箭头线性相关，行列式便为零；拉回在这种情形仍有定义。

**命题 3.7（矩形上的外微分与拉回）。** 设 $R=[a,b]\times[c,d]$，$a<b$、$c<d$，$U\subset\mathbb R^2$ 是开集，$F:R\to U$ 为 $C^1$。对每个 $C^1$ 函数 $f:U\to\mathbb R$，有 $d(F^*f)=F^*(df)$。若 $F$ 为 $C^2$，则对 $U$ 上每个系数为 $C^1$ 的一形式 $\omega$，有
$$
d(F^*\omega)=F^*(d\omega).
$$

**证明。** 对函数，链式法则给出
$$
d(f\circ F)=(f_x\circ F)\,dX+(f_y\circ F)\,dY,
$$
这正是定义 3.6 中 $df$ 的拉回。对 $\omega=P\,dx+Q\,dy$，令 $p=P\circ F$、$q=Q\circ F$。按定义 3.4，
$$
\begin{aligned}
d(p\,dX)
&=\big[(pX_v)_u-(pX_u)_v\big]\,du\wedge dv\\
&=(p_uX_v-p_vX_u)\,du\wedge dv
=dp\wedge dX.
\end{aligned}
$$
因为 $X$ 在参数矩形的开邻域上有连续的二阶偏导，两个混合偏导相等，展开时带 $p$ 的两项抵消。将 $p,X$ 换成 $q,Y$，同一式给出 $d(q\,dY)=dq\wedge dY$。再用刚证明的函数情形，
$$
\begin{aligned}
d(F^*\omega)
&=dp\wedge dX+dq\wedge dY\\
&=\big[(Q_x-P_y)\circ F\big]\,dX\wedge dY
=F^*(d\omega).
\end{aligned}
$$
第二步中，含 $dX\wedge dX$ 或 $dY\wedge dY$ 的项为零，含 $dY\wedge dX$ 的项换序时变号。整个计算没有除以行列式。

## 3.4 四条边要按什么方向走

在矩形上，Green 公式可以拆成两笔账：下边和上边比较同一个系数在两个高度的值，右边和左边比较另一个系数在两个横坐标的值。每一对边的方向相反，这才会出现差，而不是和。

**定义 3.8（矩形与有向边界的积分）。** 设 $R=[a,b]\times[c,d]$，$a<b$、$c<d$。对连续系数 $K:R\to\mathbb R$，取
$$
\int_R K\,du\wedge dv=\int_a^b\left(\int_c^d K(u,v)\,dv\right)\,du.
$$
取 $e_1,\ldots,e_4:[0,1]\to R$ 为依次连接下列顶点的仿射参数曲线：
$$
(a,c)\longrightarrow(b,c)\longrightarrow(b,d)
\longrightarrow(a,d)\longrightarrow(a,c).
$$
这是逆时针方向，走每条边时内部都在左手边。对 $R$ 上系数连续的一形式 $\lambda$，$\int_{\partial R}\lambda$ 定义为 $\sum_{i=1}^4\int_{e_i}\lambda$，各项按定义 3.1 用边上的系数值计算。角点处不要求两条边接成一条可微曲线。

**命题 3.9（矩形上的 Green 公式，定理 1.5 的改写）。** 设 $R=[a,b]\times[c,d]$，$a<b$、$c<d$。若 $A,B$ 在 $R$ 的开邻域上为 $C^1$，则对 $\lambda=A\,du+B\,dv$，
$$
\int_{\partial R}\lambda=\int_R(B_u-A_v)\,du\wedge dv=\int_R d\lambda.
$$

**证明。** 在参数坐标 $(u,v)$ 中应用第一章定理 1.5，边界方向与定义 3.8 相同，得到第一个等号。定义 3.4 将 $(B_u-A_v)\,du\wedge dv$ 写成 $d\lambda$。

**命题 3.10（沿参数矩形的像边积分）。** 设 $R=[a,b]\times[c,d]$，$a<b$、$c<d$，$e_i$ 是定义 3.8 中的四条有向边。设 $U\subset\mathbb R^2$ 是开集，$F:R\to U$ 为 $C^2$，$\omega$ 是 $U$ 上系数为 $C^1$ 的一形式。则对每条边都有
$$
(F\circ e_i)^*\omega=e_i^*(F^*\omega),
$$
并且
$$
\sum_{i=1}^4\int_{F\circ e_i}\omega
=\int_{\partial R}F^*\omega
=\int_R F^*(d\omega).
$$

**证明。** 写 $e_i(t)=(u(t),v(t))$。按定义 3.1，把定义 3.6 中的 $dX$ 拉到边上，所得系数是
$$
X_u(e_i(t))u'(t)+X_v(e_i(t))v'(t)=(X\circ e_i)'(t).
$$
对 $dY$ 有同样的链式法则，而 $P\circ F$、$Q\circ F$ 到边上只需再与 $e_i$ 复合。因此，先拉回矩形再取边，与直接沿 $F\circ e_i$ 拉回，给出同一个一形式。逐边积分得到第一个积分等号。由于 $F$ 为 $C^2$ 且 $\omega$ 的系数为 $C^1$，$F^*\omega$ 的系数在矩形的开邻域上为 $C^1$。命题 3.9 把边界积分化为 $\int_R d(F^*\omega)$，命题 3.7 再把其中的外微分与拉回交换。

**例 3.11（把正方形的四边送到梯形上）。** 取 $R=[0,1]^2$、$F(u,v)=(u,(1+u)v)$、$\omega=x\,dy$。由定义 3.4，$d\omega=dx\wedge dy$；由定义 3.6，$\det DF=1+u$。命题 3.10 因而给出四条像边的积分之和
$$
\int_0^1\int_0^1(1+u)\,dv\,du=\frac32.
$$
也可以逐边核对：下边的 $y$ 恒为零，左边的 $x$ 恒为零，两项都不贡献。右边上 $x=1$，$y$ 从 $0$ 增到 $2$，积分为 $2$。上边上 $x=u$、$y=1+u$，但 $u$ 从 $1$ 减到 $0$，积分为 $\int_1^0 u\,du=-1/2$。

**反例 3.12（折过去的边不能只按像集算）。** 仍取 $R=[0,1]^2$ 和 $\omega=x\,dy$，改用 $F(u,v)=((2u-1)^2,v)$。此时 $F(R)$ 仍是单位正方形，但左右两条参数边都映到 $x=1$，一条朝上、一条朝下，贡献分别为 $1$ 和 $-1$。上下两条像边的 $y$ 各自恒定，贡献为零。四条像边的积分之和是 $0$，也与命题 3.10 中有正有负的行列式 $4(2u-1)$ 的积分一致。

若改为沿像集 $F(R)$ 的实际边界逆时针走一圈，右边贡献 $1$，其余三边都贡献零，结果却是 $1$。实际边界的左边上，满足 $0<y<1$ 的点来自参数矩形的内部，不来自任何参数边。命题 3.10 记录的是参数边怎样被走过，允许重合、折返和抵消，不能把这四条有方向的路换成像集的边界。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1**　设 $\gamma(t)=(t^2,t)$、$\omega=y^2\,dx+x\,dy$，令 $\varphi(s)=s(3-4s)^2$，其中 $t,s\in[0,1]$。验证 $\varphi$ 的值始终在 $[0,1]$ 内，并说明它是否单调。不展开复合后的多项式，求 $\int_{\gamma\circ\varphi}\omega$。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2**　设 $\gamma(t)=(t(1-t),t^2(1-t))$，$0\le t\le 1$，并令 $\widetilde\gamma(t)=\gamma(1-t)$。对 $\omega=d(x^2y)+x\,dy$，计算 $d\omega$ 和沿两条曲线的积分。相同的轨迹与相同的平面起终点能否保证积分相同？

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3**　在 $R=[0,1]^2$ 上取 $F(u,v)=(u^2+v,uv)$，令 $\omega=y\,dx+x^2\,dy$。先求 $F^*\omega$，直接对它的两个系数求偏导以算出 $d(F^*\omega)$。再另算 $F^*(d\omega)$，核对两式。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4**　在 $R=[0,1]^2$ 上取 $F(u,v)=(u+2v,(1+u)v)$，令 $\omega=x^2\,dy$。用矩形上的二重积分求四条有向像边的积分之和，再逐边计算核对。四条边的方向按定义 3.8。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5**　设 $R$ 是边长均为正的闭矩形，$I$ 是长度为正的闭区间，$U\subset\mathbb R^2$ 是开集。设 $h:R\to I$ 和 $\gamma:I\to U$ 均为 $C^2$，令 $F=\gamma\circ h$。对 $U$ 上任意系数为 $C^1$ 的一形式 $\omega$，证明四条有向像边的积分之和为零。分别给出一个使用行列式的证明和一个只用一元积分的证明。

</div>
