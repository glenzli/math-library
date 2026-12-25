# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 的解答。** 由命题 1.2，$\gamma_1$ 的第一段在 $y=0$ 上，贡献为零；第二段在 $x=2$ 上，贡献为 $\int_0^1 4\,dy=4$。$\gamma_2$ 的第一段在 $x=0$ 上，贡献为零；第二段在 $y=1$ 上，贡献为 $\int_0^2 1\,dx=2$。所以同样的起终点并不能决定这个积分。

接上反向的 $\gamma_2$ 后，积分为 $4-2=2$。所得闭路依次走过下、右、上、左四边，是 $[0,2]\times[0,1]$ 的逆时针边界。两个系数在全平面上为 $C^1$，且 $\partial_xQ-\partial_yP=2-1=1$。由定理 1.5，积分等于该矩形的面积 $2$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 的解答。** 按定理 1.5 的边界方向，由命题 1.2 逐边计算：
$$
\begin{aligned}
\text{下边：}\quad &\int_0^2 x\,dx=2,\\
\text{右边：}\quad &\int_1^3 4y^2\,dy=\frac{104}{3},\\
\text{上边：}\quad &\int_2^0 9x\,dx=-18,\\
\text{左边：}\quad &\int_3^1 0\,dy=0.
\end{aligned}
$$
边积分之和是 $56/3$。另一方面，$\partial_xQ=2xy^2$，$\partial_yP=2xy$。这两个偏导连续，按引理 1.4 的面积积分定义，
$$
\iint_R(2xy^2-2xy)\,dA
=\int_0^2 2x\,dx\int_1^3 (y^2-y)\,dy
=4\left(\frac{26}{3}-4\right)
=\frac{56}{3}.
$$

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 的解答。** 在 $(2,1)$ 处切开 $R_1$ 的右边。下半段沿 $x=2$ 从 $y=0$ 向上走到 $y=1$，与 $R_2$ 向下走的左边抵消。上半段没有相贴的格，故保留从 $(2,1)$ 到 $(2,2)$ 的向上直边。由定义 1.6，外边界各拐角顶点依次为
$$
(0,0)\ \to\ (3,0)\ \to\ (3,1)\ \to\ (2,1)\
\to\ (2,2)\ \to\ (0,2)\ \to\ (0,0).
$$
由命题 1.2，横边的积分全为零。三条竖边给出
$$
\int_{\partial D}x^2\,dy
=\int_0^1 9\,dy+\int_1^2 4\,dy+\int_2^0 0\,dy
=13.
$$
为用命题 1.7 核对，取横坐标 $0,2,3$ 和纵坐标 $0,1,2$ 划网格。两个左格的面积积分可以沿 $y=1$ 合回 $R_1$，右下格就是 $R_2$。系数在全平面上为 $C^1$，被积函数是 $\partial_x(x^2)=2x$，故
$$
\iint_D 2x\,dA
=\int_0^2\int_0^2 2x\,dy\,dx
+\int_2^3\int_0^1 2x\,dy\,dx
=8+5=13.
$$

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 的解答。** 取三格 $C_k=[k,k+1]\times[0,1]$，其中 $k=0,1,2$，记 $J_k=\int_{\partial C_k}\omega$。$A$ 选前两格，$B$ 选后两格；并集选三格，交集只选中间一格。由命题 1.7 的公共边抵消等式（只要求系数连续），
$$
\begin{aligned}
\int_{\partial A}\omega&=J_0+J_1,&
\int_{\partial B}\omega&=J_1+J_2,\\
\int_{\partial(A\cup B)}\omega&=J_0+J_1+J_2,&
\int_{\partial(A\cap B)}\omega&=J_1 .
\end{aligned}
$$
直接相加 $A$、$B$ 的结果会把 $J_1$ 算两次，减去一次就得到所需等式。对 $\omega=x\,dy$，由例题 1.3，每格的 $J_k$ 都等于 $1$。删去最后一项会算出 $4$，而正确值是 $3$，多算了 $1$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 的解答。** 在 $U$ 上直接求导，得到
$$
\partial_xQ=\frac{(x^2+y^2)-2x^2}{(x^2+y^2)^2},
\qquad
\partial_yP=\frac{-(x^2+y^2)+2y^2}{(x^2+y^2)^2}.
$$
两个分子都等于 $y^2-x^2$，所以 $\partial_xQ-\partial_yP=0$。

对任意 $r>0$，$\partial R_r$ 全部落在 $U$ 内，可以使用命题 1.2 的直边公式。下边 $y=-r$ 和右边 $x=r$ 的系数都为 $r/(r^2+t^2)$，其中 $t$ 是正在变化的坐标，从 $-r$ 增到 $r$。上边和左边的系数变为 $-r/(r^2+t^2)$，但积分限也交换了。因此四条边各给出
$$
\int_{-r}^{r}\frac{r}{r^2+t^2}\,dt
=\bigl[\arctan(t/r)\bigr]_{-r}^{r}
=\frac{\pi}{2}.
$$
故 $\int_{\partial R_r}(P\,dx+Q\,dy)=2\pi$。

用两个洞的边界坐标细分 $R_4$，按定义 1.6 取向：外圈逆时针，得 $2\pi$；第一圈内边界是反向的 $\partial R_1$，得 $-2\pi$。第二个洞的闭矩形 $[2,3]\times[0,1]$ 完全位于 $U$ 内，可在那里用定理 1.5。由于被积的偏导差为零，不论取正向还是取反向，第二圈内边界的积分都为零。三圈积分相加为 $0$，也就是命题 1.7 给出的整个 $D$ 上的结果。注意作用于实心 $R_r$ 与作用于 $D$ 不是一回事：前者包含原点，不满足定理 1.5 的定义域条件；后者虽有两圈内边界，所选区域却完全位于 $U$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** $U$ 是两个开条带的并，且含原点。若 $(x,y)\in U$，则 $|x|<1$、$|y|<1$ 至少有一个成立。对 $0\le t\le1$，因为 $|tx|\le |x|$、$|ty|\le |y|$，原来严格小于 $1$ 的那一个坐标绝对值缩放后仍严格小于 $1$。所以 $(tx,ty)\in U$，由定义 2.3，原点是星形中心。另一方面，$(2,0)$ 和 $(0,2)$ 都在 $U$ 中，中点 $(1,1)$ 却不在 $U$ 中，所以 $U$ 不凸。

这里 $P=y^2$、$Q=2xy$，系数属于 $C^1(U)$，且 $P_y=2y=Q_x$，可以用定理 2.4。从原点出发，$\xi_t(x,y)=(tx,ty)$，故
$$
F(x,y)=\int_0^1\bigl[x(ty)^2+y\,2(tx)(ty)\bigr]\,dt
=3xy^2\int_0^1t^2\,dt=xy^2.
$$
它在原点取零值，两个偏导分别为 $y^2$ 和 $2xy$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 两个中心都满足星形条件，且系数属于 $C^1(U)$、$\omega$ 是闭的。分别用定理 2.4，得 $dF_a=dF_b=\omega$，且 $F_a(a)=F_b(b)=0$。从 $b$ 到 $p$ 的线段在 $U$ 内，是一条可用命题 2.2 的路径。因此
$$
F_b(p)=\int_{b\to p}\omega=F_a(p)-F_a(b).
$$
而 $F_a(b)$ 按式 $(2.1)$ 就是沿 $a\to b$ 的积分，所以 $F_a(p)-F_b(p)=\int_{a\to b}\omega$。

三段 $a\to b$、$b\to p$、$p\to a$ 都在 $U$ 内，最后一段是 $a\to p$ 的反向。用原函数 $F_a$，三段积分的和为
$$
[F_a(b)-F_a(a)]+[F_a(p)-F_a(b)]+[F_a(a)-F_a(p)]=0.
$$
即使有两个点重合，相应的常值段积分为零，等式仍成立。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 定理 2.4 的证明中，把偏导移入积分号只用到了开集、星形中心和 $C^1$ 系数，并没有用闭条件。保留原来的偏导项，并把它们与两个乘积的导数对照，就有
$$
\begin{aligned}
F_x(p)
&=\int_0^1\left[\frac{d}{dt}\bigl(tP(\xi_t)\bigr)
      +t h_2(Q_x-P_y)(\xi_t)\right]dt,\\
F_y(p)
&=\int_0^1\left[\frac{d}{dt}\bigl(tQ(\xi_t)\bigr)
      +t h_1(P_y-Q_x)(\xi_t)\right]dt.
\end{aligned}
$$
两项完整导数积分后的上端分别是 $P(p)$、$Q(p)$，下端都因 $t=0$ 而为零。剩下的两项就是所求的偏差。

对 $\omega=-y\,dx+x\,dy$，从原点出发时，被积函数为 $x(-ty)+y(tx)=0$，所以 $F\equiv0$。但 $\omega$ 在 $(1,0)$ 处的 $dy$ 系数为 $1$，故 $dF\ne\omega$。偏差公式也给出同样的结果：此时 $D=1-(-1)=2$，加在 $P=-y$ 上的偏差为 $y$，加在 $Q=x$ 上的偏差为 $-x$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** $r>0$ 保证路径不碰原点；$k$ 是整数，保证两端都是 $(r,0)$。按第 1.1 节的参数公式，将光滑路径代入例 2.6 的一形式，得到被积函数
$$
\frac{(-r\sin kt)(-rk\sin kt)+(r\cos kt)(rk\cos kt)}{r^2}=k.
$$
因此积分为 $2\pi k$。$k=0$ 时是常值路径；$k<0$ 时顺时针绕 $|k|$ 圈，积分为负。

固定 $k$ 时，曲线长度 $2\pi r|k|$ 随 $r\to0^+$ 趋于零，但沿圆周的系数向量 $(P,Q)$ 的长度为 $1/r$，没有一个对所有小半径都适用的有限上界。所以不能只用路径长度来判断积分会不会趋于零。实际的积分始终是 $2\pi k$；除非 $k=0$，它不会趋于零。半径等于零时的常值路径在原点，不是这个一形式允许的路径。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 被去掉的射线是闭集，所以 $V$ 是开集。对 $p=(x,y)\in V$，从 $(1,0)$ 到 $p$ 的线段可写为 $(1-t+tx,ty)$。若 $y\ne0$，则每个 $t>0$ 对应的点纵坐标都非零，而 $t=0$ 对应的点是 $(1,0)$。若 $y=0$，则 $x>0$，整个线段的横坐标 $1-t+tx$ 都为正。两种情形下线段都留在 $V$ 内，所以 $(1,0)$ 是星形中心。

记 $s=r+x$。在 $V$ 上，$r>0$ 且 $s>0$，因为 $r+x=0$ 只会发生在被去掉的射线上。令 $z=y/s$。由 $s_x=s/r$、$s_y=y/r$ 得
$$
z_x=-\frac{y}{rs},\qquad
z_y=\frac{rs-y^2}{rs^2}=\frac{x}{rs},\qquad
1+z^2=\frac{s^2+y^2}{s^2}=\frac{2r}{s}.
$$
所以
$$
F_x=\frac{2z_x}{1+z^2}=-\frac{y}{r^2},
\qquad
F_y=\frac{2z_y}{1+z^2}=\frac{x}{r^2}.
$$
这正是例 2.6 中的两个系数，且 $F(1,0)=0$。

当 $x=-1$ 且 $y\ne0$ 时，$s=r-1=y^2/(r+1)$，所以 $z=(r+1)/y$。它在 $y\to0^+$ 时趋于 $+\infty$，在 $y\to0^-$ 时趋于 $-\infty$。因此
$$
\lim_{y\to0^+}F(-1,y)=\pi,\qquad
\lim_{y\to0^-}F(-1,y)=-\pi.
$$
两个极限不同，不可能给 $(-1,0)$ 补上一个值使 $F$ 连续。若只把原函数加上一个常数，两侧的极限会一起移动，仍不会相等。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 在 $[0,1]$ 上，$\varphi(s)=s(3-4s)^2\ge 0$。又因为
$$
1-\varphi(s)=(1-s)(4s-1)^2\ge 0,
$$
所以 $\varphi(s)\le 1$。其端点值为 $\varphi(0)=0$、$\varphi(1)=1$，但 $\varphi(1/4)=1$、$\varphi(3/4)=0$，所以它不单调。

由定义 3.1，沿 $\gamma$ 有 $dx=2t\,dt$、$dy=dt$，故 $\gamma^*\omega=(2t^3+t^2)\,dt$。$\varphi$ 是 $C^1$ 且保留参数端点，命题 3.2 不要求它单调，因此
$$
\int_{\gamma\circ\varphi}\omega
=\int_0^1(2t^3+t^2)\,dt
=\frac12+\frac13=\frac56.
$$

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 展开得到 $\omega=2xy\,dx+(x^2+x)\,dy$。由定义 3.4，
$$
d\omega=\big[(2x+1)-2x\big]\,dx\wedge dy=dx\wedge dy.
$$
$\gamma$ 的两个端点都是 $(0,0)$，故按命题 3.5，$d(x^2y)$ 的积分为零。余下的一项按定义 3.1 计算：
$$
\int_\gamma x\,dy
=\int_0^1(t-t^2)(2t-3t^2)\,dt
=\frac23-\frac54+\frac35=\frac1{60}.
$$
换参 $t\mapsto 1-t$ 对调了参数端点。由命题 3.2，$\int_{\widetilde\gamma}\omega=-1/60$。两条曲线的轨迹相同，平面起点和终点也都相同，但走过轨迹的方向相反，积分不相同。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 记 $X=u^2+v$、$Y=uv$。由定义 3.6，
$$
F^*\omega
=uv(2u\,du+dv)+X^2(v\,du+u\,dv)
=(2u^2v+vX^2)\,du+(uv+uX^2)\,dv.
$$
依次记两个系数为 $A,B$。因为 $X_u=2u$、$X_v=1$，
$$
B_u=v+X^2+4u^2X,\qquad
A_v=2u^2+X^2+2vX.
$$
按定义 3.4 相减，得到
$$
d(F^*\omega)=(2X-1)(2u^2-v)\,du\wedge dv.
$$
另一方面，在 $(x,y)$ 坐标中，$d\omega=(2x-1)\,dx\wedge dy$。这里 $\det DF=2u\cdot u-1\cdot v=2u^2-v$，所以定义 3.6 给出
$$
F^*(d\omega)=(2X-1)(2u^2-v)\,du\wedge dv.
$$
两种计算相符。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 由定义 3.4，$d\omega=2x\,dx\wedge dy$。由定义 3.6，$\det DF=1+u-2v$。$F$ 与 $\omega$ 的系数都是多项式，满足命题 3.10 的光滑性条件，因此所求之和为
$$
\begin{aligned}
\int_R F^*(d\omega)
&=\int_0^1\int_0^1 2(u+2v)(1+u-2v)\,dv\,du\\
&=2\int_0^1\int_0^1(u+u^2+2v-4v^2)\,dv\,du\\
&=2\left(\frac12+\frac13+1-\frac43\right)=1.
\end{aligned}
$$

逐边计算时，下边 $v=0$，所以 $y=0$，贡献为零。右边 $u=1$，有 $x=1+2v$、$y=2v$，且 $v$ 递增，贡献为
$$
\int_0^1 2(1+2v)^2\,dv=\frac{26}{3}.
$$
上边 $v=1$，有 $x=u+2$、$y=1+u$，且 $u$ 递减，贡献为 $\int_1^0(u+2)^2\,du=-19/3$。左边 $u=0$，有 $x=2v$、$y=v$，且 $v$ 递减，贡献为 $\int_1^0(2v)^2\,dv=-4/3$。总和为 $0+26/3-19/3-4/3=1$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** **用行列式。** 由链式法则，$DF$ 的两列分别是
$$
\gamma'(h(u,v))h_u(u,v),\qquad
\gamma'(h(u,v))h_v(u,v).
$$
两列都是同一个向量的倍数，故 $\det DF=0$。由于 $F$ 是 $C^2$ 的，$\omega$ 的系数为 $C^1$，可以用命题 3.10。按定义 3.6，二形式 $d\omega$ 拉回后处处为零，故四条像边的积分之和为零。

**只用一元积分。** 记 $\gamma^*\omega=g(t)\,dt$，若 $I=[a,b]$，就令 $G(t)=\int_a^t g(r)\,dr$。按定义 3.8 依次记四个顶点为 $p_1,p_2,p_3,p_4$，并令 $p_5=p_1$。第 $i$ 条像边是 $\gamma\circ(h\circ e_i)$。其中 $h\circ e_i$ 为 $C^1$，取值于 $I$，两个参数端点是 $h(p_i)$ 与 $h(p_{i+1})$。命题 3.2 给出
$$
\int_{F\circ e_i}\omega=G(h(p_{i+1}))-G(h(p_i)).
$$
四项相加，每个顶点的值各出现一次正号和一次负号，所以总和为零。这个论证不要求 $h$ 沿任何一条边单调。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 在定理 4.6 所用的坐标映射 $\Phi(r,\theta)=r e(\theta)$ 下，$x\,dx+y\,dy$ 拉回为 $r\,dr$，这可由对 $x^2+y^2=r^2$ 求微分得到。又由 $\Phi^*\eta=d\theta$，知 $-y\,dx+x\,dy$ 拉回为 $r^2\,d\theta$。故
$$
\Phi^*\alpha=r u(r)\,dr+r^2v(r)\,d\theta.
$$
沿 $c_\rho$，半径不变，角度增加 $2\pi$，所以积分为 $2\pi\rho^2v(\rho)$。这个计算不需要先假设闭性。

由式 (4.2)，又因为 $\Phi$ 满射且雅可比行列式 $r$ 处处为正，$\alpha$ 闭当且仅当 $(r^2v(r))'=0$，也就是 $r^2v(r)$ 在 $(a,b)$ 上为常数。闭性成立时，由定理 4.6，恰当性等价于这个常数为零。因此 $\alpha$ 恰当当且仅当 $v\equiv0$，对 $u$ 没有额外条件。此时任取 $\rho_*\in(a,b)$，一个势函数为
$$
f(x,y)=\int_{\rho_*}^{r(x,y)}s u(s)\,ds.
$$
确实，$df=r u(r)\,dr=u(r)(x\,dx+y\,dy)=\alpha$，且 $f$ 为 $C^2$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 若 $|w|<R$，将圆心移向原点而保持半径不变：
$$
H(s,t)=(1-s)w+R e(2\pi t),\qquad 0\le s,t\le1.
$$
由于 $|H(s,t)|\ge R-(1-s)|w|>0$，变形始终在穿孔平面内。每个 $s$ 给出闭路，两端曲线光滑。$\eta$ 由例题 4.2 知为 $C^1$ 闭形式，故命题 4.3 给出原积分等于圆心在原点的圆周周期，即 $2\pi$。

若 $|w|>R$，保持圆心不动而缩小半径，取 $H(s,t)=w+(1-s)R e(2\pi t)$。此时 $|H(s,t)|\ge |w|-(1-s)R>0$。同一命题适用，末端为位于 $w$ 的常值闭路，故原积分为零。

若 $|w|=R$，某个 $t$ 满足 $e(2\pi t)=-w/R$，曲线便经过原点。$\eta$ 在该点无定义，所以这不是本章定义的线积分。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 三条曲线的半径都在 $[3/2,5/2]$ 内，且有相同的首尾点。由定理 4.6，写 $\alpha=df+c\eta$，其中 $c=I(\alpha)/(2\pi)$，并记 $B=f(q)-f(p)$。由式 (4.1)，三条路上的 $df$ 积分都是 $B$。又因 $\Phi^*\eta=d\theta$，$\eta$ 沿三条路的积分分别是 $5\pi/2,-3\pi/2,\pi/2$；这里用的是沿路连续记录的角，而不是终点处随意选的角。

已知的两个读数给出
$$
7=B+\tfrac{5\pi}{2}c,\qquad 1=B-\tfrac{3\pi}{2}c.
$$
相减得 $6=4\pi c$，故 $c=3/(2\pi)$，$I(\alpha)=3$，并且 $B=13/4$。所以
$$
\int_{\gamma_0}\alpha=B+\tfrac\pi2 c=4.
$$
减去 $\frac{3}{2\pi}\eta$ 后，剩下 $df$，任意从 $p$ 到 $q$ 的分段 $C^1$ 路径都给出读数 $13/4$。这个倍数也是唯一的：要使减去后的两条已知路径读数相同，所减倍数乘以 $5\pi/2-(-3\pi/2)$ 必须等于 $6$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 由定理 4.6 的证明，$\Phi^*\alpha$ 在整个条带 $(a,b)\times\mathbb R$ 上有势 $F$，这一步不要求 $I(\alpha)=0$。在 $U_+$ 内，每点有唯一的角 $\theta_+\in(0,2\pi)$；在 $U_-$ 内，每点有唯一的角 $\theta_-\in(-\pi,\pi)$。这两个角函数各自在其域内光滑：在任一点附近可用定理证明中的旋转坐标公式，并把邻域缩小到角仍落在指定区间内。因此 $F(r,\theta_+)$ 和 $F(r,\theta_-)$ 各自给出一个势，由链式法则它们的微分都是相应限制下的 $\alpha$。

对任意选取的 $f_+,f_-$，重叠部分上有 $d(f_+-f_-)=0$。在上半环内，两点可用径向线段与留在上半环内的圆弧相连；下半环内也一样。沿这些路用式 (4.1)，得到差值在每个半环上各为常数。

取 $\rho\in(a,b)$，记 $z_{\mathrm{up}}=(0,\rho)$、$z_{\mathrm{down}}=(0,-\rho)$。从 $z_{\mathrm{up}}$ 逆时针经负 $x$ 轴到 $z_{\mathrm{down}}$ 的半圆在 $U_+$ 内；继续走回 $z_{\mathrm{up}}$ 的半圆在 $U_-$ 内。由式 (4.1)，两段相加得
$$
\begin{aligned}
I(\alpha)
&=f_+(z_{\mathrm{down}})-f_+(z_{\mathrm{up}})
  +f_-(z_{\mathrm{up}})-f_-(z_{\mathrm{down}})\\
&=D_{\mathrm{down}}-D_{\mathrm{up}}.
\end{aligned}
$$
若两个常数相同，把 $f_-$ 加上 $D_{\mathrm{up}}$，它便在整个重叠部分与 $f_+$ 一致。两个开集覆盖 $A$，拼成的函数局部等于其中一个势，故是全域上的 $C^2$ 势。反之，加常数只能把两个差值同时平移同一个量；若两者不同，就不能使它们同时变成零。因此能拼合当且仅当 $I(\alpha)=0$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 例题 4.2 中的求导计算在平移后仍成立，所以 $\eta_p,\eta_q$ 限制到 $U$ 都是 $C^1$ 闭形式。计算 $\eta_h$ 的积分时，将曲线整体平移 $-h$，就变成计算 $\eta$ 的积分：平移不改曲线的导数，系数也按定义变成了 $\eta$ 的系数。

在以 $p$ 为圆心、半径为 $1/2$ 的圆上，$\eta_p$ 的积分是 $2\pi$；对 $\eta_q$，平移后圆心距原点 $2$，大于半径，故由练习 4.2 的计算知积分为零。同理，以 $q$ 为圆心的小圆上，$\eta_p$ 的积分为零，$\eta_q$ 的积分为 $2\pi$。所以 $\alpha$ 在这两个小圆上的积分分别为 $2\pi\lambda$ 和 $2\pi\mu$。由式 (4.1)，若 $\alpha$ 恰当，两者必须都为零，即 $\lambda=\mu=0$；反过来此时 $\alpha=0$，有常值势。

现在取 $\lambda=1,\mu=-1$。以原点为圆心、半径为 $R>0$ 的圆在 $U$ 内恰好要求 $R\ne1$。对 $\eta_p$ 和 $\eta_q$，平移后的圆心距原点都为 $1$。由练习 4.2，若 $R<1$，两个积分都为零；若 $R>1$，两个积分都为 $2\pi$。因此两项之差在每条这样的圆周上都为零，而以 $p$ 为圆心的小圆仍给出 $2\pi$。这些同心圆没有分别检验两个孔。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 两个形式在全平面上光滑，并且
$$
d\eta=2\,dx\wedge dy,\qquad
d(x\eta)=d(-xy\,dx+x^2\,dy)=3x\,dx\wedge dy.
$$
在 $p_i$ 到 $p_{i+1}$ 的线性参数下，被积函数 $xy'-yx'$ 恒等于 $c_i$。因此 $\eta$ 在该边的积分是 $c_i$，而 $x\eta$ 的积分是
$$
c_i\int_0^1\bigl((1-t)x_i+tx_{i+1}\bigr)\,dt
=\frac12(x_i+x_{i+1})c_i.
$$
若某条多边形边含有剖分顶点，沿各子段相加仍是上述整边积分。对这两个形式分别应用定理 5.6，便得到面积和一阶矩的公式。

所给薄片可以沿 $x=1$、$y=1$ 划成三个矩形，再将每个矩形剖成两个三角形，故符合公式的条件。按题中顺序，$c_i$ 依次为 $0,3,2,1,2,0$，从而
$$
|R|=\frac{8}{2}=4,\qquad
\iint_R x\,dx\,dy=\frac{18+8+2+2}{6}=5.
$$
所以 $\bar x=5/4$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 按各块的逆时针方向，误留下的是 $[A,B]_{\to}$、$[B,M]_{\to}$、$[M,A]_{\to}$。没有任何一条短边能单独与长边配对，但后两段合起来正好反向走完整条长边。对给定的 $\omega$，三段上都有 $dy=0$，积分分别为 $2,-3/2,-1/2$，合计为零。误判的是哪些边属于几何边界，并不是这三段的积分和。

连接 $M$ 与 $C$，把上方的 $ABC$ 分成 $AMC$ 和 $MBC$。现在 $AM$、$MB$ 都是上下两块各自的一条完整边，$MC$ 和 $MD$ 也各有两块相邻，符合定义 5.5。消去共享边后，外边界依次为 $A\to D\to B\to C\to A$。

$\omega$ 在全平面上光滑，且 $Q_x-P_y=1$。由定理 5.6，所求积分等于区域面积。上下两部分分别是以 $AB$ 为底、高为 $1$ 的三角形，各有面积 $1$，所以积分为 $2$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 分别对两个三角形使用定理 5.3。斜边在 $T_1$ 的正向边界上取 $e$ 的方向，在 $T_2$ 的正向边界上则反向。因此
$$
\iint_{T_1}d\omega_1+\iint_{T_2}d\omega_2
=I_{\partial}+\int_e(\omega_1-\omega_2).
$$
这里每个二形式的积分都以标准平面取向计算。故 $I_{\partial}$ 减去两个面积积分之和，等于 $-\int_e(\omega_1-\omega_2)$。

设 $\omega_i=P_i\,dx+Q_i\,dy$。斜边上任意子段的两侧贡献都能抵消，当且仅当
$$
(P_1+Q_1)(s,s)=(P_2+Q_2)(s,s)
\qquad(0\le s\le1).
$$
这是两个形式在斜边切向 $(1,1)$ 上取值相同的条件。取参数 $(s,s)$，在任意子段上的差积分就是两边差值的普通积分，方向反过来只会改变符号。若差值处处为零，所有子段都抵消；若在某处不为零，由连续性可找到一个子区间，在其上差值保持同一严格符号，该子段就不能抵消。

当 $\omega_1=dy$、$\omega_2=0$ 时，两个外微分都为零，而 $\int_e dy=-1$。代入等式得 $I_{\partial}=1$。直接看外边，也只有正方形右边向上的一段有非零贡献，正好为 $1$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 把外矩形和两孔各边所在的横、纵坐标都用作网格线。保留两孔之外的闭矩形，各加一条对角线，就得到定义 5.5 的剖分。记两个闭正方形为 $H_p,H_q$，逆时针孔边为 $\Gamma_p^+,\Gamma_q^+$，外矩形的逆时针边界为 $\Gamma_0^+$。

$\alpha_s$ 是把例 5.9 的 $\alpha$ 平移到以 $s$ 为中心所得的形式。因此它在去掉 $s$ 的平面上是闭的。把例题中方圈的各边参数平移同样的向量，被积函数不变，故沿以 $s$ 为中心的正方形逆时针积分是 $2\pi$。反过来，$\alpha_p$ 在整个 $H_q$ 的开邻域上光滑且闭，$\alpha_q$ 在整个 $H_p$ 的开邻域上也如此。把各正方形剖成两个三角形，定理 5.6 给出这两个交叉的边界积分均为零。

$x\,dy$ 在每个逆时针孔边上的积分等于该正方形的面积 $1$，也是定理 5.6 的直接应用。所以
$$
\int_{\Gamma_p^+}\omega=1+2\pi,\qquad
\int_{\Gamma_q^+}\omega=1-4\pi.
$$
$\omega$ 在去掉 $p,q$ 的平面上光滑，$d\omega=dx\wedge dy$。带孔区域的面积为 $24-1-1=22$。由推论 5.7，
$$
\int_{\Gamma_0^+}\omega=22+(1+2\pi)+(1-4\pi)=24-2\pi.
$$
实际边界保持外圈逆时针而反转两个孔边，故总积分为 $22$。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 记 $g=Q_x-P_y$。因 $U$ 开，对固定的 $p\in U$，足够小的闭圆盘 $\overline B(p,h)$ 包含在 $U$ 中，而 $T_{p,h}\subset\overline B(p,h)$。这个三角形面积为 $h^2/2$，所以由定理 5.3，
$$
\frac{2}{h^2}\int_{\partial T_{p,h}}\omega
=\frac{2}{h^2}\iint_{T_{p,h}}g\,dx\,dy.
$$
右端是 $g$ 在该三角形上的平均值。它与 $g(p)$ 的差的绝对值不超过
$$
\sup_{z\in\overline B(p,h)}|g(z)-g(p)|,
$$
由 $g$ 在 $p$ 连续，该上界趋于零，得到所求极限。若在趋于零的一列 $h_k$ 上边界积分为零，则沿该列取极限给出 $g(p)=0$。若每一点都满足条件，便有 $g=0$ 于 $U$，即 $d\omega=0$。

只测一个固定点不够。取 $p=(0,0)$，在全平面上令
$$
\omega=\left(\frac{x^2}{2}-xy\right)dy.
$$
这时 $g(x,y)=x-y$。交换 $x,y$ 保持 $T_{p,h}$ 和普通面积不变，却使 $g$ 变号，故 $g$ 在该三角形上的积分恒为零。由定理 5.3，每个对应的边界积分也为零。然而 $g(\varepsilon,0)=\varepsilon$，对任意小的 $\varepsilon>0$ 都不为零。因此 $\omega$ 在原点的任何邻域上都不闭。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 先按定义相乘：
$$
\alpha\wedge\beta=xy\,dy\wedge dz+yz\,dx\wedge dz.
$$
第一项微分中只有 $y\,dx$ 能留下，第二项微分中只有 $z\,dy$ 能留下。第二项需要把 $dy\wedge dx$ 重排为 $-dx\wedge dy$，故
$$
d(\alpha\wedge\beta)=(y-z)\,dx\wedge dy\wedge dz.
$$
再用 $d\alpha=dx\wedge dy+dz\wedge dx$、$d\beta=dy\wedge dz$ 检查。$d\alpha\wedge\beta$ 只留下 $y\,dx\wedge dy\wedge dz$；$\alpha\wedge d\beta$ 只留下 $z\,dx\wedge dy\wedge dz$。因 $\deg\alpha=1$，二者确为相减，得到同一结果。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 拉回后 $dx,dy,dz$ 分别成为 $du,dv,v\,du+u\,dv$。三项的 $du\wedge dv$ 系数依次是 $-uv,-uv,uv$，因此 $F^*\omega=-uv\,du\wedge dv$。另一方面，
$$
d\omega=dx\wedge dy\wedge dz+dy\wedge dz\wedge dx+dz\wedge dx\wedge dy
=3\,dx\wedge dy\wedge dz.
$$
三个坐标循环排列都是偶排列。由于 $dF$ 的定义域为二维，三个像向量必相关，所以 $F^*(d\omega)=0$；也可直接楔入 $v\,du+u\,dv$ 得零。二维域上二形式却可以非零，因此这不迫使 $F^*\omega$ 为零。其外微分为零，正与 $F^*d\omega$ 一致。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 对三项的系数求微分并保持次序，得到 $d\omega=(1+1-2)\,dx\wedge dy\wedge dz=0$。在式（6.4）中，$k=2$ 给因子 $t$，三个原系数都是线性的，换到 $t(x,y,z)$ 又给因子 $t$。令 $E=x\partial_x+y\partial_y+z\partial_z$，则所求原形式为 $\tfrac13\omega(E,\cdot)$。代入第一个向量得到
$$
\omega(E,\cdot)=z(x\,dy-y\,dx)+x(y\,dz-z\,dy)-2y(z\,dx-x\,dz)
=-3yz\,dx+3xy\,dz .
$$
所以 $\eta=-yz\,dx+xy\,dz$。直接微分得
$d\eta=z\,dx\wedge dy+2y\,dx\wedge dz+x\,dy\wedge dz=\omega$，因为 $2y\,dx\wedge dz=-2y\,dz\wedge dx$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 在整个参数积上，$H^*\omega=(x+ty)\,dy$，不含 $dt$，故 $K_H\omega=0$，第一项 $d(K_H\omega)=0$。但 $d\omega=dx\wedge dy$，所以
$$
H^*(d\omega)=(dx+t\,dy+y\,dt)\wedge dy
=dx\wedge dy+dt\wedge(y\,dy).
$$
因此 $K_H(d\omega)=\int_0^1y\,dy\,dt=y\,dy$，这里积分变量是 $t$，结果仍是一形式。两端的差为 $(x+y)\,dy-x\,dy=y\,dy$，完全由第二项给出。原形式不闭，且这次第二项并不为零。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 第一种计算给
$$
F^*\omega=(u-v)(du+dv)\wedge(dw+v\,du+u\,dv)
=(u-v)(du+dv)\wedge dw+(u-v)^2du\wedge dv .
$$
后项的微分为零，因为系数只依赖 $u,v$；前项微分为 $(du-dv)\wedge(du+dv)\wedge dw=2\,du\wedge dv\wedge dw$。

在目标中 $d\omega=dy^2\wedge dy^1\wedge dy^3=-dy^1\wedge dy^2\wedge dy^3$。$DF$ 的前两行为 $(1,1,0),(1,-1,0)$，末列的末项为一，故 $\det DF=-2$。拉回得到 $-(-2)\,du\wedge dv\wedge dw$，与第一种计算相同。若误取绝对行列式，第二种计算就会给出相反符号。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 记 $r=|x|$。外球面上 $M$ 的外法向是 $x/b$，故 $X\cdot n=1/b^2$，面积为 $4\pi b^2$，通量为 $4\pi$。内球面外法向指向被挖去的里层，是 $-x/a$，故 $X\cdot n=-1/a^2$，通量为 $-4\pi$。两项相加为零。

在 $r>0$ 处，逐坐标求导得 $\operatorname{div}(x r^{-3})=3r^{-3}-3r^{-5}\sum_i x_i^2=0$，所以区域内的积分也为零。填掉内球会让区域包含原点，而 $x/r^3$ 在原点未定义并沿径向发散，不能作为充满整个闭球的光滑场供 Stokes 定理使用。只用外球面的话，漏掉的正是内球面的负通量。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 图形参数 $(x,y)\mapsto(x,y,x^2+y^2)$ 的两个切向量的叉积为 $(-2x,-2y,1)$，所以以圆盘的通常方向参数化，正对应向上定向。诱导的圆周方向是逆时针。在 $\partial S$ 上取 $(\cos\theta,\sin\theta,1)$，有 $x\,dy-y\,dx=d\theta$，故边界积分为 $2\pi$。

令 $\Psi$ 为上述图形参数。在圆盘上，$\Psi^*\alpha$ 是 $(x^2+y^2)(x\,dy-y\,dx)$。对它微分：
$$
d(\Psi^*\alpha)=4(x^2+y^2)\,dx\wedge dy.
$$
确切地说，$d(x^2+y^2)\wedge(x\,dy-y\,dx)$ 和 $(x^2+y^2)d(x\,dy-y\,dx)$ 各贡献 $2(x^2+y^2)\,dx\wedge dy$。在单位盘上积分得到 $\int_0^{2\pi}\int_0^1 4r^3\,dr\,d\theta=2\pi$。这是直接拉回一个二形式，已由两个参数切向量决定系数；若再乘曲面面积放大率，就把积分要素计算两次。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 在南北极之外，设 $x=\sqrt{1-z^2}\cos\phi$、$y=\sqrt{1-z^2}\sin\phi$。则 $y\,dx-x\,dy=-(1-z^2)d\phi$，所以 $\lambda=-(1+z)d\phi$，$d\lambda=-dz\wedge d\phi$。为核对外向的符号，记这个参数化为 $p(z,\phi)$，直接可得 $\partial_zp\times\partial_\phi p=-p$。对有序参数 $(z,\phi)$，外向面积形式因此正是 $-dz\wedge d\phi$。南极处 $1-z=2$，原来的坐标表达式光滑；两种形式在南极附近除去该点处相同，连续性将等式延到南极。

若 $\lambda$ 能光滑延拓到整个球面，等式 $d\lambda=\sigma$ 也会由连续性延到北极。式（7.1）会推出 $\int_{S^2}\sigma=0$，与单位球面的面积 $4\pi$ 矛盾。因此局部原形式无法作为这个全局原形式延过去。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** $df=(1+x^2)^{-1}dx$，系数非负且在 $|x|\ge1$ 时不超过 $x^{-2}$，故可积。对 $[-R,R]$，诱导边界为带负号的左端与带正号的右端，式（7.1）给出
$$
\int_{-R}^R df=f(R)-f(-R)=2\arctan R .
$$
令 $R\to\infty$ 得整线积分为 $\pi$。整条 $\mathbb R$ 没有有限边界，但 $f$ 没有紧支集，两端极限分别为 $-\pi/2,\pi/2$，远端的边界项并未在取极限时消失。定理需要的是原形式的紧支集，不只是它的微分可积，所以这里不矛盾。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 因 $\eta$ 已是 $C$ 的顶次形式，有 $d_C\eta=0$。因此
$$
d\alpha=\varphi'(t)\,dt\wedge\eta=(-1)^m\varphi'(t)\,\eta\wedge dt.
$$
在指定的积定向下，按坐标上的累次积分（或取 $C$ 上的单位分解逐项计算）得到
$$
\int_{C\times[0,1]}d\alpha=(-1)^m\bigl(\varphi(1)-\varphi(0)\bigr)\int_C\eta .
$$
另一方面，将 $t=1$ 的外向向量 $\partial_t$ 移到整个基的前面要跨 $m$ 个方向，所以该端相对于 $C$ 的符号为 $(-1)^m$；$t=0$ 处外向为 $-\partial_t$，符号为 $(-1)^{m+1}$。两端分别把 $\varphi$ 取成 $\varphi(1),\varphi(0)$，相加恰得到同一个式子。在题给例子中 $m=1$、$\int_C\eta=2\pi$、$\varphi(1)-\varphi(0)=1$，所求为 $-2\pi$。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 沿正向走一圈，$\cos\theta$ 和 $\sin(2\theta)$ 的积分都消失，只余 $3\cdot2\pi=6\pi$。因 $\eta$ 的积分为一，所给形式的类是 $6\pi[\eta]$。角参数中减去 $6\pi\eta=3\,d\theta$ 后，剩下 $(2\cos\theta-\sin(2\theta))d\theta$；函数 $2\sin\theta+\tfrac12\cos(2\theta)$ 的导数恰好给它，而且函数是周期的，所以确实给出圆上的单值原函数，而不只是角坐标中的局部原函数。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 令 $R^2=x^2+y^2$。两系数的交叉导数之差为
$$
\partial_x(x/R^2)-\partial_y(-y/R^2)
=\frac{R^2-2x^2+R^2-2y^2}{R^4}=0,
$$
故 $d\omega=0$。限制到单位圆后 $\omega=d\theta$（周期参数表达），积分为 $2\pi$，任何全局恰当形式的闭路积分都为零，故非恰当。对任意闭一形式 $\xi$，取 $c=(2\pi)^{-1}\int_{S^1}\xi$。则 $\xi-c\omega$ 在圆周上的类为零；第八章的径向收缩给出限制到圆周的上同调同构，所以 $\xi-c\omega$ 在穿孔平面上恰当。若另一系数 $c'$ 也可行，相减并在圆上积分得 $(c-c')2\pi=0$，故 $c=c'$；原函数允许加常数，不要求唯一。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 在穿孔平面上 $x^2+y^2$ 严格正，
$$
\beta=d\left(\tfrac12\log(x^2+y^2)\right).
$$
这个函数全局光滑且单值，故 $\beta$ 的闭路积分全为零。相比之下，$\omega$ 测量的是绕原点转动的角增量，局部可写为角的微分，但在单位圆上一圈积了 $2\pi$，不能来自全局单值函数。径向与角向的分子不同，即使出现相同的尺度因子，也不会产生相同周期。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 在乘积空间中拉回得
$$
H^*\omega=(tx)d(ty)=t^2x\,dy+dt\wedge(txy).
$$
因此 $K\omega=xy/2$。又 $d\omega=dx\wedge dy$，
$$
H^*(d\omega)=d(tx)\wedge d(ty)
=t^2dx\wedge dy+dt\wedge t(x\,dy-y\,dx),
$$
所以 $K(d\omega)=(x\,dy-y\,dx)/2$。相加 $dK\omega+K(d\omega)=x\,dy$，恰为从恒等映射的拉回减去常映射的拉回；后者对正次数形式是零。若漏掉 $K(d\omega)$，这里只会得到 $(y\,dx+x\,dy)/2$，并不等于 $\omega$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 在实线参数 $\theta$ 下，$g_m\circ\gamma(\theta)=e^{im\theta}$；沿该参数拉回角形式就是 $m\,d\theta/(2\pi)$，所以 $g_m^*\eta=m\eta$。因此该映射在一维上同调上的作用是乘 $m$，包括 $m=0$ 的常映射和 $m<0$ 的反向情形。若两映射光滑同伦，定理 8.1 要求它们在上同调上的拉回相同；由于 $[\eta]\ne0$，乘 $m$ 与乘 $n$ 相同只可能 $m=n$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 两个开弧均同胚且微分同胚于开区间，所以各自连通且 $H^1=0$。交叠去掉了两个点，留下两个分量，故 $H^0(W)=\mathbb R^2$。若 $U,V$ 上的常数分别为 $a,b$，交叠差是 $(a-b,a-b)$，像恰为对角直线。正合性给 $H^1(S^1)\simeq\mathbb R^2/\{(s,s):s\in\mathbb R\}$，是一维。对球面，交叠圆柱连通，其 $H^0$ 只有一份常数，所以两块常数的差可以覆盖交叠全空间，不能在一次上同调中留下同样的类。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** $\sigma$ 是将坐标向量场 $(x,y,z)$ 与标准三维体积形式收缩后限制到球面，恰为外向面积形式。在坐标 $(\theta,z)$ 中，$X_\theta\times X_z=X$，故 $\sigma$ 对应 $d\theta\wedge dz$。因此
$$
\int_{S^2}(c+z)\sigma
=\int_{-1}^1\int_0^{2\pi}(c+z)\,d\theta\,dz=4\pi c.
$$
由第 9.3 节，形式恰当当且仅当 $c=0$。此时可取全局原一形式 $\tfrac12(x\,dy-y\,dx)|_{S^2}$：其微分是 $dx\wedge dy|_{S^2}$，在 $(\theta,z)$ 坐标中为 $z\,d\theta\wedge dz=z\sigma$。两边都是光滑全局形式，因此这条在极点外证得的等式也延伸到极点。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 原顺序中以 $(a,b)$ 提升 $\eta$，即 $a|_W-b|_W=\eta$。交换顺序后，$(b,a)$ 提升的是 $-\eta$；要提升同一个 $\eta$，可改用 $(-b,-a)$。因此粘成全局代表的是 $-db$ 与 $-da$，正好是原来全局代表的负号。故连接映射对同一个交叠类变号。若同时改变交叠类的生成元符号，则两种变化还可彼此抵消，这和两个开集的几何本身未改变相容。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 在交叠上，由 $d\eta=0$，
$$
d\chi_1\wedge\eta-d\chi_2\wedge\eta
=d\bigl((\chi_1-\chi_2)\eta\bigr).
$$
两截止在每个极点的某个共同邻域中相等，故 $(\chi_1-\chi_2)\eta$ 可以在两个极点附近作零延拓，成光滑的球面一形式。两边均是光滑全局形式，所以上式同时给了差形式的全局原像，证明同类。这个证明确切显示了换截止改变的是哪个恰当项。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** $S^n$ 去两个不同极点所得的两块都微分同胚于 $\mathbb R^n$，交叠微分同胚于 $S^{n-1}\times(-1,1)$；对第二因子作直线收缩得到与 $S^{n-1}$ 的光滑同伦等价。因 $n\ge2$，交叠连通，零次差 $\mathbb R^2\to\mathbb R$ 满射，加上两块均无一次上同调，正合列给出 $H^1_{\mathrm{dR}}(S^n)=0$。对 $k\ge2$，两块的第 $k-1$ 与第 $k$ 次上同调都消失，于是
$$
H^k_{\mathrm{dR}}(S^n)\simeq H^{k-1}_{\mathrm{dR}}(S^{n-1}).
$$
以 $S^1$ 的一次上同调 $\mathbb R$、更高次为零作归纳基础，得到 $H^n_{\mathrm{dR}}(S^n)=\mathbb R$，$0<k<n$ 时为零，高于维数时也为零。零次由球面连通给 $\mathbb R$。一次必须单独算，正是因为前一项涉及交叠的 $H^0$ 而两块的 $H^0$ 不为零。

</div>


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

若 $f\,\mathrm dx=du$ 且 $u$ 紧支集，则 $\int_{\mathbb R}f=u(+\infty)-u(-\infty)=0$。反之，若全积分为零，令 $u(x)=\int_{-\infty}^x f(s)\,\mathrm ds$。它在 $f$ 支集左侧为零，在右侧等于全积分也为零，中间光滑且导数为 $f$，故是所求紧支集原函数。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

闭性给 $\partial_x b-\partial_t a=0$，故
$$
\frac{\mathrm d}{\mathrm dx}\Pi\omega
=\int_{\mathbb R}\partial_x b(x,t)\,\mathrm dt
=\int_{\mathbb R}\partial_t a(x,t)\,\mathrm dt=0.
$$
$\Pi\omega$ 在横向有紧支集，因而这个常数为零。于是 $u(x,t)=\int_{-\infty}^t b(x,s)\,\mathrm ds$ 在足够大的正、负 $t$ 均为零，横向也紧支集。直接求导得 $\partial_t u=b$，$\partial_x u=\int_{-\infty}^t\partial_s a\,\mathrm ds=a$，故 $du=\omega$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

必要性由 Stokes 定理和乘积积分给出：$(\int f)(\int g)=0$。若 $\int f=0$，令 $F(x)=\int_{-\infty}^x f$，则 $F$ 紧支集，且
$$
d\bigl(F(x)g(t)\,\mathrm dt\bigr)=f(x)g(t)\,\mathrm dx\wedge\mathrm dt .
$$
若 $\int g=0$，令 $G(t)=\int_{-\infty}^t g$，选原像 $-f(x)G(t)\,\mathrm dx$。求导时 $\mathrm dt\wedge\mathrm dx=-\mathrm dx\wedge\mathrm dt$，所以仍给同一二形式。这证明充要条件，且两种原像都实际紧支集。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

设分量 $M_1,\ldots,M_r$，有限不交并上的形式复形是各分量的直和。由定理 10.2，
$$
H_c^n(M)\cong\mathbb R^r,\qquad
[\omega]\longmapsto\bigl(\int_{M_1}\omega,\ldots,\int_{M_r}\omega\bigr).
$$
若 $r\ge2$，在第一分量选单位积分形式，第二分量选负单位积分形式，其余取零。这给总积分为零但分量向量为 $(1,-1,0,\ldots,0)$ 的例子，故非恰当。恰当要求所有分量的积分各自为零。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

取 $\mathbb R$ 上在零附近恒为一的紧支集光滑函数 $\rho$。则 $\rho(x)\mathrm dx$ 拉回到 $(0,1)$ 后仍在任意靠近零的正点非零，支集中有趋于零却在 $(0,1)$ 内无极限的点列，所以不紧。反过来，$(0,1)$ 上的紧支集离两个端点有正距离，零延拓在端点附近本来就恒零，故光滑且仍紧支集。这一区别也解释了为何局部形式可以向外拼接，普通开包含的拉回却未必保紧性。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

$|z^m|=|z|^m$，所以紧集的原像有界；又闭，故紧。非零目标 $w$ 有 $m$ 个相异的 $m$ 次根。每个根处的复导数 $m z^{m-1}$ 非零，对实二维切空间是非零复数乘法，其实行列式为 $|mz^{m-1}|^2>0$，故每个原像贡献 $+1$。由 (11.2)，次数为 $m$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

$A$ 可逆，所以适当，任一目标点有唯一原像；该原像贡献 $\operatorname{sgn}\det A$。直接计算时，若 $\omega=h(y)\,\mathrm dy^1\wedge\cdots\wedge\mathrm dy^n$，
$$
\int A^*\omega
=\det A\int h(Ax)\,\mathrm dx
=\frac{\det A}{|\det A|}\int h(y)\,\mathrm dy.
$$
普通变量替换除去了体积伸缩的绝对值，只留下定向的正负，因此次数不是一般的 $\det A$ 数值。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

取环面上一组标准角坐标的常系数形式 $\omega=\mathrm dx^1\wedge\cdots\wedge\mathrm dx^n$，其积分为一。拉回为 $\det A\,\omega$，故次数是 $\det A$。若 $\det A\ne0$，线性微分处处可逆，且实空间上可解 $Ax=y$，故环面上满射；每个值的原像都带同一个定向号，(11.2) 因而给 $|\det A|$ 个原像。若 $\det A=0$，拉回体积元恒为零；还可取非零整数向量 $v$ 使 $A^{\mathsf T}v=0$（先找有理核向量，再清分母），于是像落在非平凡环面特征 $e^{2\pi\mathrm i\,v^{\mathsf T}x}$ 的值为一的集合中，确实不满射。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

$t=0$ 给恒等映射，适当且度数一。固定 $t>0$ 时，两端均有 $x+tx^2\to+\infty$，所以每个紧集逆像有界而闭，仍然适当。它省略所有低于 $-1/(4t)$ 的点，故取一个这样的空原像正则值，由 (11.2) 得次数零。可是 $(x,t)=(-m,1/m)$ 映到同一个紧集 $\{0\}$，其源中的 $x$ 无界。因此整个柱体上的 $H$ 并不适当，(11.2) 的单次计算没有违反命题 11.2。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

若 $f$ 漏掉目标点 $y$，它因原像空而自动是正则值，(11.2) 便给度数零。若源紧、目标非紧，连续像紧而不可能覆盖整个目标，故次数为零。反过来，在圆周上取 $f(e^{\mathrm it})=e^{\mathrm i\pi\sin t}$。角度 $\pi\sin t$ 取得从 $-\pi$ 到 $\pi$ 的全部值，所以满射。但它通过 $e^{\mathrm i s\pi\sin t}$（$0\le s\le1$）同伦到常映射；柱体紧，故同伦适当。常映射在一形式的拉回为零，次数为零，因此这个满射仍为零次。

</div>

## 第十二章

[返回本章习题](12_cech_de_rham_and_good_covers.md#习题)

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 在每个非空的 $U_{ij}$，$d(f_i-f_j)=0$；该交集连通，故 $c_{ij}$ 为常数。在三重交集，$c_{jk}-c_{ik}+c_{ij}=0$，三个局部原函数各消去一次。若换 $f_i$ 为 $f_i+a_i$，差链增加 $a_i-a_j=-(\delta a)_{ij}$，只有同调代表改变。若 $c=\delta b$，给局部原函数加上常数 $b_i$，新差 $f_i+b_i-f_j-b_j=c_{ij}-(\delta b)_{ij}=0$，所以这些函数可拼成全域原函数。反过来，若 $f$ 是全域原函数，则 $f_i-f|_{U_i}=a_i$ 是常数，$c=-\delta a$。这也核对了正文将 $\alpha$ 送到 $-\delta f$ 的符号约定。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 两张图都有非空交集，所以神经为含两个顶点和一条边的一单形。它可缩，二次上同调为零；误用定理会据此断言 $H^2_{\mathrm{dR}}(S^2)=0$。但交集是去掉两个极点的开圆柱，同伦等价于圆周，其 $H^1_{\mathrm{dR}}$ 非零，故覆盖不是好覆盖。定理的全局形式到总复形的比较仍成立；失败的是把交集上的整列换成零次常函数的第二个比较。第 9 章反而正靠该交集的一次类，通过连接映射得到球面的顶次类。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 每个角度到最近中心的角距离至多 $\pi/3$，所以必在其中一条开弧内。中心间短角距为 $2\pi/3<\pi$，每对交集是一条开弧；但任意点的最近一对中心也不可能把另外一个中心同时放到角距小于 $\pi/2$ 的范围内。例如从对 $0,1$ 交集的角区间 $(\pi/6,\pi/2)$ 看，距第三中心 $4\pi/3$ 的角距离大于 $\pi/2$；其余两对用旋转同理。神经是三角形的边界，没有面，所以所有一上链闭。对递增边数据 $(c_{01},c_{02},c_{12})$，若是余边界则 $c_{01}+c_{12}-c_{02}=0$。反过来令顶点数据 $a_0=0,a_1=c_{01},a_2=c_{02}$，此条件恰保证 $a_2-a_1=c_{12}$。故余边界是一个余维一子空间，$H^1_{\mathrm{dR}}(S^1)\cong\mathbb R$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 用 $d f=\delta\beta$，有 $d(\delta f)=\delta(df)=\delta^2\beta=0$，所以 $\delta f$ 在非空三重交集上为常数；且 $\delta^2 f=0$，它是神经的二上闭链。$\beta$ 在 $(p,q)=(0,1)$，因此 $D\beta=\delta\beta+\alpha$；$f$ 在 $(1,0)$，所以 $Df=\delta f-df=\delta f-\delta\beta$。两式相加得到 $D(\beta+f)=\alpha+\delta f$，故对应的代表是 $-\delta f$。若漏了总微分里 $(-1)^p$，这两条局部差形式就不能相互抵消。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 顶点张成 $\mathbb R^{n+1}$。若某 $x\in S^n$ 对所有顶点内积都非正，求和等于 $x\cdot\sum_i v_i=0$，说明每项都零，与这些顶点张成全空间矛盾，所以确为覆盖。对一个非空真子集 $J$、$m=|J|\le n+1$，取 $y=\sum_{i\in J}v_i$。对每个 $j\in J$ 有 $y\cdot v_j=1-(m-1)/(n+1)>0$，故单位向量 $y/|y|$ 落在交集；若取全集，不可能让所有内积严格正而总和为零。每个非空交集可以光滑可缩：固定其中的 $x_0$，将 $(1-t)x+t x_0$ 归一化，其与每个约束顶点的内积始终严格正，因此分母不为零，且归一化后仍在交集。由此神经含所有真子面但不含最大面，正是所述单形边界。

</div>

## 第十三章

[返回本章习题](13_integration_pairing_and_de_rham_duality.md#习题)

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 普通 $H^0_{\mathrm{dR}}(\mathbb R^n)=\mathbb R$，正次数为零；紧支集上同调只有顶次一维，由积分同构到 $\mathbb R$。因此唯一非零的互补次数配对为 $(c,[\beta])\mapsto c\int\beta$，取单位积分的 $\beta$ 后就是两个实数相乘。当 $n>0$，若两侧都用普通上同调，则与非零 $H^0$ 互补的 $H^n$ 已经是零空间，不可能非退化。一个紧支集顶形式在普通上同调中可以恰当，但它的原像未必紧支集，正是这里的区别。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 采用练习 12.3 中的三个圆周开弧，再各乘 $\mathbb R$，非空交集都是开区间乘 $\mathbb R$，微分同胚于 $\mathbb R^2$，故是有限球型好覆盖。圆柱收缩到圆周，普通上同调在次数 $0,1$ 各一维，其余为零。由 (13.4)，紧支集上同调在次数 $2,1$ 各一维，其余为零。取光滑紧支集 $\rho(t)$，使 $\int_\mathbb R\rho(t)dt=1$。则 $1$ 与紧支集二形式 $\eta\wedge\rho(t)dt$ 的配对为一，$[\eta]$ 与紧支集一形式 $\rho(t)dt$ 的配对也为一；两者的积分都是 $\int_{S^1}\eta\cdot\int_\mathbb R\rho(t)dt=1$。这些代表均闭，而且支集位于圆周乘一个有限区间。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 若 $[\alpha]\ne0$，定理 13.3 与引理 13.4 给一个互补次数的 $[\beta]$ 使 $\int_N\alpha\wedge\beta\ne0$。闭流形紧，形式无须另外截断。拉回与外积交换，第 11 章的次数公式给
$$
\int_M f^*\alpha\wedge f^*\beta=(\deg f)\int_N\alpha\wedge\beta\ne0 .
$$
若 $f^*[\alpha]=0$，则左端按 (13.1) 的良定义性应为零，矛盾。故每个非零类都不会被拉回杀掉。这里无需 $f$ 局部保向或是覆盖，只需次数非零。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 将任一闭一形式 $\alpha$ 提升到 $\mathbb R^2$，由 Poincaré 引理写成 $dF$。因 $dF$ 对整数平移不变，$F(x+1,y)-F(x,y)$ 与 $F(x,y+1)-F(x,y)$ 都是常数，记作 $a,b$。于是 $F-ax-by$ 是周期函数，下降到环面上成为一个全局势，故 $[\alpha]=a[dx]+b[dy]$。两个类线性独立，因为沿两条坐标基本圈的积分分别给两个系数。又 $\int_{T^2}dx\wedge dy=1$，而反序外积给 $-1$，同阶自乘为零。所以在所给基下的配对矩阵为
$$
\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
其非退化性在这一例可直接从矩阵看见。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 定理 10.2 说连通定向的 $U$ 与 $M$ 各自的紧支集顶次上同调由积分同构到 $\mathbb R$；$M$ 紧使 $H_c^n(M)=H^n(M)$。零延拓不改变积分，所以在这两个一维辨认下给的是恒等映射，因而是同构。其配对对偶为零次普通上同调的限制 $H^0(M)\to H^0(U)$。两边连通时这就是将全局常数限制为同一个常数；(13.2) 说明两个恒等映射分别出现在不同方向，而不是把紧支集形式也做了限制。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 直接沿 $t$ 积分，$\pi_!\omega=\frac13\cos(2\pi x)$，故 $d(\pi_!\omega)=-(2\pi/3)\sin(2\pi x)\,dx$。另一方面
$$
d\omega=-\bigl(2\pi t^2+1\bigr)\sin(2\pi x)\,dx\wedge dt,
\qquad
\pi_!d\omega=-\bigl(2\pi/3+1\bigr)\sin(2\pi x)\,dx .
$$
边界端点的取向是 $t=1$ 为正、$t=0$ 为负，故边界项为 $[a(x,1)-a(x,0)]\,dx=\sin(2\pi x)\,dx$。比较两个答案，$\pi_!d\omega$ 是 $d(\pi_!\omega)$ **减去**这项，和（14.3）在 $p=0$ 时一致。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 拉回 $dy$ 得 $dy+\phi'(x)\,dx$，从而
$$
G^*\omega
=a(x,y+\phi(x))\,dy+
\bigl[b(x,y+\phi(x))+\phi'(x)a(x,y+\phi(x))\bigr]\,dx.
$$
每根纤维上 $dx=0$，所以新混出的项在（14.1）中不贡献积分。对固定的 $x$，$y\mapsto y+\phi(x)$ 是保方向的圆周平移，故 $dy$ 项的积分与原来的 $\int_0^1 a(x,y)\,dy$ 相同。这里角确实依赖底面位置；只有检查混入的底面微分，才能解释为何依然保持纤维积分。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 在 $x>0$、$x<0$ 上，$f$ 分别是光滑函数的复合与零函数。任取 $(0,t_0)$，先选一个 $t$ 有界的邻域，再让 $x>0$ 足够小。此时 $t-1/x$ 一直在 $\operatorname{supp}\rho$ 的左侧，故 $f$ 在该点的一整个邻域为零，横跨 $x=0$ 也光滑。固定 $x>0$ 后，支集只是 $\rho$ 的支集平移 $1/x$；固定 $x\le0$ 时支集为空。积分却在 $x>0$ 等于一、$x\le0$ 等于零。
取 $s\in\operatorname{supp}\rho$ 且 $\rho(s)\ne0$。当 $x_j=1/j$ 时，$(x_j,j+s)$ 全在支集，底面都落在紧区间 $[0,1]$，但纤维坐标发散。因此它不满足竖向紧支集条件。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 先沿 $z$ 积分时，$dz$ 已放在末尾，得到 $(\int f\,dz)\,dx\wedge dy$，再沿 $y$ 积分，结果为 $(\iint f\,dy\,dz)\,dx$。先沿 $y$ 积分时，底面坐标是 $x,z$，必须写成 $-f\,dx\wedge dz\wedge dy$，所以最后是 $-(\iint f\,dy\,dz)\,dx$。紧支集下标量的积分可交换，两个数值一样；负号只来自交换两个一维纤维方向后，复合纤维的定向被翻转。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 两个归一化系数的乘积积分等于一，因此 $\pi_!\omega=h(x)\,dx$。交换坐标后
$$
S^*\omega=-h(x)\rho(v)\tau(u)\,dx\wedge du\wedge dv,
$$
故 $\pi_!S^*\omega=-h(x)\,dx$。一般地，若丛同胚 $S$ 覆盖底面同胚 $\bar S$，用 $S$ 把底面向量的提升送到目标纤维上，然后在该纤维内换元。它若反转纤维取向，顶次形式的积分比沿目标纤维取正向积分多一个负号，所以 $\pi_!S^*\omega=-\bar S^*(\pi_!\omega)$。例中 $\bar S$ 正是恒等。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 此时 $\alpha=g'(x)\rho(t)\,dx$，$\beta=g(x)\rho'(t)$。因为 $\int_{\mathbb R}\rho'(t)\,dt=0$，有 $I\omega=0$；$k=1$，所以
$$
K\omega=\int_{-\infty}^t g(x)\rho'(s)\,ds=g(x)\rho(t).
$$
原形式恰当，$d\omega=0$，故 $dK\omega+Kd\omega=\omega$，也等于 $\omega-EI\omega$。$g$ 的支集可以遍布底面，但底面每个紧集 $C$ 的上方，相关形式仍只在 $C\times\operatorname{supp}\rho$ 或 $C\times\operatorname{supp}\rho'$ 内非零，这是该问题要求的紧性。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 令 $\int\rho_1=\int\rho_2=1$，两函数均光滑紧支在实线上，取
$$
\tau=\rho_1(u)\rho_2(v)\,du\wedge dv.
$$
它与底面无关，纤维求导又会重复 $du$ 或 $dv$，故 $d\tau=0$。纤维积分为 $(\int\rho_1)(\int\rho_2)=1$，因此代表 Thom 类。底面角取周期一，则 $\int_{\mathbb T\times\mathbb R^2}dx\wedge\tau=1$。若颠倒纤维取向，沿新取向积分这同一形式会变成 $-1$；把代表改成 $-\tau$ 才能在新约定下再次得到 $1$。整体积取向若也随之翻转，积分公式仍一致。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 取
$$
B(t)=\int_{-\infty}^t\bigl(\rho_1(s)-\rho_2(s)\bigr)\,ds .
$$
由于两个函数都紧支，$B$ 在足够靠左时为零；又因总积分是零，足够靠右时也为零。因此 $B$ 在每根直线有一份共同的紧支集，作为乘积空间上的零形式具有竖向紧支集。直接微分得 $dB=(\rho_1-\rho_2)dt$，这就是二者相差一个竖向紧支集恰当项的证据。若两个函数的积分不同，右端的常值就不会消失，说明归一化在此不是多余的。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 对 $Z_x$，正切向在前为 $+\partial_x$，因此正法向是 $+\partial_y$。对 $Z_y$，正切向先放 $+\partial_y$，要让整体仍为 $dx\wedge dy$ 的取向，法向须取 $-\partial_x$。在两圆领中分别取光滑紧支且一维积分为一的 $\rho(y),\sigma(x)$，则可取
$$
u_x=\rho(y)\,dy,\qquad u_y=-\sigma(x)\,dx,
$$
均在圆领之外延零。于是 $u_x\wedge u_y=\sigma(x)\rho(y)\,dx\wedge dy$，积分为 $1$；交换两份一形式使符号反转，$\int u_y\wedge u_x=-1$。负法向与楔积先后是两个不同的符号来源。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 取 $\rho(t)dt$，其中 $\rho$ 光滑紧支且 $\int\rho=1$。支集为 $\mathbb R_x\times\operatorname{supp}\rho$，整体不紧，但落在任何底面紧区间上方的部分都是紧的，所以它是一个闭的竖向紧支集 Thom 代表。
若另一个代表 $\tau$ 有整体紧支集，其底面投影紧；在该投影之外 $\pi_!\tau=0$。然而同一个 Thom 类的代表必须满足 $\pi_!\tau=1$ 处处成立，因为它代表常数 $1$ 的零次类，而零次没有恰当项。矛盾。竖向紧性只要求每一块紧底域上有共同的支集控制，允许沿非紧底面无限延伸；逐纤维紧性则甚至容许在有限底面邻域里让支集逃向无穷远，弱于这里的条件。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 用全局平凡化写坐标 $v_1,\ldots,v_r$，取 $\tau=\rho(v)\,dv_1\wedge\cdots\wedge dv_r$，其中 $\rho$ 光滑、紧支且总积分一。它闭并逐纤维积分为一，所以是 Thom 代表。沿零截面每个 $dv_j$ 的拉回为零；因 $r\ge1$，Euler 类为零。另取非零常向量作截面，命题 16.1 也给零。一般丛换图时，纤维坐标 $v'=G(x)v$ 的微分包含 $(dG)v$ 的底面项，而且局部选的密度也未必在换图下相同；因此不能假定各图的纯竖向写法直接粘成一份全局闭形式。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 两个正弦都为零恰在 $x,y\in\{0,\tfrac12\}$。用与底面相同取向的纤维基，导数矩阵是 $\operatorname{diag}(2\pi\cos 2\pi x,2\pi\cos 2\pi y)$。在 $(0,0)$ 和 $(\tfrac12,\tfrac12)$ 两个对角项同号，零点记正号；在 $(0,\tfrac12)$ 和 $(\tfrac12,0)$ 异号，各记负号。四个点都横截，所以 Euler 数为 $1+1-1-1=0$。这也与常向量场 $\partial_x$ 处处非零相容。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 在北极，切平面中 $(\partial_x,\partial_y)$ 是正向基，因为外法向为 $\partial_z$；而在南极外法向为 $-\partial_z$，切平面中同一对环境向量的取向为负。截面的导数将这对向量送到目标平面的标准有序基，故北极记正一、南极记负一，Euler 数为零。例 16.3 的目标纤维却是当地切空间，其取向和底面同步；在北极导数为负恒等，在两维仍保向，南极为正恒等也保向，所以切丛的两点都记正。不同结果来自不同的纤维取向比较，不是零点的位置改变。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 设 $p_1,p_2$ 为两投影、$e_0$ 为 $TS^2$ 的 Euler 形式。自然性和直和公式给直和的代表 $p_1^*e_0\wedge p_2^*e_0$，乘积取向下积分为 $2\cdot2=4$。还可在每一因子使用例 16.3 的两极截面，在直和中拼成二元截面。它恰在两因子都处于各自的一个极点时为零，故一共有四点。导数是两个保向的块对角映射，基顺序与乘积取向相同，因此每点都记正一，再得四。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 由命题 16.1，原定向下 $e(g^*TS^2)=g^*e(TS^2)$。第十一章的度数公式给
$$
\int_{S^2}g^*e(TS^2)=d\int_{S^2}e(TS^2)=2d .
$$
如果只翻转纤维取向，Thom 类归一化时需反号，所以得到 $-2d$，不是改变底面取向。若 $d\ne0$，两种取向的 Euler 类都因积分非零而非零，由命题 16.1 必没有处处非零截面。仅从这一论证不能在 $d=0$ 时推出任意秩二丛的一般性充分条件。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 取正向纤维区间 $[-1,1]$，右端 $1$ 记正、左端 $-1$ 记负。按右端、左端依次列两份上同调，拉回是 $a\mapsto(a,a)$，纤维积分是 $(b_+,b_-)\mapsto b_+-b_-$。其核恰是对角线，且后者满射（给任意 $b$ 取 $(b,0)$）；前者单射。因平凡直线丛 Euler 类为零，所以对应序列的相邻楔积映射都是零，得到
$$
0\longrightarrow H^k(M)\longrightarrow H^k(M)\oplus H^k(M)\longrightarrow H^k(M)\longrightarrow0
$$
的正合列。连接同态另乘的符号不影响这个像与核的核对。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 用 $q$ 表示到球面的投影，取积分为一的球面顶形式 $\sigma$。给定底面闭形式 $\eta$，令 $R[\eta]=[\pi_S^*\eta\wedge q^*\sigma]$；若改变 $\eta$ 的代表，差的楔积是恰当的，故定义良好。投影公式给 $(\pi_S)_!R[\eta]=[\eta]$，所以它是右逆。平凡丛 Euler 类为零，Gysin 正合性给 $\pi_S^*$ 单射、其像为纤维积分的核。故 $H^k$ 中任一个类减去右逆所给的同纤维积分的类之后，就唯一来自 $H^k(M)$，给出
$$
H^k(M\times S^{r-1})\cong H^k(M)\oplus H^{k-r+1}(M).
$$
这只需要归一闭顶形式和序列的正合性。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 底面的实上同调仅零次和二次各一维。秩二时，唯一可能非零的楔 Euler 映射为 $H^0(S^2)\to H^2(S^2)$，选积分一的生成元后即乘 $c$。因此 $b_0=b_3=1$，$b_1$ 是乘 $c$ 的核维数、$b_2$ 是它的余核维数。若 $c=0$，四个次数 $0,1,2,3$ 的实 Betti 数都为一；若 $c\ne0$，它们是 $(1,0,0,1)$。非零实数的乘法都是同构，故 $c=1$ 与 $c=2$ 不由这组实 Betti 数区分。超过三次的次数因总空间维数而为零。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 写 $\alpha=(u\,dv-v\,du)/(2\pi)$，则 $d\alpha=du\wedge dv/\pi$，在单位圆盘的积分是一。因 $\eta$ 的次数是一且闭，$d(\pi_D^*\eta\wedge\alpha)=-\pi_D^*\eta\wedge d\alpha$，故圆盘纤维积分为 $-\eta$。边界按逆时针取向代入 $u=\cos\theta,\ v=\sin\theta$，则 $\alpha=d\theta/(2\pi)$，其积分为一，故球面纤维积分为 $+\eta$。原延拓的竖向次数仅一，$(\pi_D)_!\widetilde\omega=0$，无恰当修正。这里 $k=r=2$，连接符号恰为 $(-1)^{2-2+1}=-1$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 已有 $\int_{S^2}e(TS^2)=2$，故 Euler 类非零。若任何校正得到闭的归一角形式，它的闭类在 Gysin 序列经纤维积分送到 $1$，接下来的楔 Euler 必将 $1$ 送零，与 $e(TS^2)\ne0$ 矛盾。因此不只是某种选取的校正失败，而是全都不行。对度零的拉回丛，上一章给 Euler 积分为零；第九章的球面顶次积分同构说明 Euler 类为零。取得一个代表的原函数 $\lambda$，用 $\psi+\pi_S^*\lambda$ 校正新球丛上的角形式即可闭合，且纤维积分仍是一。

</div>


## 第十八章

<div data-mb-solution="ch18-sol01" data-mb-for="ch18-ex01">

**解。** 式中第一次的右因子次数为一，第二次的左因子次数也为一，所以分次张量积乘法给 $(1\otimes b)(a\otimes1)=-(a\otimes b)$。在积环面上，原顺序为 $dy\wedge dx$，与取向 $dx\wedge dy$ 相反。由于两角周期分别为一，有 $\int_{T^2}dy\wedge dx=-\int_{T^2}dx\wedge dy=-1$，确实核对了乘积符号。

</div>

<div data-mb-solution="ch18-sol02" data-mb-for="ch18-ex02">

**解。** 在两球各取正向顶次形式 $\alpha,\beta$，以积分归一为一。相应生成元 $u=[\alpha]\boxtimes1$、$v=1\boxtimes[\beta]$ 的次数是二与三。由乘积公式，非零各次数是 $0,2,3,5$，每次一维，以 $1,u,v,uv$ 为基。$u^2$、$v^2$ 为零，因为各自在原球面的平方超出维数；$uv=vu$，因为换序符号为 $(-1)^{2\cdot3}=1$。顶次代表 $\pi_1^*\alpha\wedge\pi_2^*\beta$ 在积取向下的积分为两球积分之积，即一。

</div>

<div data-mb-solution="ch18-sol03" data-mb-for="ch18-ex03">

**解。** 取纤维取向 $dy\wedge dz$。$dy$ 的积分对偶取 $dz$，而 $dz$ 的积分对偶取 $-dy$，因为 $dz\wedge(-dy)=dy\wedge dz$；各自与另一基项配对为零。将 $\omega$ 先与 $dz$ 作外积，含两个 $dz$ 的项消失，非恰当部分只剩 $dx\wedge dy\wedge dz$，沿纤维积分给 $dx$。与 $-dy$ 作外积时只剩 $-2\,dz\wedge dx\wedge dy=-2\,dx\wedge dy\wedge dz$，给 $-2dx$。原来的 $d(f\,dx)$ 乘闭对偶形式以后仍恰当，沿无边界纤维积分后仍恰当，故两项系数是 $[dx]$ 与 $-2[dx]$。

</div>

<div data-mb-solution="ch18-sol04" data-mb-for="ch18-ex04">

**解。** 若一个外积基项含有任一未选指标，该坐标在所取子环面上是常数，所以相应微分的拉回为零，整个基项不贡献。若一组递增的 $r$ 个指标全属于所选的 $r$ 个指标，就只能是同一组；该基项拉回到按给定顺序取向的单位坐标子环面，积分为一。原形式代表增加一个恰当项时，限制仍恰当，积分由 Stokes 为零，故沿该子环面所得积分正是所选基系数。

</div>

<div data-mb-solution="ch18-sol05" data-mb-for="ch18-ex05">

**解。** 反设 $f(i,j)=\sum_{\ell=1}^s g_\ell(i)h_\ell(j)$。对首 $m$ 行、列限制后，每一项矩阵的秩至多一，故总矩阵的秩不超过 $s$。但题给的这个首段矩阵是单位对角线的上三角矩阵，其行列式为一，秩为 $m$。选 $m>s$ 即矛盾。因此该类虽是积流形上的普通零次类，却不在代数张量积的外乘积像内。

</div>

## 第十九章

<div data-mb-solution="ch19-sol01" data-mb-for="ch19-ex01">

**解。** 若 $\lambda(t)dt=dF$ 且 $F$ 紧支，则在整个实线上积分得 $F(+\infty)-F(-\infty)=0$，所以 $\int\lambda=0$ 是必要条件。反过来，若积分为零，令 $F(t)=\int_{-\infty}^t\lambda(u)\,du$。它在 $\lambda$ 的支集左侧为零，在右侧因总积分为零也为零，因此紧支，且微分恰为 $\lambda(t)dt$。沿负无穷积分本身不够，整根纤维积分为零正是保证另一端不留下常数的条件。

</div>

<div data-mb-solution="ch19-sol02" data-mb-for="ch19-ex02">

**解。** 展开 $\omega=f'(x)q(t)\,dx+f(x)q'(t)\,dt$。纤维积分取 $dt$ 的系数并积分，得 $f(x)\int q'(t)dt=0$。因此引理中 $\bar\beta=0$；$k=1$ 给前方符号为正，得到
$$
H\omega=\int_{-\infty}^t f(x)q'(u)\,du=f(x)q(t).
$$
又 $d\omega=0$。故 $dH\omega+Hd\omega=d(fq)=\omega$，等于 $\omega-T\pi_!\omega$。这个具体计算同时核对了底面项和含 $dt$ 项的符号。

</div>

<div data-mb-solution="ch19-sol03" data-mb-for="ch19-ex03">

**解。** 以 $\mathbb R^2$ 为后面的纤维因子，二维的纤维同构给 $H_c^k(S^1\times\mathbb R^2)\cong H_c^{k-2}(S^1)$。圆紧，其紧支集上同调等于普通上同调，只有零次、一次分别一维。因此总空间只有二次、三次各一维。令 $\rho(u),\tau(v)$ 是各积分一的紧支集函数，代表可取 $\rho(u)\tau(v)\,du\wedge dv$ 和 $d\theta\wedge\rho(u)\tau(v)\,du\wedge dv$；沿纤维积分分别给 $1$ 与 $d\theta$。忘掉紧支集后，投影到圆是普通同伦等价，而圆的二次、三次上同调均为零，所以两类都变成零。

</div>

<div data-mb-solution="ch19-sol04" data-mb-for="ch19-ex04">

**解。** 令 $A(t)=\int_{-\infty}^t\rho(u)\,du$。有 $d(A(t)d\theta)=\rho(t)\,dt\wedge d\theta$，故它给普通原像；不过 $A$ 在足够大的正 $t$ 上等于一，这份原像不是紧支集。若另有一份紧支集原像，由紧支集 Stokes 定理，$\int_{\mathbb R\times S^1}\omega$ 必为零。按 $dt\wedge d\theta$ 积取向下，此积分等于 $(\int\rho)(\int_{S^1}d\theta)=1$，矛盾。紧支集原像的不存在不依赖对普通原像的选择。

</div>

<div data-mb-solution="ch19-sol05" data-mb-for="ch19-ex05">

**解。** 两个因子各自的配对都是一：在 $\mathbb R$ 上 $\int\alpha\wedge\eta=\int\rho\,dt=1$，在圆上 $\int\beta\wedge\xi=\int d\theta=1$。但是积空间的未重排外积是 $d\theta\wedge\rho(t)dt$，在标准取向 $dt\wedge d\theta$ 下等于 $-\rho(t)\,dt\wedge d\theta$，所以积分是 $-1$。负号来自左边第二因子的一次形式和右边第一因子的一次形式相互跨越一次，即正文公式的 $(-1)^{1\cdot1}$。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 标准余标架为 $dx,dy,dz$。补指标的规则给 $\star dx=dy\wedge dz$；将 $(x,z,y)$ 改排为 $(x,y,z)$ 要交换一次，所以 $\star(dx\wedge dz)=-dy$。若反转定向，度量内积不变而体积形式改号；由 (20.1) 的唯一性，所有阶的 $\star$ 都改号。余微分的公式含两个星算子，两次改号抵消，因此 $\delta$ 不变。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 正交单位余标架是 $\theta^1=a\,dx,\theta^2=b\,dy$。由 $\star\theta^1=\theta^2$、$\star\theta^2=-\theta^1$、$\star(\theta^1\wedge\theta^2)=1$，
$$
\star dx=\frac ba\,dy,\qquad
\star dy=-\frac ab\,dx,\qquad
\star(dx\wedge dy)=\frac1{ab}.
$$
$n=2,k=1$ 时 (20.2) 的符号为负，故
$$
\delta(Pdx+Qdy)=-\star d\left(\frac ba Pdy-\frac ab Qdx\right)
=-a^{-2}\partial_xP-b^{-2}\partial_yQ .
$$
系数的缩放同时来自余标架与体积，不能直接在原坐标用标准欧氏散度。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 在标准直线度量中 $\star(g\,dx)=g$ 且 $\delta(g\,dx)=-g'$。故 (20.3) 给
$$
\int_0^1 f'(x)g(x)\,dx
=-\int_0^1 f(x)g'(x)\,dx+f(1)g(1)-f(0)g(0).
$$
边界是两个定向点；右端外法向朝 $+\partial_x$，给正号，左端外法向朝 $-\partial_x$，给负号。这里拉回到边界的是零阶函数 $fg$，并不因为边界是零维就自动消失。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 若 $\Delta f=0$，因零阶 $\delta f=0$，由 (20.4) 得 $\|df\|_{L^2}^2=0$。$df$ 光滑，故处处为零，所以 $f$ 局部常值；连通性使这些局部常值是一份同样的常数。反之，常数的外微分为零且零阶余微分也为零，因此调和。这只用了能量恒等式，不需要比较函数的最大值。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 取 $\omega=dx=d(x)$。它非零而恰当；$d\omega=0$，$\delta\omega=-\partial_x(1)=0$，故也调和。推论 20.3 要求紧且无边界，此处非紧，$\omega$ 甚至不属于 $L^2$。若只在有限区间上尝试用势 $x$ 分部积分，边界项也不消失。因此不能用推论中的无边界能量配对推出 $\omega=0$。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 频率的一阶恰当方向为 $m^\flat=dx+2dy$；$\iota_m dx=1$，$|m|^2=5$。所以 $P_d(m)dx=(dx+2dy)/5$，而
$$
P_\delta(m)dx=dx-P_d(m)dx=(4dx-2dy)/5 .
$$
取零阶势 $\beta=e^{i(x+2y)}/(5i)$，则 $d\beta=e^{i(x+2y)}(dx+2dy)/5$，正是需要的频率和恰当投影。若要实形式，也可对整个等式取实部。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** $d(\cos(x+y))$ 是恰当形式，其三个平均系数都为零；后面两项是常系数调和形式。因此 $h=dy+2\,dz$。在按坐标增加定向的 $x,y,z$ 三个圆周上，三个周期依次是 $0,2\pi,4\pi$；恰当项沿闭圆周积分为零，只有常系数留下这些数。至少一个周期不为零，所以 $\omega$ 不是恰当形式。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 证明 (21.5) 时唯一的估计是用 $|m|^2\ge1$ 逐项估计非零频率。因此等号成立当且仅当每个 $|m|>1$ 的系数都为零；零频任意，且所有 $|m|=1$ 的系数均可任取。选取任意非零常系数 $k$ 阶形式 $\eta$，令 $\omega=\cos(x_1)\eta$，则 $h=0$，只在 $m=\pm(1,0,\ldots,0)$ 有系数；两边相等且左边为正，故常数一不能减小。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 正交单位余标架为 $\theta^j=a_jdx^j$，对偶向量场为 $a_j^{-1}\partial_j$。这些系数都是常数，故 (20.5) 的逐系数算子在原坐标写成 $-\sum_j a_j^{-2}\partial_j^2$，频率乘子为 $\sum_j m_j^2/a_j^2$。其中的最小非零值为 $1/(\max_j a_j)^2$，所以在该度量下
$$
\|\omega-h\|_{L^2(g)}^2\le(\max_j a_j)^2\big(\|d\omega\|_{L^2(g)}^2+\|\delta\omega\|_{L^2(g)}^2\big).
$$
取达到最大 $a_j$ 的坐标，用仅有该轴单位频率的 $\cos(x_j)\eta$，其中 $\eta$ 是任意非零常系数 $k$ 阶形式，达到等号。因此平方中的最佳乘数是 $(\max_j a_j)^2$。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 零均值使调和项为零，$d\omega=0$ 和 $G$ 与 $d$ 交换使 $dG\omega=0$。在 (21.3) 中于是只剩 $\omega=d\delta G\omega=d\beta$。又 $\delta^2=0$ 给 $\delta\beta=0$，而 $\delta$ 的零频乘子为零，故 $\beta$ 零均值。若另一个 $\widetilde\beta$ 也满足，差 $\gamma=\widetilde\beta-\beta$ 有 $d\gamma=\delta\gamma=0$，故 $\Delta\gamma=0$。在环面上调和形式只能有零频，而差的均值为零，所以 $\gamma=0$。两条附加要求正好排除了可加的无变化部分。

</div>

## 第二十二章

[返回章末习题](22_weitzenbock_curvature_energy_and_bochner_vanishing.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 先作用 $c_2=W_2-\iota_2$，再作用 $c_1$，四个基元依次变为
$$
\varepsilon^1\wedge\varepsilon^2,\qquad
\varepsilon^2,\qquad
-\varepsilon^1,\qquad
-1.
$$
例如 $c_2(\varepsilon^1\wedge\varepsilon^2)=\varepsilon^1$，因为 $\iota_2(\varepsilon^1\wedge\varepsilon^2)=-\varepsilon^1$，再用 $c_1$ 得 $-1$。另一个算子 $W_1\iota_2-W_2\iota_1$ 对这四个基元的像是 $0,-\varepsilon^2,\varepsilon^1,0$。因此 $c_1c_2(W_1\iota_2-W_2\iota_1)$ 的像依次为 $0,\varepsilon^1,\varepsilon^2,0$，恰在基元含有两个下标中的一个时给原元，在含零个或两个时给零。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 半径二的标准 $S^4$ 具有常截面曲率 $\kappa=1/4$。代入 $\mathcal R_k=\kappa k(4-k)I$，在 $k=1,2,3$ 依次得到 $(3/4)I,I,(3/4)I$。若 $\Delta\alpha=0$，能量恒等式右侧包含相应的严格正倍 $\|\alpha\|_2^2$ 与非负的 $\|\nabla\alpha\|_2^2$，所以 $\alpha$ 必为零。若 $\Delta\alpha=\lambda\alpha$ 且 $\alpha\ne0$，对 $\alpha$ 取积分内积，左侧是 $\lambda\|\alpha\|_2^2$；因此三阶数的特征值下界分别是 $3/4,1,3/4$。这个估计没有证明这些下界会取到。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** $d\alpha=\delta\alpha=0$ 使能量为零。用一阶曲率公式，右侧是 $\|\nabla\alpha\|_2^2+\int_M\operatorname{Ric}(\alpha^\sharp,\alpha^\sharp)$，两项均非负，故 $\alpha$ 平行且后一积分为零。连续非负被积函数积分为零，故在 Ricci 严格正定的点，$\alpha$ 必为零。平行性使模长沿任意曲线保持，而连通的流形可用路径连点，所以 $\alpha$ 全零。平直环面 Ricci 恒零，常系数形式 $dx_1$ 非零、平行、闭且余闭，说明去掉正定点后一般只能推出平行，而不是零。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 乘积联络和曲率按两个因子分开，所以乘积 Ricci 在球面方向正定、环面方向为零，且没有混合项。由 Bochner 消失论证的能量式，调和一形式平行，并且 Ricci 积分中的非负项必须处处为零；于是它没有球面分量。故可写 $\alpha=a\,dx+b\,dy$，其中 $x,y$ 是平直二维环面的角，系数 $a,b$ 开始可依赖两因子。因拉回的 $dx,dy$ 在乘积联络下平行，$\nabla\alpha=0$ 强制 $da=db=0$；乘积连通，两个系数都是常数。反过来这些常系数拉回形式平行，因而 $d,\delta$ 都把它们送到零，确为全部调和一形式。Ricci 的严格正性只在球面方向成立，不能控制完全在零方向的余向量。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 由命题 22.2，$\alpha$ 平行；它的长度恒定且不恒为零，所以处处非零。Levi–Civita 联络保度量，故 $V=\alpha^\sharp$ 也平行。对任意切向量场 $U,W$，
$$
(\mathcal L_Vg)(U,W)=\langle\nabla_UV,W\rangle+\langle U,\nabla_WV\rangle=0,
$$
因此其流保度量；紧性保证流沿整个实时间存在。沿积分曲线的加速度为 $\nabla_V V=0$，所以它们是测地线。在标准平直二维环面上取 $V=\partial_x+\sqrt2\,\partial_y$，对偶一形式为常系数调和形式。若轨道闭合，两个坐标的位移必须在同一时刻都为周期的整数倍，这会使 $\sqrt2$ 等于两个非零整数的比，矛盾。

</div>

## 第二十三章

[返回章末习题](23_compact_hodge_decomposition_via_energy_and_green_operator.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 零阶形式的 $\delta$ 为零，调和等价于 $d u=0$，也就是每个连通分支上常值，所以 $\dim\mathcal H^0=r$。顶阶形式唯一写成 $u\,\operatorname{vol}_g$；其 $d$ 自动为零，而 $\delta(u\,\operatorname{vol}_g)$ 是 $\star du$ 乘一个固定符号，因而消失恰当 $du=0$。所以 $\mathcal H^n$ 由每个分支上的常数倍体积形式组成，维数同为 $r$。这也可由 Hodge 星将 $\mathcal H^0$ 同构到 $\mathcal H^n$ 得到。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 因 $d\alpha=0$，交换式给 $dG_k\alpha=G_{k+1}d\alpha=0$，故 Hodge 分解化为 $\alpha-P_k\alpha=d\delta G_k\alpha=d\beta$。$\delta^2=0$ 给 $\delta\beta=0$，而 $\beta$ 是余恰当形式，故与调和核正交。若 $\widetilde\beta$ 也满足同一原始势方程和两条件，差 $\zeta=\beta-\widetilde\beta$ 有 $d\zeta=0,\delta\zeta=0$，所以它调和；但它也与调和核正交，故 $\zeta=0$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 由练习 23.1 与连通性，零阶调和核是常函数。若有解，$\langle f,1\rangle_2=\langle\Delta u,1\rangle_2=\langle du,d1\rangle_2=0$，所以必须有 $\int_M f=0$。反之这条件给 $P_0f=0$，可取 $u=G_0f$，它光滑且均值零，是求得的解。两个均值零解之差在调和核及其正交补中，必为零。对这个 $u$ 用能量间隔和 Cauchy–Schwarz，
$$
c\|u\|_2^2\le Q(u,u)=\langle f,u\rangle_2\le\|f\|_2\|u\|_2.
$$
若 $u=0$ 估计显然；否则除以 $c\|u\|_2$，得到 $\|u\|_2\le c^{-1}\|f\|_2$。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 按弧长 $s$，零阶 Laplacian 是 $-d^2/ds^2$。因为 $m\ne0$，余弦在整圈的积分为零，故 $P_0 f=a$。均值零的反解为
$$
G_0 f=\left(\frac{L}{2\pi m}\right)^2\cos(2\pi m s/L).
$$
取两次导数再加负号，确实得到 $\cos(2\pi m s/L)=f-P_0f$，而不是 $f$。若 $a\ne0$，想直接反解整个 $f$ 会与上一练习的零均值必要条件冲突。若 $a=0$，公式给的本来就是唯一均值零解。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 上一章已证明调和一形式恰由平直因子上的两个角一形式 $dx,dy$ 的拉回张成，故 Hodge 表示给 $b_1=2$。乘积维数为四，Hodge 星把调和一形式双射送到调和三形式，故 $b_3=2$。以标准平直度量及乘积定向为例，取 $h=dx$；可写 $\star h=\operatorname{vol}_{S^2}\wedge dy$。因为 $dx$ 穿过球面的两阶体积形式不改符号，所以
$$
\int_{S^2\times\mathbb T^2} h\wedge\star h
=\int_{S^2\times\mathbb T^2}\operatorname{vol}_{S^2}\wedge dx\wedge dy>0.
$$
这里不需要另找某个三周期积分：用星算子给出的明确对偶形式已经产生非零的配对。

</div>

## 第二十四章

[返回章末习题](24_kahler_identities_and_hodge_bidegrees.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 这一对的 $\Lambda=-i\bar\iota\iota$，先缩去 $\vartheta$ 得 $\bar\vartheta$，再缩去 $\bar\vartheta$ 得一，故 $\Lambda(\vartheta\wedge\bar\vartheta)=-i$。单独对一形式施加 $\Lambda$ 为零，所以 $[\Lambda,e](\bar\vartheta)=-i$。反序楔积为 $-\vartheta\wedge\bar\vartheta$，故 $[\Lambda,\bar e](\vartheta)=i$。这与两条公式 $-i\bar\iota$ 和 $i\iota$ 分别一致。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 取 $\Delta_d=-(\partial_x^2+\partial_y^2)$ 的正号约定，直接得 $\Delta_d f=4\pi^2(m^2+n^2)f$。式 (24.2) 给 $\Delta_{\bar\partial}f=2\pi^2(m^2+n^2)f$。在平直常值形式基下 $\Delta_d$ 逐系数作用，因此对 $f\,d\bar z$ 的 $\Delta_d$ 特征值不变；$\Delta_{\bar\partial}=\Delta_d/2$ 在该双次数也成立，所以它的特征值也不变。$m=n=0$ 的情况正是调和项。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 行用 $p=0,1,2$，列用 $q=0,1,2$，表为 $\left(\begin{smallmatrix}1&2&1\\2&4&2\\1&2&1\end{smallmatrix}\right)$，源于两种坐标各自的外积基数 $\binom 2p,\binom 2q$。沿 $p+q=k$ 求和，依次得到 $1,4,6,4,1$；例如总次数二由 $(2,0),(1,1),(0,2)$ 分别贡献 $1,4,1$。高于四次为零。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 实维数二时，Hermitian 度量的 Kähler 形式是顶次形式，故 $d\omega$ 自动为零；或由 Levi–Civita 联络保持度量与定向，可直接看出它保持定向的直角旋转 $J$。由连通性与实二维定向性，$b_0=b_2=1$，所以 $h^{0,0}=h^{1,1}=1$。而 $h^{1,0}+h^{0,1}=2g$，两项由共轭相等，故均为 $g$。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** $\omega$ 平行，所以 $d\omega$ 与 $d^*\omega$ 都为零，因而调和。酉标架中 $\omega^n/n!$ 正是正的 Riemann 体积形式，故其积分严格为正；若 $\omega^n$ 为恰当则积分为零，矛盾。只用了 $\omega$ 平行以及酉标架中的体积公式，没有把楔积保调和当成一般规律。（事实上这一个楔幂也平行。）

</div>

## 第二十五章

[返回章末习题](25_ddc_lemma_potentials_and_formality.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** 在平直坐标中，
$$
d^c f=-f_y\,dx+f_x\,dy,\qquad dd^c f=(f_{xx}+f_{yy})\,dx\wedge dy .
$$
因此取 $f=-\sin(2\pi x)/(4\pi^2)-\cos(4\pi y)/(16\pi^2)$，两项的二阶导数分别给题设两种频率，且平均值都为零。任意另一个解的差为调和函数，故常值；平均为零的要求将其消去。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 全纯一形式是 $\bar\partial$-闭的 $(1,0)$ 形式，而 $\bar\partial^*$ 下调第二指标，故在该型上为零。由 $\Delta_d=2\Delta_{\bar\partial}$，它已是调和形式，因而与一切 $d$-边界及 $d^c$-边界正交（后一项用共同的 Laplace 算子）。若它自身是任一类边界，便与自身正交，只能为零。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** 写 $\alpha=\alpha^{2,0}+\alpha^{0,2}$。由 $d\alpha=0$ 可知四个候选类型 $(3,0),(2,1),(1,2),(0,3)$ 的微分分量分别为零，因为没有重叠的双次数。因此两份形式各 $d,d^c$-闭。原形式恰当蕴含 $\Pi\alpha=0$，而 $\Pi$ 保双次数，故两个分量各自的调和投影均为零，虽还不曾假定它们各自恰当。定理 25.1 给双微分势；对 $(2,0)$ 或 $(0,2)$，势有一个负指标，只能为零，从而 $\alpha=0$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** 给定 $b\in B^1$ 且 $b=d u$，有 $d b=d^cb=0$，又由恰当性知调和投影为零。式 (25.3) 给 $b=-dd^c\Lambda G b$，可是 $G b$ 仍为一形式，$\Lambda$ 降总次数二，故 $\Lambda G b=0$，所以 $b$ 本身为零。只知道 $[b]=0$ 一般只是存在一个子复形里的原始势；这里更强地证明再没有非零边界落到 $B^1$。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 实维数二时度量为 Kähler，且由练习 25.2 的理由，$\eta$ 调和；共轭与 $\Delta_d$ 交换，所以 $\bar\eta$ 也调和。$\eta\wedge\bar\eta$ 在 $\eta$ 的零点为零，在 $\eta$ 非零的点不为零（局部非零的 $(1,0)$ 方向与其共轭线性独立）。如果它调和，Hodge 星将它变成调和函数，即连通紧曲面上的常数，矛盾。定理 25.3 的两箭头使用的是 $\ker d^c$ 和 $d^c$ 上同调，未使用调和形式作为一个乘法封闭的子空间，所以没有冲突。

</div>



## 第二十六章

[返回章末习题](26_harmonic_lefschetz_strings_and_hard_lefschetz.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解 26.1。** 每个 $\Lambda\omega_j=1$，故 $\Lambda\alpha=0$。利用 $\omega_j^2=0$ 及各 $\omega_j$ 互相交换，
$$
L\alpha=\omega_3\wedge(\omega_1-\omega_2),\qquad L^2\alpha=0 .
$$
原来两项是不同的单位外积基向量，故 $\|\alpha\|^2=2$；$L\alpha$ 的两项也是不同的单位外积基向量，故 $\|L\alpha\|^2=2$。此处 $n=3,k=2$，式 (26.3) 在 $j=1$ 给系数 $n-k=1$，两者一致。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解 26.2。** 当 $p+q=k\le n$ 时，依 (26.4)，$\mathcal H^{p,q}$ 的非原始各项就是 $L$ 从 $\mathcal H^{p-1,q-1}$ 送来的那些串分量。把后一空间放到次数 $k-2$，其每个非零分量再乘一次 $L$ 都未到串尾，因源次数小于 $n$，故 $L$ 在这一空间单射。因此取维数得所给的差；若 $p=0$ 或 $q=0$，下一个双次数不存在，全部调和形式都是原始项。

在高于中间次数的情形，原始空间已由 (26.3) 证明为零，且同一次 $L$ 不保证在源双次数单射。例如在平直复二环面上，$(p,q)=(2,2)$ 的差等于 $h^{2,2}-h^{1,1}=1-4=-3$，显然不是一个维数。这也可看作从四维 $(1,1)$ 空间乘到一维顶次所发生的维数损失。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解 26.3。** 调和形式可取常值系数，故复维数为 $\dim_{\mathbb C}\mathcal H^k=\binom6k$。低于或等于中间次数时，$P^k$ 是 $L\mathcal H^{k-2}$ 的正交补，后者同 $\mathcal H^{k-2}$ 等维；负次数视为零。于是从 $\mathcal H^0,\ldots,\mathcal H^3$ 的维数 $1,6,15,20$ 得
$$
\dim P^0=1,\quad \dim P^1=6,\quad \dim P^2=14,\quad \dim P^3=14.
$$
次数四只能从最低次数为二的串乘一次，或从最低次数为零的串乘两次，故 $\mathcal H^4=L P^2\oplus L^2P^0$。同理 $\mathcal H^5=L^2P^1$、$\mathcal H^6=L^3P^0$。这些维数为 $15,6,1$，符合六维环面的外积计数。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解 26.4。** 各因子只有一项二次面积类且自身平方为零；乘积公式给三次积 $abc\ne0$。源用 $a,b,c$ 为基、目标用 $ab,ac,bc$ 为基，矩阵为
$$
\begin{pmatrix}2&1&0\\3&0&1\\0&3&2\end{pmatrix}.
$$
它的行列式为 $-12$，所以也是硬 Lefschetz 在本例中的显式核对。对 $\alpha=x a+y b+z c$，$n=3,k=2$，原始条件为 $L^2\alpha=0$。因为 $[\omega]^2=4ab+6ac+12bc$，得到 $12x+6y+4z=0$，或 $6x+3y+2z=0$。原始二次类因而是一个二维子空间。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解 26.5。** 逐次乘 (26.3) 的系数，得
$$
\frac{\|L^j\alpha\|^2}{\|\alpha\|^2}
=j!\frac{(n-k)!}{(n-k-j)!}.
$$
再固定 (26.5) 的源次数 $k$，考虑源分量 $L^jP^{k-2j}$。原始最低次数现在是 $k-2j$，所以整串的最后位置为 $m=n-k+2j$（最低位置编号为零）。映射 $L^{n-k}$ 将位置 $j$ 送到 $j+n-k$。用 (26.2) 再逆向作用 $\Lambda^{n-k}$，总系数为
$$
\prod_{s=j+1}^{j+n-k}s(m-s+1)
=\left(\frac{(j+n-k)!}{j!}\right)^2 .
$$
因此在相应目标分量上将 $\Lambda^{n-k}$ 乘 $(j!/(j+n-k)!)^2$ 就是逆。$k=n$ 时乘积为空，得系数一，确实还原恒等。

</div>

## 第二十七章

[返回章末习题](27_kahler_surface_hodge_star_and_intersection_signature.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解 27.1。** 体积形式为 $e_1 f_1 e_2 f_2$，此处仍以并排写楔积。$e_1 e_2 f_1 f_2$ 要交换中间两项一次才回到体积形式，故 $*(e_1 e_2)=-f_1 f_2$。$e_1 f_2 f_1 e_2$ 移动 $f_2$ 两次归位，所以 $*(e_1 f_2)=f_1 e_2$，再由 $*^2=1$ 得 $*(f_1 e_2)=e_1 f_2$。两个单项式各自平方为零，且二次之间交换无号。因此
$$
(e_1 e_2-f_1 f_2)^2=-2e_1 e_2 f_1 f_2=2\,\mathrm{dvol},\qquad
(e_1 f_2-f_1 e_2)^2=-2e_1 f_2 f_1 e_2=-2\,\mathrm{dvol}.
$$
这分别是自对偶方向和反自对偶方向应有的符号。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解 27.2。** 用周期为一的四个标准坐标余标架，选择三个基对
$$
(e_1 f_1,\ e_2 f_2),\qquad (e_1 e_2,\ -f_1 f_2),\qquad
(e_1 f_2,\ f_1 e_2).
$$
它们的自平方均为零，但每对中两项的乘积等于归一体积形式，积分为 $1$。跨对相乘有重复坐标，均为零。因此每块都是给出的双曲矩阵，各有一个正方向和一个负方向，整体为 $(3,3)$。平直复二环面的 $h^{2,0}=1$、$h^{1,1}=4$；由 (27.4) 得 $(1+2,4-1)=(3,3)$，与算出的交叉矩阵一致。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解 27.3。** 每条曲面的 $h^{1,0}=h^{0,1}$ 为本身亏格，$h^{0,0}=h^{1,1}=1$。乘积度量下，两因子的调和形式的外积仍调和：$d$ 和其伴随按因子的次数符号分两项，展开 Laplace 算子时跨因子的项反交换消去，故总 Laplace 是两个因子 Laplace 之和。de Rham Künneth 给这些外积在上同调上是基，便可按双次数计数。$(2,0)$ 只能由两份 $(1,0)$ 相乘，故 $h^{2,0}=gh$。$(1,1)$ 来自两份单因子面积类，以及 $(1,0)\times(0,1)$ 或 $(0,1)\times(1,0)$，总数 $2+2gh$。所以 (27.4) 给 $(1+2gh,1+2gh)$。若 $g=0$ 或 $h=0$，额外的交叉一次分量消失，签名仍是完整的 $(1,1)$，不是正定。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解 27.4。** 已知 $Q(a,a)=Q(b,b)=0$、$Q(a,b)=1$，所以 $Q(c,w)=sv+tu$、$Q(c,c)=2st$、$Q(w,w)=2uv$。两边之差为
$$
(sv+tu)^2-(2st)(2uv)=(sv-tu)^2 .
$$
因为 $u,v$ 都正，等号等价于 $s/u=t/v$，即 $c$ 为 $w$ 的倍数。$u a-v b$ 与 $w$ 的交数为零且非零，故张成原始方向；其平方为 $-2uv<0$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解 27.5。** $Q(w,w)=1-\varepsilon^2>0$。一般元 $a h+b e$ 与 $w$ 的交数为 $a+\varepsilon b$，故原始线可取 $\varepsilon h-e$ 张成，其平方为 $\varepsilon^2-1<0$。类 $h+e$ 的平方为零，它却与 $h$ 相交为 $1$，并不属于交叉型的核。事实上交叉矩阵 $\operatorname{diag}(1,-1)$ 的行列式为 $-1$，所以整个型非退化。非零平方零方向只是正负贡献相抵，并不是一个与所有类都正交的方向。

</div>

## 第二十八章

[返回第二十八章](28_hodge_green_forms_and_boundary_conditions.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解。** $df=dx_1$ 长度恒为一，所以体能量是 $\pi R^2$。在圆周角为 $\theta$ 的点，$f=R\cos\theta$、$\partial_\nu f=\cos\theta$、$dS=R\,d\theta$，故
$$
\int_{\partial M}f\partial_\nu f\,dS=R^2\int_0^{2\pi}\cos^2\theta\,d\theta=\pi R^2.
$$
函数情形的 (28.2) 是能量**减去**这个边界项，恰给零；不作边界条件时，$\Delta_H f=0$ 并不排除正的体能量。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解。** $\star(f\operatorname{vol}_g)=f$。由星交换绝对和相对，顶阶绝对对应函数相对，故要求 $f|_{\partial M}=0$；顶阶相对对应函数绝对，故要求 $\partial_\nu f=0$。也可直接核对：顶阶形式的切迹总为零，法迹是 $f$ 乘边界体积形式；其余微分在边界上的切迹正是带固定负号的 $\partial_\nu f$ 乘边界体积形式。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解。** 端点处法向分别为 $-\partial_s,+\partial_s$，$d\alpha=a'(s)\,ds\wedge d\theta$，$\delta\alpha=-b'(s)$。故绝对条件在两端给 $b=0,a'=0$，相对条件给 $a=0,b'=0$。令 $\Delta_H\alpha=0$，可直接得 $a''=b''=0$；或从能量推出 $a'=b'=0$。因此绝对解为常数乘 $d\theta$，相对解为常数乘 $ds$。两种解经过星互换。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解。** $\log r$ 谐调，故 $dr/r=d\log r$ 闭且余闭，沿圆周的切迹为零，是相对调和。平面定向为 $dr\wedge(r\,d\theta)$，所以 $\star dr=r\,d\theta$，得到 $\star(dr/r)=d\theta$。星交换边界条件，故 $d\theta$ 为绝对调和；也可直接核对径向法迹为零。反向用 $\star d\theta=-dr/r$ 也一致。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解。** 用 (28.1) 对 $(f,\alpha)$，有 $(df,\alpha)_M=(f,\delta\alpha)_M+\int_{\partial M}\langle f_T,\alpha_N\rangle\,dS$，两项分别由余闭和绝对法迹为零消失，这里的边界写法是切迹与法迹的内积。对 $\gamma=\star\alpha$，它是相对调和；若 $G$ 是任意光滑 $n-k+1$ 形式，则 (28.1) 对 $(\gamma,G)$ 给 $(\gamma,\delta G)_M=(d\gamma,G)_M-\int\langle\gamma_T,G_N\rangle=0$。这里消失的是相对切迹，不能把 $\gamma$ 的法迹误设为零。

</div>

## 第二十九章

[返回第二十九章](29_planar_harmonic_forms_and_capacitance_periods.md#习题)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解。** $|\nabla u_1|=1/(r\log(b/a))$，故
$$
\|du_1\|_2^2=\frac{2\pi}{\log(b/a)^2}\int_a^b\frac{dr}{r}
=\frac{2\pi}{\log(b/a)}>0.
$$
$\star du_1=-d\theta/\log(b/a)$，内圈顺时针给 $+2\pi/\log(b/a)$，外圈逆时针给 $-2\pi/\log(b/a)$。总和是零，也应由 Stokes 和 $d\star du_1=0$ 得到。内圈的正周期等于同一个正的能量读数。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解。** 逆矩阵为 $\frac1{11}\begin{pmatrix}3&1\\1&4\end{pmatrix}$，所以 $c=C^{-1}p=(5/11,9/11)^{\mathsf T}$，调和代表由 $5\star du_1/11+9\star du_2/11$ 给出。能量为 $p^{\mathsf T}c=(5+18)/11=23/11$，不是把各孔的周期分别除以对角元再平方，因为非对角耦合也参与读数。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解。** 全矩阵仍为梯度的 Gram 矩阵。由 $\sum_{i=0}^r u_i=1$，对每个固定 $j$ 都有 $\sum_i(\nabla u_j,\nabla u_i)=0$。若电位向量在核内，其势的梯度能量为零，在连通域上只剩常数；各分量的边界电位也都等于这个常数。反向，所有电位相同确实生成常数势。因此核恰是一维常量方向。固定外圈为零后这一方向只剩零，于是剩余内圈矩阵正定。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解。** $d(x_1)$ 在任何闭路上的周期为零，$-d\theta/(2\pi)$ 的内圈周期为一，故两者叠加仍为一。第二项的范数平方为面积 $\pi(b^2-a^2)$；绝对调和代表的第一项范数平方为 $\log(b/a)/(2\pi)$。它们由 (29.4) 的正交性相加，所以总能量是
$$
\frac{\log(b/a)}{2\pi}+\pi(b^2-a^2).
$$
在周期固定为一的条件下，可以去掉 $d(x_1)$ 以及它占用的第二笔能量，而不能去掉第一笔。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解。** 在 $\lambda\Omega$ 上令 $\widetilde u_i(x)=u_i(x/\lambda)$，它仍调和并带原来的边界值。对内积积分，两个梯度共同乘 $\lambda^{-2}$，两个面积坐标的 Jacobian 为 $\lambda^2$，二者抵消，所以每个 $C_{ji}$ 不变。或按通量看，外法向方向不变，法向导数乘 $\lambda^{-1}$，边界弧长乘 $\lambda$，同样抵消。这个不变性用到平面维数二。

</div>

## 第三十章

[返回第三十章](30_conformal_capacity_of_eccentric_annuli.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解。** 由 (30.1) 得 $\alpha+\beta=9$、$\alpha\beta=9$，所以
$$
\alpha=\frac{9-3\sqrt5}{2},\qquad \beta=\frac{9+3\sqrt5}{2}.
$$
前者约为 $1.146$，位于以 $1$ 为心、半径一的内盘；后者大于外半径三。又 $(R^2+a^2-d^2)/(2Ra)=3/2$，故 $\ell=\log((3+\sqrt5)/2)$，容量为 $2\pi/\log((3+\sqrt5)/2)$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解。** 置 $\ell_0=\log(R/a)>0$，则 $\cosh\ell=\cosh\ell_0-d^2/(2Ra)$，从 $\sinh\ell_0=(R^2-a^2)/(2Ra)$ 得
$$
\ell=\ell_0-\frac{d^2}{R^2-a^2}+O(d^4),\qquad
\mathcal C(d)=\frac{2\pi}{\ell_0}
+\frac{2\pi d^2}{(R^2-a^2)\ell_0^2}
+O(d^4).
$$
左右平移内圆的两种构型由反射联系，能量不变；公式也只含 $d^2$，所以没有一次项。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解。** 对 $\cosh\ell=(R^2+a^2-d^2)/(2Ra)$ 求导得 $\ell'=-d/(Ra\sinh\ell)$，于是
$$
\mathcal C'(d)=\frac{2\pi d}{Ra\,\ell^2\sinh\ell}>0 .
$$
记 $c=(R-a)/(Ra)$，则窄隙下 $\ell\sim\sqrt{2c\varepsilon}$、$\sinh\ell\sim\ell$、$d/(Ra)\to c$，故
$$
\mathcal C'(d)\sim\frac{\pi}{2}
\sqrt{\frac{2Ra}{R-a}}\,\varepsilon^{-3/2}.
$$
这里先对精确式求导再取极限，没有未经检查地逐项微分一个只知渐近等价的式子。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解。** $\log|\Phi(z)|=\log|z-\alpha|-\log|z-\beta|$，两点都离开实际域，因此每一项在域内调和。外、内圈取值分别为 $\log r_+,\log r_-$，故 $u=(\log r_+-\log|\Phi|)/\ell$ 恰取零、一。在同心域内 $u_w(r)=\log(r_+/r)/\ell$，内圆的外法向朝向圆心，所以 $\partial_\nu u_w=1/(r_-\ell)$；乘该圈周长 $2\pi r_-$ 得 $2\pi/\ell$。共形变换下法向导数的伸缩因子与弧长因子相消，故原域内圈的总通量同为这一容量。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解。** 反演把 $|z|=r_+$ 送成 $|w|=1/r_+$ 的内圈，把 $|z|=r_-$ 送成 $|w|=1/r_-$ 的外圈；两圈标签交换。拉回不改 Dirichlet 能量，而将电位取 $1-u$ 也不改，所以容量相同。从半径看，新对数比为 $\log[(1/r_-)/(1/r_+)]=\log(r_+/r_-)$，直接代圆环公式也得到相同容量。

</div>

## 第三十一章

[返回第三十一章](31_near_contact_gap_and_capacity_asymptotics.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解。** 设底面为 $y=0$。$u=y/\varepsilon$ 调和，上下取值正确，左右两侧的法向导数为零。每条竖切线上的能量为 $\int_0^\varepsilon 1/\varepsilon^2\,dy=1/\varepsilon$，横向导数处处为零，故总能量 $2l/\varepsilon$ 达到切片下界。在整个固定宽度都只有 $\varepsilon$ 的厚度时，发散为 $\varepsilon^{-1}$；二次缝只有宽约 $\sqrt\varepsilon$ 的部分保持这么薄，所以领先阶改为 $\varepsilon^{-1/2}$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解。** 取 $x$ 为公共切向，在内切的一侧，以同一个法线坐标读取两条圆。外圆读数为 $R-x^2/(2R)+O(x^4)$，内圆为 $R-\varepsilon-x^2/(2a)+O(x^4)$。所以上减下得
$$
\delta_\varepsilon(x)=\varepsilon+\frac12(1/a-1/R)x^2+O(x^4).
$$
由 (31.4) 得领先项 $\pi\sqrt{2Ra/((R-a)\varepsilon)}$，与 (30.3) 同。两弧向同一个方向弯，所以此处取曲率之差，不能照抄两外侧圆盘相近时的曲率之和。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解。** (31.2) 的横向能量密度不超过常数乘 $x^6/(\varepsilon+\alpha x^4)$，从而在固定内盒有界。切片证明仍给容量等于 $\int_{-l}^{l}(\varepsilon+\alpha x^4)^{-1}\,dx+O(1)$。令 $x=(\varepsilon/\alpha)^{1/4}s$，得到
$$
\mathcal C(\Omega_\varepsilon)
=\frac{\pi}{\sqrt2\,\alpha^{1/4}}\varepsilon^{-3/4}+O(1).
$$
系数来自 $\int_{\mathbb R}(1+s^4)^{-1}\,ds=\pi/\sqrt2$：在正半轴用换元 $s\mapsto1/s$ 可把原积分写成 $(1+s^2)/(1+s^4)$ 的积分的一半，再将后者写成 $1/(s^2+\sqrt2s+1)$ 与 $1/(s^2-\sqrt2s+1)$ 的和的一半，配方积分即可。将缩放后的有限积分补到全实线，只多一个有界原尺度尾项，因为该尾在 $|s|>R$ 时是 $O(R^{-3})$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解。** 改进的余项使倒数之差至多为常数乘
$$
\frac{x^4+\varepsilon x^2}{(\varepsilon+x^2)^2}
=\frac{x^2}{\varepsilon+x^2}\le1.
$$
所以在固定宽度内积分误差统一有界，不再有三次误差造成的对数估计。又 (31.3) 的横向和缝外拼接误差均是 $O(1)$，而二次积分与全实线值 $\pi/\sqrt{\alpha\varepsilon}$ 只差一个有界尾，故总加性误差为 $O(1)$。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解。** 两个窄缝的竖切片互不重叠，能量下界直接加起来。上界在两处分别用线性候选，各自用互不相交的截断和其余地方的全局候选拼接；各自的横向误差和接缝外能量有界。因此
$$
\mathcal C(\Omega_\varepsilon)
=\frac{\pi}{\sqrt{\varepsilon}}\left(
\frac1{\sqrt{c_1\alpha_1}}+\frac1{\sqrt{c_2\alpha_2}}\right)
+O(1+|\log\varepsilon|).
$$
两条窄路都独立连接同样的两个电位，每一处单独承受完整的单位电位差，因此是并联能量相加；串联才会分配电位差并出现倒数相加。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 两个一形式因子在迹里交错，故 $\operatorname{tr}(A\wedge A)=-\operatorname{tr}(A\wedge A)=0$。但若取 $A=E_{12}\,dx+E_{21}\,dy$，其中 $E_{ij}$ 是矩阵单位，则 $A\wedge A=(E_{11}-E_{22})\,dx\wedge dy$，不是零矩阵。只是它的两个对角系数相加为零。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** $dF=dA\wedge A-A\wedge dA$；另外 $AF=A\wedge dA+A^3$、$FA=dA\wedge A+A^3$。三项在 $dF+AF-FA$ 中恰好相消。$k=1$ 时传递原始形式就是 $\operatorname{tr}(B)$，因为 $F_t^0=I$。也可直接由 $\operatorname{tr}(A^2)=0$ 得 $\operatorname{tr}F=d\operatorname{tr}A$ 在任一局部标架中成立；做差后 $\operatorname{tr}(B)$ 能在全局拼合。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 用直和联络，曲率块对角为 $F=\operatorname{diag}(F_1,F_2)$。每个 $F_j$ 都拉回自一个二维因子，所以 $F_1^2=F_2^2=0$，得 $\operatorname{tr}(F^2)=0$。但 $(\operatorname{tr}F)^2=(F_1+F_2)^2=2F_1\wedge F_2$，积分为 $2(\int_{S^2}F_1)(\int_{S^2}F_2)\ne0$。取迹后做平方会保留不同块之间的交叉项，先做矩阵平方再取迹则不会。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 北极附近令 $r=\sin\theta$，则 $(\cos\theta-1)d\varphi=-r^2d\varphi/(1+\cos\theta)$，而 $r^2d\varphi=x\,dy-y\,dx$ 是光滑一形式；分母在北极不为零。南极附近用 $(\cos\theta+1)d\varphi=r^2d\varphi/(1-\cos\theta)$，同理光滑。重叠处 $A_S-A_N=im\,d\varphi$，所以可取 $g=e^{im\varphi}$。全局曲率为 $-im\sin\theta\,d\theta\wedge d\varphi/2$，故按球面外向定向，$i\int_{S^2}F/(2\pi)=m$，等于过渡函数绕数。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 矩阵 $aI$ 与系数矩阵可交换，楔积上 $Aa+aA=0$，且 $a^2=0$，故 $F'=F+da\,I$。于是
$$
\operatorname{tr}(F'^2)-\operatorname{tr}(F^2)
=2 da\wedge\operatorname{tr}F+s\,da\wedge da
=d\bigl(2a\wedge\operatorname{tr}F+s,a\wedge da\bigr).
$$
最后一步用 $\operatorname{tr}F$ 闭合。所写原始形式中的两项均为全局形式。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 外微分展开 $d(A^3)=dA\wedge A^2-A\wedge dA\wedge A+A^2\wedge dA$。取迹时，第二项的最后一个 $A$ 跨过前面的次数 $1+2=3$，又给一个负号；第三项将次数二的 $dA$ 移到最前无符号，所以共给三倍同一项。循环移动一个 $A$ 穿过其他三个给 $\operatorname{tr}(A^4)=-\operatorname{tr}(A^4)=0$。最终
$$
d\operatorname{CS}(A)=\operatorname{tr}(dA\wedge dA)+2\operatorname{tr}(dA\wedge A^2)
=\operatorname{tr}(F^2).
$$

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 可取 $i=\operatorname{diag}(i,-i)$、$j=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$、$k=ij$。三者互相反交换且 $ijk=-I$。所以楔积评价在 $(i,j,k)$ 上，六种排列的交错符号各与矩阵换序的符号相消，合为 $6\operatorname{tr}(-I)=-12$。恒等 $g$ 的纯换框联络为 $\vartheta$，$\operatorname{CS}(\vartheta)=4\nu$，积分为 $8\pi^2$，归一差为一。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 单位四元数逆映射是 $(a,b,c,d)\mapsto(a,-b,-c,-d)$，在单位元切空间的导数是 $-I_3$，所以在该点反转所定定向。它是连通球面上的微分同胚，定向符号处处相同，故度数为 $-1$。由 (33.5)，归一积分差为 $-1$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 在北侧边界定向下，(33.6) 给归一积分为 $-2$。若把赤道暂改用反定向，$g$ 的度数也改为 $-2$；但 Stokes 仍以真正的北半球边界定向为准，因而用新的赤道参数写 (33.6) 时，右端前的负号要相应更换。四球面没有改定向，曲率积分仍为 $-2$。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 设延拓为 $\widetilde g:B^4\to SU(2)$。单位三球的体积形式 $\nu$ 闭合，故 $\int_{S^3}g^*\nu=\int_{B^4}d(\widetilde g^*\nu)=0$。由 (33.3) 或 (33.5)，归一积分差为零。但 (33.3) 允许非零的点态差，例如总积分为零的精确项，或者延拓且度数零、但在小邻域内仍有非零 Jacobian 的换框映射。积分为零不是三形式相等。

</div>


## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 写坐标 $(x,y,z)$，则
$$
\Theta=\frac{x\,dy\wedge dz-y\,dx\wedge dz+z\,dx\wedge dy}
 {4\pi(x^2+y^2+z^2)^{3/2}}.
$$
半径为 $R$ 的球面由径向投影等向地映到单位球面（外向法向在正倍缩放下不变），故拉回归一面积形式积分为一。也可把上式在 $R e$ 的切向代入：分子、分母的尺度 $R^3$ 在参数拉回中相消。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 交点符号之和为二。$q=2$ 时，$D$ 的负列有两条，$(−1)^q=1$，所以 $\ell=2$；当 $q=1$ 时只倒转一条列，故 $\ell=-2$。两次用的都是 $a-b$ 的方向约定。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** $p=1,q=2,n=4$ 时 $pq+n=6$，交换不变号。$p=2,q=2,n=5$ 时 $pq+n=9$，交换变号。两种情形中，交换因子的乘积取向都没有变号，但球面反向映射的度分别为正、负。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 将球中的每个 $a$ 沿线段收向球心，始终与 $B$ 分离。方向图同伦于 $(a,b)\mapsto(a_0-b)/|a_0-b|$，它仅依赖 $b$；球面的 $(n-1)$ 次形式经这种映射拉回为零，因为 $q<n-1$。同伦不改度，故原链接度为零。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 新方向图是原图再复合球面反向，故整个积分乘 $(-1)^n$，不是乘固定的负一。新差映射在交点的导数列为 $[-DF,DB]$，其符号是 $(-1)^{p+1}\epsilon$。因 $p+1=n-q$，这个因子等于 $(-1)^n(-1)^q$，与整体积分的变化一致。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 法盘给正相交，$q=1$，故 (35.3) 的积分为 $-1$。反转 $B$ 的定向使纤维积分的形式 $\alpha_B$ 变号，而经圆定向此处不动，所以积分改为 $+1$。若同时改法盘定向以保持正相交，就还会反转经圆定向。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 经球积分矩阵为 $(-1)^q I$。因此系数列为 $(-1)^q(2,-3)^{\mathsf T}$，即
$$
[\eta]=(-1)^q(2[\alpha_{B_1}]-3[\alpha_{B_2}]).
$$
对偶所给的维数保证无另一个所有经球积分为零却非零的独立类。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** 单位盘只包含左交点，按定义符号正，且 $q=2$，所以周期为一。半径二时还包含右交点。圆球在左、右极点的外向法向分别为 $-e_{x_1}$ 与 $+e_{x_1}$，当 $B$ 的定向沿球面保持时，两个切基相对同一组 $y$ 轴的定向必相反；这使相交符号互为相反数，周期为零。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 带号和为 $1+1-1=1$。按 (35.4)，$q$ 偶时跳跃为 $+1$，$q$ 奇时为 $-1$。这个符号由选定的差向量与乘积取向决定，不是把穿越次数取绝对值所得。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** $B$ 紧时，在远处 $|x-b|\ge|x|/2$。由 (34.1) 的行列式界，$n-1$ 个单位向量上的核值至多为 $|x-b|^{1-n}/|S^{n-1}|$（拉回的切向向量来自 $x$ 与 $-b$，长度不变）。沿 $B$ 积分后得到 $C_B|x|^{1-n}$ 的范数界。但小经球上的积分仍为 $(-1)^q\ne0$，所以衰减与补空间上的非恰当性完全可以同时成立。

</div>

## 第三十六章

[回到本章习题](36_exact_vorticity_forms_helicity_and_boundary_gauges.md#习题)

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

$d\alpha=-2\pi\sin(2\pi z)\,dz\wedge dx+2\pi\cos(2\pi z)\,dz\wedge dy$。交叉的两项在标准定向下分别给 $-2\pi\cos^2(2\pi z)$ 和 $-2\pi\sin^2(2\pi z)$，所以 $\alpha\wedge d\alpha=-2\pi\,dx\wedge dy\wedge dz$，在单位三环面上积分为 $-2\pi$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$\eta=c\,dx+d\phi$ 是闭一形式，故 $d\alpha'=d\alpha$。由 (36.2)，螺旋度之差为 $-\int_{\partial T^3}\iota^*(\eta\wedge\alpha)=0$。证明只用到 $\eta$ 闭和空间无边界，不要求其沿基本圈的周期为零。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

常系数形式 $dx\wedge dy$ 闭。若它等于全局 $d\alpha$，则在任意闭定向二维面上由 Stokes 应积分为零。但在 $z=z_0$ 的二维环面、取 $dx\wedge dy$ 定向时，积分恰为一，矛盾。以 $\Omega=dx\wedge dy\wedge dz$ 计，$\iota_{\partial_z}\Omega=dx\wedge dy$，故其向量场就是常值 $\partial_z$。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

$\eta\wedge\alpha=dy\wedge(z\,dx)=-z\,dx\wedge dy$。$z=1$ 处由外法向 $+\partial_z$ 得定向 $dx\wedge dy$，积分为 $-1$；$z=0$ 处拉回直接为零，故带公式的负号得到 $+1$。对于 $\eta=d\phi$，改用 (36.3)，而 $\beta=dz\wedge dx$ 在两片边界的拉回都为零，所以差为零。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

$(F^*\alpha)\wedge d(F^*\alpha)=F^*(\alpha\wedge d\alpha)$。因此对保持定向的 $F$，流形上的换元公式给相同的三维积分；若 $F$ 反转定向，则积分乘 $-1$，螺旋度变号。这里积分的是三形式，不能把定向符号误换成绝对 Jacobian。

</div>

## 第三十七章

[回到本章习题](37_euler_vorticity_transport_kelvin_and_helicity_balance.md#习题)

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

一形式的 Lie 导数是 $(\mathcal L_u\alpha)_i=u^j\partial_j u_i+u_j\partial_i u^j$。Euler 方程让前一项与时间导数合成 $-\partial_i p$，后一项是 $\partial_i(|u|^2/2)$。因此合并为 $-d(p-|u|^2/2)$。再取外导数并用交换关系 $d\mathcal L_u=\mathcal L_ud$ 和 $d^2=0$，得到涡量的齐次输运。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

随流曲线的积分等于 $\int_{\Gamma_0}\Phi_t^*\alpha(t)$，导数是 $-\int_{\Gamma_0}d(\Phi_t^*B)=0$，因为 $\Gamma_0$ 闭。若 $\partial\Sigma_t=\Phi_t(\Gamma_0)$ 且定向相容，Stokes 又给 $\int_{\Phi_t(\Gamma_0)}\alpha(t)=\int_{\Sigma_t}d\alpha(t)=\int_{\Sigma_t}\beta(t)$，即随流曲面的涡量通量。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

对任一边界分量 $S$，$\iota_S^*\beta=d(\iota_S^*\alpha)$，由于 $S$ 自身没有边界，积分为零。$B$ 在 $S$ 上的常数因子可提出，故即使各 $S$ 的常数不同，每一项仍为零。若只知 $\beta$ 闭，$\int_{\partial M}\iota^*\beta=\int_M d\beta=0$ 只保证全边界的和为零；没保证各连通分量的积分分别为零，乘以不同系数以后未必再相消。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

它只依赖 $z$，而第三速度分量为零，故散度和 $u\cdot\nabla u$ 都为零。又 $\Delta u_0=-(2\pi)^2u_0$，正好给所写的热衰减因子。记 $\sigma=\nu(2\pi)^2$，由 $\nabla\times u_0=-2\pi u_0$ 和 $\|u_0\|_2^2=1$，
$$
     \mathcal H(t)=-2\pi e^{-2\sigma t},\qquad
            \mathcal H'(t)=4\pi\sigma e^{-2\sigma t}.
$$
$\nu>0$ 时导数为正，数值从负侧趋零；绝对值则下降。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

两项仍只依赖 $z$ 且速度第三分量都为零，所以非线性对流对它们的和也为零。它们的频率分别为 $2\pi,4\pi$，精确解是
$$
 u(t)=e^{-\nu(2\pi)^2t}u_+
           +\tfrac1{\sqrt2}e^{-\nu(4\pi)^2t}u_- .
$$
旋度本征值分别为 $2\pi,-4\pi$，两模在单位环面上正交且各有平方范数一。因此
$$
           \mathcal H(t)=2\pi\big(e^{-2\nu(2\pi)^2t}
                                       -e^{-2\nu(4\pi)^2t}\big).
$$
在零时恰好相消，但正时间高频负项衰减得更快，因此 $\mathcal H(t)>0$，绝对值确实从零增加；这不是从负到零造成的表面上升。

</div>
