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
