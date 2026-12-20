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
