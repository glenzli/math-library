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
