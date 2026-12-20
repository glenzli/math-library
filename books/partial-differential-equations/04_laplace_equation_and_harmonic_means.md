# 第四章　Laplace 方程与调和函数的平均值

设想一块薄板的温度已经不再随时间变化。在板内选一点，不直接测量它的温度，只沿着以它为圆心的一条小圆周测温，再按弧长取平均。这个平均能不能告诉我们圆心的温度？如果温度沿一个固定方向均匀升高，圆上相对的两点一个偏高，一个偏低，偏差正好抵消。然而，若温度分布是 $x^2+y^2$，以原点为圆心、半径为一，圆周上的读数处处是 $1$，圆心却是 $0$。可见，光滑并不能保证这样的抵消。对于均匀、无热源的薄板，真正起作用的是稳态温度满足的方程。这条方程还会回答另一个问题：如果板内某点已经达到全板的最高温，别处还能不能更凉？

## 4.1 稳态温度与调和函数

设薄板内部用平面开集 $\Omega$ 表示。在一个非空开时间区间内，若温度 $T(t,x,y)$ 有连续的一阶时间偏导数和二阶空间偏导数，且满足无热源的热方程
$$
T_t=\kappa(T_{xx}+T_{yy}),\qquad \kappa>0,
$$
那么当 $T(t,x,y)=u(x,y)$ 与时间无关时，左边为零。除以 $\kappa$，便得到 $u_{xx}+u_{yy}=0$。这是从一个已经处于稳态的温度分布得到的方程，并不需要先知道温度能否随时间趋于稳态。

**定义 4.1（Laplace 方程与调和函数）** 设 $\Omega\subset\mathbb R^2$ 为开集，$u\in C^2(\Omega;\mathbb R)$，即 $u$ 是实值函数，且直到二阶的偏导数都连续。定义
$$
\Delta u=u_{xx}+u_{yy}.
$$
方程 $\Delta u=0$ 称为 **Laplace 方程**。若对每个 $p\in\Omega$ 都有 $(\Delta u)(p)=0$，就称 $u$ 在 $\Omega$ 上**调和**。

方程要求两个方向的二阶偏导数相加为零，并不要求它们分别为零。例如，$x^2-y^2$ 沿水平方向的二阶偏导数是 $2$，沿竖直方向的是 $-2$。这种抵消原本是逐点发生的。要看它怎样约束一整圈的读数，需要把方程改写为关于半径和角度的式子。这里先在开集上讨论局部性质，到需要把结论传遍整个开集时，再加入连通性。

## 4.2 圆周平均为什么不随半径改变

**定义 4.2（圆周平均与圆盘平均）** 对 $a\in\mathbb R^2$ 和 $r>0$，记 $B(a,r)=\{p:|p-a|<r\}$，其闭圆盘 $\overline{B(a,r)}$ 由 $|p-a|\le r$ 给出，圆周 $\partial B(a,r)$ 由 $|p-a|=r$ 给出。若 $u$ 在圆周上连续，定义圆周平均
$$
M_u(a,r)=\frac{1}{2\pi r}\int_{\partial B(a,r)}u\,ds,
$$
其中 $ds$ 是弧长元。若 $u$ 在闭圆盘上连续，定义圆盘平均
$$
A_u(a,r)=\frac{1}{\pi r^2}\int_{B(a,r)}u\,dA,
$$
其中 $dA$ 是面积元。

记 $e(\theta)=(\cos\theta,\sin\theta)$。圆周参数 $a+r e(\theta)$ 的速度大小为 $r$，所以 $ds=r\,d\theta$。这个因子恰好与周长中的 $r$ 抵消：
$$
M_u(a,r)=\frac{1}{2\pi}\int_0^{2\pi}u(a+r e(\theta))\,d\theta.
\tag{4.1}
$$
换半径时，积分的角度区间不变，改变的是所取的点。于是可以直接考察这个积分怎样随 $r$ 变化。

**命题 4.3（Laplace 算子的极坐标公式）** 设 $\Omega\subset\mathbb R^2$ 为开集，$u\in C^2(\Omega;\mathbb R)$，$a\in\mathbb R^2$。在满足 $r>0$、$\theta\in\mathbb R$ 且 $p=a+r e(\theta)\in\Omega$ 的参数范围内，令 $v(r,\theta)=u(p)$。则
$$
(\Delta u)(p)=v_{rr}(r,\theta)+\frac{1}{r}v_r(r,\theta)
+\frac{1}{r^2}v_{\theta\theta}(r,\theta).
\tag{4.2}
$$

**证明。** 记 $e^\perp(\theta)=(-\sin\theta,\cos\theta)$，则 $e'=e^\perp$，$(e^\perp)'=-e$。设 $H=D^2u(p)$ 是 $u$ 在 $p$ 处的二阶偏导数矩阵。固定 $\theta$ 对 $r$ 求导时，$p_r=e$ 不随 $r$ 变化。链式法则给出
$$
v_r=\nabla u(p)\cdot e,\qquad v_{rr}=e^{\mathsf T}He.
$$
固定 $r$ 对 $\theta$ 求导时，$p_\theta=r e^\perp$，还要对方向 $e^\perp$ 本身求导。因此
$$
v_\theta=r\nabla u(p)\cdot e^\perp,\qquad
v_{\theta\theta}=r^2(e^\perp)^{\mathsf T}He^\perp-r\nabla u(p)\cdot e.
$$
代入式 (4.2) 的右边，含 $\nabla u(p)$ 的两项抵消，剩下 $e^{\mathsf T}He+(e^\perp)^{\mathsf T}He^\perp$。展开这两个二次式，两个对角项的系数都是 $\cos^2\theta+\sin^2\theta=1$，混合项的系数相互抵消。所得正是 $u_{xx}(p)+u_{yy}(p)$。

公式 (4.2) 在 $r>0$ 的点使用，不能把 $r=0$ 直接代入。下面要做的，恰恰是用圆心处的光滑性来约束正半径上的平均。

**命题 4.4（圆周平均值）** 设 $\Omega\subset\mathbb R^2$ 为开集，$u\in C^2(\Omega;\mathbb R)$ 且在 $\Omega$ 上调和。对任意 $a\in\Omega$ 和 $R>0$，若 $\overline{B(a,R)}\subset\Omega$，则 $M_u(a,R)=u(a)$。

**证明。** 固定 $a$，在 $0<r<R$ 时记 $M(r)=M_u(a,r)$，并令 $v(r,\theta)=u(a+r e(\theta))$。在 $(0,R)$ 的任一闭子区间上，$v$ 的前两阶径向导数都关于 $(r,\theta)$ 连续。由这些导数在闭子区间与 $[0,2\pi]$ 的乘积上的一致连续性，径向差商在角度上一致趋于相应的导数，因而式 (4.1) 可以在积分号下逐次求导。

对命题 4.3 的公式取角度平均。由于 $v_\theta$ 是 $2\pi$ 周期的，
$$
\int_0^{2\pi}v_{\theta\theta}(r,\theta)\,d\theta
=v_\theta(r,2\pi)-v_\theta(r,0)=0.
$$
再用 $\Delta u=0$，得到
$$
M''(r)+\frac{1}{r}M'(r)=0,
\qquad
\bigl(rM'(r)\bigr)'=0.
$$
所以 $rM'(r)$ 在 $(0,R)$ 上为常数。要确定这个常数，不能只看某一个圆，必须让圆缩向中心。由于 $\nabla u$ 在闭圆盘上连续，存在有限的 $K$ 使得 $|\nabla u|\le K$。命题 4.3 证明中的公式 $v_r=\nabla u\cdot e$ 给出 $|M'(r)|\le K$，从而 $rM'(r)\to0$。因此该常数为零，$M$ 在 $(0,R)$ 上不变。

当 $r\downarrow0$ 时，圆上各点距 $a$ 都是 $r$，由 $u$ 在 $a$ 处连续，$v(r,\theta)$ 一致趋于 $u(a)$。所以这个不变的平均就是 $u(a)$。当 $r\uparrow R$ 时，$u$ 在闭圆盘上的一致连续性又保证了式 (4.1) 中的积分趋于 $M_u(a,R)$，故等式在半径 $R$ 处也成立。这里 $u(a)$ 是半径趋零时的极限值，并不是用零周长作除数得到的平均。

## 4.3 从圆周到圆盘：平均与半径限制

把圆盘按离圆心的距离分成一层层薄环，每层都可以先沿角度取平均。不过，外层薄环比同样厚度的内层薄环面积大，合并时要带上半径这个权重。

**命题 4.5（圆盘平均值）** 设 $\Omega\subset\mathbb R^2$ 为开集，$u\in C^2(\Omega;\mathbb R)$ 且在 $\Omega$ 上调和。对任意 $a\in\Omega$ 和 $R>0$，若 $\overline{B(a,R)}\subset\Omega$，则 $A_u(a,R)=u(a)$。

**证明。** 以 $a$ 为极点，极坐标换元的面积元是 $\rho\,d\rho\,d\theta$。先对角度积分，再用式 (4.1)，得到
$$
A_u(a,R)
=\frac{1}{\pi R^2}\int_0^R\int_0^{2\pi}u(a+\rho e(\theta))\,\rho\,d\theta\,d\rho
=\frac{2}{R^2}\int_0^R \rho M_u(a,\rho)\,d\rho .
\tag{4.3}
$$
这一步只要求 $u$ 在闭圆盘上连续。现在用到调和性：对每个 $0<\rho\le R$，闭圆盘 $\overline{B(a,\rho)}$ 都包含在 $\Omega$ 内，命题 4.4 给出 $M_u(a,\rho)=u(a)$。代入式 (4.3)，再用 $\int_0^R\rho\,d\rho=R^2/2$，便得 $A_u(a,R)=u(a)$。

**例题 4.6（两个二次函数的平均）** 设 $P(x,y)=x^2-y^2$，$Q(x,y)=x^2+y^2$。求任意圆心 $a=(a_1,a_2)\in\mathbb R^2$、任意半径 $r>0$ 对应的圆周平均与圆盘平均。

**解。** 取圆周上的点 $a+r e(\theta)$，展开得
$$
\begin{aligned}
P(a+r e(\theta))&=P(a)+2r(a_1\cos\theta-a_2\sin\theta)+r^2\cos(2\theta),\\
Q(a+r e(\theta))&=Q(a)+2r(a_1\cos\theta+a_2\sin\theta)+r^2.
\end{aligned}
$$
$\cos\theta$、$\sin\theta$ 和 $\cos(2\theta)$ 在整圈上的积分都是零。于是 $M_P(a,r)=P(a)$，而 $M_Q(a,r)=Q(a)+r^2$。又因为 $\Delta P=2-2=0$，且 $P$ 在整个平面上是 $C^2$ 函数，命题 4.5 给出 $A_P(a,r)=P(a)$。对 $Q$ 则只能用不要求调和性的面积换元式 (4.3)：
$$
A_Q(a,r)=\frac{2}{r^2}\int_0^r \rho\bigl(Q(a)+\rho^2\bigr)\,d\rho
=Q(a)+\frac{r^2}{2}.
$$
$Q$ 与 $P$ 同样光滑，但 $\Delta Q=4$。对 $Q$ 而言，两种平均都高于中心值，而且差值随半径增大。

闭圆盘包含在开集内，是为了确保取平均时不会碰到函数没有定义或失去正则性的地方。只差圆周上的一个点，也不能直接套用命题 4.4。

**反例 4.7（圆周碰到一个奇点）** 取 $b=(1,0)$，在 $\Omega=\mathbb R^2\setminus\{b\}$ 上令
$$
u(x,y)=\frac{1-x}{(1-x)^2+y^2}.
$$
此函数在 $\Omega$ 上调和，且 $0<r<1$ 时有 $M_u(0,r)=1$。但在单位圆周上，即使给缺失的点补上一个值，也不能使所得的弧长平均等于 $u(0)$。

**验证。** 分母在 $\Omega$ 上为正，故 $u$ 在那里是 $C^2$ 的。以 $b$ 为极点，函数写成 $v(\rho,\theta)=-\cos\theta/\rho$。命题 4.3 中的三个径向和角向项相加得到 $(-2+1+1)\cos\theta/\rho^3=0$，所以 $u$ 调和。对 $0<r<1$，闭圆盘避开 $b$，命题 4.4 给出圆周平均 $u(0)=1$。而在单位圆周上，除 $b$ 外，
$$
u(\cos\theta,\sin\theta)=\frac{1-\cos\theta}{2-2\cos\theta}=\frac12.
$$
把 $b$ 处补成 $1/2$，得到连续的圆周函数，平均是 $1/2$；换成其他有限值也不影响积分。但这不是从圆盘内连续延伸得到的边界值，因为 $r\uparrow1$ 时，$u(r,0)=1/(1-r)$ 趋于无穷。

## 4.4 最高值若在域内取到

如果圆心已经取到全域的最高值，圆盘内没有任何读数能高过它。此时，平均值仍等于圆心值，就不可能有一小片地方比圆心低：低下去的部分无处补偿。连续性把“某一点偏低”变成“一小片地方偏低”，连通性则让这个局部论证能够推及全域。

**定理 4.8（强最大值原理）** 设 $\Omega\subset\mathbb R^2$ 是非空连通开集，$u\in C^2(\Omega;\mathbb R)$ 且在 $\Omega$ 上调和。若存在 $a\in\Omega$，使得对所有 $p\in\Omega$ 都有 $u(p)\le u(a)$，则对所有 $p\in\Omega$ 都有 $u(p)=u(a)$。

**证明。** 令 $m=u(a)$，$S=\{p\in\Omega:u(p)=m\}$。集合 $S$ 非空，因为它含有 $a$。它在 $\Omega$ 中相对闭：若某处 $u(p)<m$，连续性保证该严格不等式在 $p$ 附近仍成立。

现在任取 $b\in S$。由 $\Omega$ 的开性，可取 $r>0$ 使 $\overline{B(b,r)}\subset\Omega$。命题 4.5 适用于这个闭圆盘，给出
$$
\int_{B(b,r)}(m-u)\,dA=\pi r^2\bigl(m-u(b)\bigr)=0.
$$
被积函数处处非负。若圆盘内有一点 $q$ 使 $m-u(q)>0$，由连续性，可取一个包含在 $B(b,r)$ 内的小圆盘 $B(q,\delta)$，使其中每一点的 $m-u$ 都至少为 $(m-u(q))/2$。这样原积分至少为 $\pi\delta^2(m-u(q))/2>0$，矛盾。因此整个 $B(b,r)$ 都包含在 $S$ 中，$S$ 也相对开。

如果 $S\ne\Omega$，那么 $S$ 与 $\Omega\setminus S$ 就把 $\Omega$ 分成两个不交的非空相对开集，这与连通性矛盾。因此 $S=\Omega$。

对 $-u$ 应用定理 4.8，可得相应的最小值结论：如果调和函数在域内取到全域最小值，它也必为常数。

**例 4.9（边界取值与不连通的情形）**

- 在单位开圆盘内，$u(x,y)=x$ 是调和的，因为它的两个二阶偏导数均为零。它的上确界是 $1$：圆盘内每一点都满足 $x<1$，但沿 $(r,0)$ 让 $r\uparrow1$，函数值趋于 $1$。连续延伸到闭圆盘后，最大值在边界点 $(1,0)$ 取到。这并不迫使 $u$ 为常数。
- 取 $\Omega=B((-2,0),1)\cup B((2,0),1)$，令 $u$ 在左圆盘上恒为 $1$，在右圆盘上恒为 $0$。每一点附近 $u$ 都是常数，所以 $u\in C^2(\Omega;\mathbb R)$ 且调和。它在左圆盘的内点取到全域最大值，却不在整个 $\Omega$ 上恒定；这里缺少的是连通性。

如果区域有界，而且函数连续到边界，就可以先在闭包上找最大值和最小值，再判断它们能不能只出现在内部。

**推论 4.10（边界给出的上下界）** 设 $\Omega\subset\mathbb R^2$ 为非空有界连通开集，$u$ 在 $\overline\Omega$ 上连续，且在 $\Omega$ 上是 $C^2$ 的调和函数。则对每个 $p\in\overline\Omega$，
$$
\min_{\partial\Omega}u\le u(p)\le \max_{\partial\Omega}u.
$$

**证明。** $\overline\Omega$ 是紧集，$\partial\Omega$ 是它的非空闭子集。边界非空是因为非空有界开集若没有边界，就会成为连通平面中的非空真子集而又既开又闭。由连续性，$u$ 在闭包上取到最大值。若取值点在边界，上界成立；若在 $\Omega$ 内，定理 4.8 说明 $u$ 在 $\Omega$ 内为常数，再由连续性，它在边界上也取这个常数。对 $-u$ 使用同一论证，得到下界。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（一般二次函数）** 设 $q(x,y)=Ax^2+2Bxy+Cy^2+Dx+Ey+F$，系数均为实数。对任意 $a\in\mathbb R^2$ 和 $r>0$，求 $M_q(a,r)$ 与 $A_q(a,r)$。证明：如果在某一个正半径的圆上，$q$ 的圆周平均等于圆心值，那么 $q$ 在整个平面上调和。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（缺了一点的平面）** 令 $b=(1,0)$，$\Omega=\mathbb R^2\setminus\{b\}$。

1. 设 $f\in C^2((0,\infty);\mathbb R)$，$u(p)=f(|p-b|)$。求所有使 $u$ 在 $\Omega$ 上调和的 $f$，并判断哪些 $u$ 可以连续延伸到 $b$。
2. 取 $f(\rho)=\log\rho$，$a=(0,0)$，$r=2$。证明 $a$ 和 $\partial B(a,r)$ 都在 $\Omega$ 内，但 $M_u(a,r)\ne u(a)$。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（连续到圆周就够吗）** 设 $a\in\mathbb R^2$、$R>0$，$u$ 在 $\overline{B(a,R)}$ 上连续，在 $B(a,R)$ 内是 $C^2$ 的调和函数。证明即使没有关于圆周上导数的假设，仍有 $M_u(a,R)=A_u(a,R)=u(a)$。说明反例 4.7 为什么不与此结论矛盾。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（比较两个稳态）** 设 $\Omega\subset\mathbb R^2$ 是非空有界连通开集，$u,v$ 都在 $\overline\Omega$ 上连续，并在 $\Omega$ 上是 $C^2$ 的调和函数。若 $u\le v$ 在 $\partial\Omega$ 上成立，证明它在 $\overline\Omega$ 上也成立。据此求单位开圆盘内调和、在闭圆盘上连续、且在单位圆周上等于 $x^2$ 的唯一函数。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（从小圆的平均反推方程）** 设 $\Omega\subset\mathbb R^2$ 为开集，$u\in C^2(\Omega;\mathbb R)$。假设对每个 $a\in\Omega$，都存在一列正半径 $r_n\to0$，使得 $\overline{B(a,r_n)}\subset\Omega$ 且 $M_u(a,r_n)=u(a)$。用圆心处的二阶 Taylor 展开证明 $u$ 在 $\Omega$ 上调和。再举出一个 $C^2$ 函数，它在某一个圆上满足平均等式，但在该圆心处的 Laplace 算子值不为零。

</div>
