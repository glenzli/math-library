# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解**　每项都是仿射残差的平方乘以正数。对任意两个不同的位移向量，至少有一个坐标不同，因而前两项中至少有一项残差不同。由（1.1），这一项的凸性不等式严格，其他各项的差非负，所以 $W$ 严格凸。

在整个平面上求梯度：
$$
\nabla W(u,v)=(2u-v-1,\ 2v-u-3).
$$
令第一分量为零，得 $v=2u-1$。代入第二分量为零的方程，得 $3u=5$，故驻点为 $(5/3,7/3)$。它是全局极小点，且由严格凸性知其唯一。对应的三个残差为 $2/3,-2/3,-2/3$，所以最小值为
$$
\tfrac12\big[(2/3)^2+(-2/3)^2+(-2/3)^2\big]=\tfrac23.
$$

加上限位后，原来的极小点不可行。在边界 $u=1$ 上，能量为 $\tfrac12[(v-3)^2+(v-1)^2]=(v-2)^2+1$，所以先取边界上最好的点 $c=(1,2)$。还要和所有可行点比较。由于 $\nabla W(c)=(-1,0)$，由（1.2），对任意 $u\le1$ 和 $v\in\mathbb R$，
$$
W(u,v)\ge W(c)+\langle(-1,0),(u-1,v-2)\rangle
=1+(1-u)\ge1.
$$
因此 $c$ 是极小点，最小值是 $1$。半平面 $u\le1$ 是凸集，因为两个不超过 $1$ 的横坐标的加权平均仍不超过 $1$。故限制后的严格凸性仍保证唯一性。$c$ 不是 $W$ 的驻点；在 $c$ 沿负梯度走会使 $u$ 超过 $1$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解**　记 $S_\alpha=\{x\in C:f(x)\le\alpha\}$。若 $x,y\in S_\alpha$，$0\le\lambda\le1$，则由 $C$ 的凸性，$z=(1-\lambda)x+\lambda y$ 在 $C$ 中。又由 $f$ 的凸性，
$$
f(z)\le(1-\lambda)f(x)+\lambda f(y)
\le(1-\lambda)\alpha+\lambda\alpha=\alpha.
$$
所以 $z\in S_\alpha$。若 $S_\alpha$ 为空，也没有点对违反凸集的定义。

若最小值 $m$ 取到，则 $S_m$ 中的点都满足 $f(x)=m$，因为 $m$ 已经是下界。于是 $S_m$ 恰好是全局极小点集，因而是凸集。若没有全局极小点，极小点集为空，也是凸集。

对 $W(u,v)=(u-v)^2$，由（1.1）可知 $W$ 凸。它非负，且恰在 $u=v$ 时为零，所以全局极小点集是直线 $\{(u,v):u=v\}$。取这条直线上的两个不同点，比如 $(0,0)$ 和 $(1,1)$，两端和中点的能量都为零，严格凸性不等式不成立。命题 1.2 要求严格凸，这里不满足该要求。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解**　若梯度比较条件成立，则对任意 $y\in C$，由（1.2）有
$$
f(y)\ge f(x_\ast)+\langle\nabla f(x_\ast),y-x_\ast\rangle\ge f(x_\ast).
$$
所以 $x_\ast$ 是全局极小点。

反过来，设 $x_\ast$ 是 $C$ 上的全局极小点。固定 $y\in C$，由 $C$ 的凸性，对 $0<s\le1$，$x_\ast+s(y-x_\ast)$ 都可行。因而
$$
\frac{f(x_\ast+s(y-x_\ast))-f(x_\ast)}{s}\ge0.
$$
令 $s\downarrow0$，由 $f$ 在 $U$ 上的可微性，左边趋于 $\langle\nabla f(x_\ast),y-x_\ast\rangle$，所以所需的不等式成立。这里不必向线段反方向移动，也就不需要 $C$ 是开集。

应用于读数问题，可取 $U=\mathbb R$，且 $e'(t)=2(t-2)$。若 $0\le L<2$，取 $t_\ast=L$，则对每个 $y\in[0,L]$，
$$
e'(L)(y-L)=2(L-2)(y-L)\ge0.
$$
这个判断也涵盖 $L=0$，此时唯一的可行点就是 $0$。若 $L\ge2$，取 $t_\ast=2$，梯度比较式左边恒为零。综合得 $t_\ast=\min\{L,2\}$；平方误差严格凸，所以极小点唯一。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解**　取 $C=[-2,-1]\cup[2,3]$，考察 $t_\ast=2$。开球 $|t-2|<1$ 中的可行点都满足 $2\le t<3$，故 $t^2\ge4=e(2)$，所以 $2$ 是局部极小点。点 $2+1/k$（$k\ge2$）可行且收敛到 $2$，说明 $2$ 不是孤立点。另一方面，$-1$ 可行且 $e(-1)=1<4$，所以 $2$ 不是全局极小点。

由（1.1），对实轴上的不同点 $p,q$ 和 $0<\lambda<1$，弦与平方函数在加权点的高度差是 $\lambda(1-\lambda)(p-q)^2>0$，所以目标函数在整个实轴上严格凸。失效的是可行集的凸性：$-1$ 和 $2$ 都可行，但它们的中点 $1/2$ 不可行。因此不能沿着这条线段从 $2$ 朝较优的点挪一小步。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解**　将（1.1）用于每路读数的残差并相加，得
$$
(1-\lambda)F(x)+\lambda F(y)-F((1-\lambda)x+\lambda y)
=\lambda(1-\lambda)\sum_{i=1}^N\langle a_i,x-y\rangle^2.
$$
对 $0<\lambda<1$，右边为零当且仅当 $x-y\in K$。若 $K=\{0\}$，不同的点给出正的差，所以 $F$ 严格凸。若 $K$ 含有非零向量 $h$，取 $x=h$、$y=0$，右边为零，故 $F$ 不严格凸。

为了证明取到，把所有预测读数合成向量。令 $A:\mathbb R^n\to\mathbb R^N$ 是线性映射 $(Ax)_i=\langle a_i,x\rangle$，令 $b=(b_1,\ldots,b_N)$。所有可预测的读数向量构成线性子空间 $S=\{Ax:x\in\mathbb R^n\}$。取 $S$ 的一组标准正交基 $e_1,\ldots,e_d$，令
$$
p=\sum_{j=1}^d\langle b,e_j\rangle e_j,\qquad q=b-p.
$$
若 $S=\{0\}$，就取空和 $p=0$。由标准正交性，$q$ 与每个基向量垂直，因而与整个 $S$ 垂直。由于 $Ax-p$ 属于 $S$，有
$$
F(x)=\|Ax-b\|^2=\|Ax-p\|^2+\|q\|^2\ge\|q\|^2.
$$
又因为 $p\in S$，至少有一个 $x_\ast$ 满足 $Ax_\ast=p$，它使上式取等。于是最小值 $\|q\|^2$ 一定取到，不需要对 $K$ 作额外假设。

由同一个等式，$x$ 是全局极小点当且仅当 $Ax=p$，也就是 $A(x-x_\ast)=0$。后者按定义等价于 $x-x_\ast\in K$。因此全体极小点为 $\{x_\ast+h:h\in K\}$。若 $K$ 含有非零向量 $h$，则整条直线 $x_\ast+th$（$t\in\mathbb R$）上的点都给出同一组最优预测读数。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解**

取 $e_1=u/\sqrt{2}$。从 $v$ 中去掉沿 $e_1$ 的分量，剩下
$$
v-\langle v,e_1\rangle e_1
=v-\tfrac12u=\tfrac12(-1,1,2)^\mathsf{T}.
$$
它非零，与 $e_1$ 正交。将它单位化得到 $e_2=(-1,1,2)^\mathsf{T}/\sqrt{6}$。由于 $e_1$ 张成 $u$ 所在的直线，而 $v$ 可由 $e_1,e_2$ 线性表示，这两个向量是 $S$ 的一组标准正交基。

计算 $\langle b,e_1\rangle=3/\sqrt{2}$、$\langle b,e_2\rangle=1/\sqrt{6}$，于是
$$
P_Sb=\tfrac32(1,1,0)^\mathsf{T}+\tfrac16(-1,1,2)^\mathsf{T}
=\tfrac13(4,5,1)^\mathsf{T}.
$$
残差为 $\tfrac13(-1,1,-1)^\mathsf{T}$，故距离为 $\sqrt{3}/3$。

若直接相加两个直线投影，得到
$$
q=\frac{\langle b,u\rangle}{\|u\|^2}u+
\frac{\langle b,v\rangle}{\|v\|^2}v
=\tfrac32u+v=(3/2,5/2,1)^\mathsf{T}.
$$
此时 $\langle b-q,u\rangle=-1\ne0$，所以 $b-q$ 不与 $S$ 正交，$q$ 不是所求投影。这里 $\langle u,v\rangle=1$；加上沿 $v$ 的分量会改变残差与 $u$ 的内积，两个方向不能各算各的。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解**

记 $S=\operatorname{im}A$。对给定的 $b$，最小二乘残差是 $r=b-P_Sb$，分量之和为 $\langle\mathbf{1},r\rangle$。若 $\mathbf{1}\in S$，则由 $r\perp S$，对每个 $b$ 这个和都为零。

反过来，假设这个和对每个 $b$ 都为零，特别取 $b=\mathbf{1}$。记 $p=P_S\mathbf{1}$、$r=\mathbf{1}-p$，则 $p\perp r$，从而
$$
0=\langle\mathbf{1},r\rangle=\langle p+r,r\rangle=\|r\|^2.
$$
所以 $\mathbf{1}=p\in S$。这一步需要“对每个 $b$”的条件；只知道某一次拟合的残差之和为零，并不能作出这个推断。

对所给矩阵和读数，正规方程为 $5x=3$，故最优参数为 $3/5$，拟合向量为 $(3/5,6/5)^\mathsf{T}$。残差 $(2/5,-1/5)^\mathsf{T}$ 与 $A$ 的列正交，但它的分量之和为 $1/5$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解**

令 $D=\operatorname{diag}(\sqrt{w_1},\ldots,\sqrt{w_m})$，即把各权重的平方根放在对角线上。逐项平方可得
$$
E_w(x)=\tfrac12\|DAx-Db\|^2.
$$
因此可直接对矩阵 $DA$ 和读数 $Db$ 使用正规方程。令 $W=D^\mathsf{T}D=\operatorname{diag}(w_1,\ldots,w_m)$，则方程为
$$
(DA)^\mathsf{T}(DA)x=(DA)^\mathsf{T}(Db),
\qquad\text{即}\qquad
A^\mathsf{T}WAx=A^\mathsf{T}Wb.
$$
这一步只用了两个能量表达式相等，不要求 $D$ 可逆；权重为零的观测不计入能量。

常数模型对应 $A=(1,1,1)^\mathsf{T}$，正规方程是 $(1+2+1)x=1\cdot 0+2\cdot 1+1\cdot 4$，所以唯一的最优参数为 $x=3/2$。最小能量为
$$
\frac12\left[\left(\frac32\right)^2
+2\left(\frac12\right)^2+\left(-\frac52\right)^2\right]
=\frac92.
$$
若所有权重都为零，则 $E_w(x)$ 恒为零，正规方程成为 $0=0$，每个参数都是最优参数。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解**

记 $K=\ker A$，取任意一个最小二乘解 $x_0$。全体解为 $x_0+K$。在参数空间里作正交投影，令
$$
q=x_0-P_Kx_0.
$$
由于减去的是核中的向量，$q$ 仍是一个解；由投影的定义，$q\perp K$。任意另一个解都可写成 $q+k$，其中 $k\in K$。若 $q+k$ 也与 $K$ 正交，则 $k$ 既在 $K$ 中又与 $K$ 正交，故 $k=0$。同时，
$$
\|q+k\|^2=\|q\|^2+\|k\|^2
$$
只在 $k=0$ 时取到最小值，故 $q$ 是唯一的最小范数解。

对所给矩阵，方程 $Ax=b$ 可解，因此最小能量为零，全体最小二乘解就是精确解。两行方程是 $x_1+x_3=1$、$x_2+x_3=2$，解为
$$
x=(1-t,2-t,t)^\mathsf{T},\qquad t\in\mathbb{R}.
$$
齐次方程给出 $K=\operatorname{span}\{(-1,-1,1)^\mathsf{T}\}$。这一族解与核的生成向量的内积为 $3t-3$，故 $t=1$ 时与核正交，所求最小范数解为 $(0,1,1)^\mathsf{T}$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解**

若 $u\in S$，则 $T=S$，所以 $P_Tb=P_Sb$，能量不下降。

若 $u\notin S$，令 $p=P_Sb$、$r=b-p$、$w=u-P_Su$。由投影的定义，$r\perp S$ 且 $w\perp S$。若 $w=0$，则 $u=P_Su\in S$，故在这一情形中 $w\ne0$。又因 $u=P_Su+w$，且 $P_Su\in S$，所以
$$
T=S+\operatorname{span}\{w\}.
$$
要找 $T$ 中的垂足，只需从 $p$ 出发沿 $w$ 移动。取
$$
\alpha=\frac{\langle r,w\rangle}{\|w\|^2},
\qquad q=p+\alpha w.
$$
这里 $q\in T$。残差 $b-q=r-\alpha w$ 与 $S$ 正交，而且按 $\alpha$ 的取法也与 $w$ 正交，所以与整个 $T$ 正交。因此 $P_Tb=q$。

在 $S$ 中的最小能量是 $\tfrac12\|r\|^2$，在 $T$ 中则是 $\tfrac12\|r-\alpha w\|^2$。由 $r=(r-\alpha w)+\alpha w$ 是正交分解，两者之差为
$$
\frac12\|\alpha w\|^2
=\frac{\langle r,w\rangle^2}{2\|w\|^2}.
$$
下降量为零当且仅当 $\langle r,w\rangle=0$。因为 $r\perp S$，有 $\langle r,w\rangle=\langle r,u\rangle$。所以两个情形可以用同一个判据表述：恰在原残差与 $u$ 正交时，加入这个方向不会降低能量；当 $u\in S$ 时，该条件自动成立。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 共轭是 $ux$ 在 $[\alpha,\beta]$ 上的上确界。当 $u>0$ 时，$ux$ 随 $x$ 递增，最大值在 $\beta$ 处；当 $u<0$ 时随 $x$ 递减，最大值在 $\alpha$ 处；当 $u=0$ 时恒为零。因此
$$
h^*(u)=
\begin{cases}
\beta u,&u>0,\\
0,&u=0,\\
\alpha u,&u<0.
\end{cases}
$$
区间外的 $x$ 不可能取等号。区间内等号等价于 $ux=h^*(u)$，故所有取等号的情形是：$u>0$ 且 $x=\beta$；$u<0$ 且 $x=\alpha$；或 $u=0$ 且 $x\in[\alpha,\beta]$。若 $\alpha=\beta$，这就表示唯一的域内点对所有 $u$ 都取等号。

对非空的开区间，$u>0$ 时令 $x$ 从左边趋于 $\beta$，$u<0$ 时令 $x$ 从右边趋于 $\alpha$，得到同样的上确界，但都不能在开区间内取到。$u=0$ 时仍处处取到零。因此共轭不变，等号只在 $u=0$ 且 $x\in(\alpha,\beta)$ 时成立。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 令 $f(x)=\frac12\|x\|^2$，$B(x_1,x_2)=x_1+2x_2$，$g=\delta_{\{3\}}$。这样 $g(Bx)$ 在约束成立时为零，否则为 $+\infty$。由
$$
\langle u,x\rangle-\tfrac12\|x\|^2
=\tfrac12\|u\|^2-\tfrac12\|x-u\|^2
$$
知 $f^*(u)=\frac12\|u\|^2$，上确界恰在 $x=u$ 处取到。$g$ 的有效定义域只有 $3$，所以 $g^*(y)=3y$。由 $B^\top y=(y,2y)$，可得 $Y=\mathbb R$，且
$$
D(y)=-\tfrac52 y^2-3y
=-\tfrac52\left(y+\tfrac35\right)^2+\tfrac9{10}.
$$
唯一的对偶最优点是 $y_*=-3/5$，对偶值为 $9/10$。

要使 $f$ 一侧取等号，须取 $x_*=-B^\top y_*=(3/5,6/5)$。这个点满足 $Bx_*=3$，而 $g(3)+g^*(y_*)=3y_*$，所以 $g$ 一侧也取等号。由命题 3.2，$x_*$ 原问题最优，原值为 $\frac12\|x_*\|^2=9/10$。任何其他原最优点与 $y_*$ 配对也必须使 $f$ 一侧取等号，因而仍须等于 $x_*$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 对 $u=(u_1,u_2)$，共轭中的表达式可写成
$$
u_1x_1-\tfrac12x_1^2+(u_2-c)x_2
=\tfrac12u_1^2-\tfrac12(x_1-u_1)^2+(u_2-c)x_2.
$$
若 $u_2\ne c$，固定 $x_1$，让 $x_2$ 沿使线性项增大的方向无界变化，上确界为 $+\infty$。若 $u_2=c$，取 $x_1=u_1$ 得到上确界 $\frac12u_1^2$。另一方面，
$$
yt-\tfrac12(t-1)^2
=y+\tfrac12y^2-\tfrac12(t-1-y)^2,
$$
所以 $g^*(y)=y+\frac12y^2$，对所有 $y$ 都有限。

这里 $-B^\top y=(-y,0)$，所以 $c=0$ 时 $Y=\mathbb R$，$c\ne0$ 时 $Y=\varnothing$。原目标在整个 $\mathbb R^2$ 上有限，配方给出
$$
P(x)=\left(x_1-\tfrac12\right)^2+\tfrac14+cx_2.
$$
当 $c=0$ 时，$p=1/4$，所有原最优点为 $(1/2,x_2)$，其中 $x_2\in\mathbb R$。此时
$$
D(y)=-y^2-y=\tfrac14-\left(y+\tfrac12\right)^2,
$$
故 $d=1/4$，唯一的对偶最优点是 $-1/2$。

当 $c\ne0$ 时，取 $x_1=1/2$，令 $x_2=-cs$、$s\to+\infty$，则 $P(x)=1/4-c^2s\to-\infty$，所以 $p=-\infty$，没有原最优点。由于 $Y=\varnothing$，有 $d=-\infty$，也没有对偶最优点。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 因为 $Bx=0$，原可行性只取决于 $0$ 是否属于 $(a,+\infty)$。若 $a<0$，则 $X=\mathbb R$，且 $P(x)=\frac12(x-1)^2$，故 $p=0$；若 $a\ge0$，则 $X=\varnothing$，$p=+\infty$。

对偶中 $-B^\top y=0$，且 $f^*(0)=\sup_x\{-\frac12(x-1)^2\}=0$。计算 $g^*(y)=\sup_{t>a}yt$：当 $y<0$ 时，令 $t\downarrow a$ 得上确界 $ay$；当 $y=0$ 时，上确界为零；当 $y>0$ 时，令 $t\to+\infty$ 得 $+\infty$。因此三种情形的对偶可行集都为 $Y=(-\infty,0]$，且对 $y\in Y$ 有 $D(y)=-ay$。

若 $a<0$，$D(y)$ 随 $y$ 递增，故 $d=0$，在 $y=0$ 取到。若 $a=0$，$D(y)$ 在 $Y$ 上恒为零，故仍有 $d=0$。若 $a>0$，让 $y\to-\infty$ 便有 $D(y)\to+\infty$，故 $d=+\infty$。所以原问题不可行并不意味着对偶目标一定无上界：$a=0$ 就是反例。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 有效定义域 $[0,+\infty)$ 非空且为凸集，函数不取 $-\infty$。为验证凸性，对 $r,s\ge0$ 和 $\theta\in[0,1]$，有
$$
(1-\theta)r+\theta s
-\bigl((1-\theta)\sqrt r+\theta\sqrt s\bigr)^2
=\theta(1-\theta)(\sqrt r-\sqrt s)^2\ge0.
$$
两边所比较的平方根及其加权平均都非负，开方后取负号，便得到 $g$ 的凸性不等式。

令 $v=\sqrt t$，则 $g^*(y)=\sup_{v\ge0}(yv^2+v)$。若 $y\ge0$，令 $v\to+\infty$ 得 $g^*(y)=+\infty$。若 $y<0$，配方得
$$
yv^2+v=y\left(v+\tfrac1{2y}\right)^2-\tfrac1{4y}.
$$
平方项的系数为负，且 $v=-1/(2y)>0$ 可行，所以 $g^*(y)=-1/(4y)$。

原问题唯一可行点是 $x=0$，故 $p=g(0)=0$。由 $f^*\equiv0$，对偶可行集为 $(-\infty,0)$，且 $D(y)=1/(4y)<0$。当 $y\to-\infty$ 时，$D(y)$ 趋于零，所以 $d=0$，但没有可行的 $y$ 取到这个值。

若 $y\in\partial g(0)$，则对每个 $t>0$ 必须有 $-\sqrt t\ge yt$，即 $y\le-1/\sqrt t$。右边在 $t\downarrow0$ 时趋于 $-\infty$，没有实数 $y$ 能满足，故 $\partial g(0)=\varnothing$。这解释了为什么没有对偶可行点能与原最优点组成一对取等号的点，尽管两个最优值相等。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 目标可微，约束是仿射等式，由命题 4.4，极小点须满足
$$
x_1+\lambda_1=0,\qquad
2x_2+\lambda_1+\lambda_2=0,\qquad
x_3+\lambda_2=0.
$$
由约束得 $x_1=3-x_2$、$x_3=5-x_2$。用第一、三式消去乘子，中间一式变成 $2x_2-(3-x_2)-(5-x_2)=0$，故 $x_2=2$。代回得
$$
x_*=(1,2,3),\qquad (\lambda_1,\lambda_2)=(-1,-3).
$$

为验证最小性，任取可行点 $x_*+h$。有 $Ah=0$，故由已满足的梯度方程，
$\nabla f(x_*)^\top h=-\lambda^\top Ah=0$。展开平方即得
$$
f(x_*+h)-f(x_*)
=\tfrac12(h_1^2+2h_2^2+h_3^2).
$$
只要 $h\ne0$，右端就严格为正。所以 $x_*$ 是唯一的全局极小点，最小值为 $\tfrac12(1+8+9)=9$。第一、三条梯度方程在该点分别确定两个乘子，故乘子也唯一。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 若 $a=A^\top v$，则对每个可行点 $x$，
$$
a^\top x=v^\top Ax=v^\top b.
$$
因此这个常数就是最小值，每个可行点都是全局极小点。若另有 $a=A^\top v'$，取任一可行点 $x_0$，便有 $(v-v')^\top b=(v-v')^\top Ax_0=0$，故常数与 $v$ 的选择无关。由定义 4.3，乘子须满足 $a+A^\top\lambda=0$，即 $A^\top(\lambda+v)=0$，所以在每个可行点，全部乘子构成集合 $-v+\ker A^\top$。

若 $a\notin\operatorname{im}A^\top$，由引理 4.2，$a$ 不与 $\ker A$ 正交。因此存在 $h\in\ker A$ 使 $a^\top h\ne0$；必要时把 $h$ 换成 $-h$，使 $a^\top h<0$。取一个可行点 $x_0$，则 $x_0+th$ 对所有 $t\ge0$ 都可行，且
$$
a^\top(x_0+th)=a^\top x_0+t\,a^\top h\longrightarrow-\infty.
$$

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 取 $Ax_0=b$。由定义 4.1 后的位移关系，全部可行点都可写成 $x_0+h$，其中 $h\in\ker A$。令 $W=B(\ker A)$，这是 $\mathbb R^p$ 的线性子空间。沿 $W$ 的一组标准正交基取坐标，把其余分量留在 $W^\perp$（见引理 4.2 的证明），可写成
$$
d-Bx_0=w+z,\qquad w\in W,\quad z\in W^\perp.
$$
因为 $Bh-w\in W$，正交性给出
$$
\tfrac12\|B(x_0+h)-d\|^2
=\tfrac12\|Bh-w\|^2+\tfrac12\|z\|^2.
$$
由 $w\in B(\ker A)$，存在 $h_0\in\ker A$ 使 $Bh_0=w$，故下界 $\tfrac12\|z\|^2$ 可以达到。达到该下界的充要条件是 $Bh=w$。

目标是凸可微的：例 4.7 中平方距离的凸性展开，用在 $Bx$ 和 $By$ 上即可；约束也是仿射的。因此由命题 4.4 和命题 4.6，任一相对局部极小点 $x_*$ 也都是全局极小点。写 $x_*=x_0+h_*$，则 $Bh_*=w$。另一个可行点 $x_0+h$ 取到最小值，当且仅当 $B(h-h_*)=0$；而可行性已保证 $h-h_*\in\ker A$。所以全体全局极小点恰为 $x_*+(\ker A\cap\ker B)$，唯一性等价于 $\ker A\cap\ker B=\{0\}$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 令 $g(x,y)=x^2+y^2-1$。它连续可微，且在单位圆上 $Dg(x,y)=(2x,2y)$ 不为零，因而有满行秩。目标处处可微，定理 4.11 的必要条件适用。式 (4.3) 给出
$$
1+2\lambda x=0,\qquad 2\lambda y=0,\qquad x^2+y^2=1.
$$
第一式要求 $\lambda\ne0$，所以第二式给出 $y=0$，再由第三式得 $x=\pm1$。全部点与乘子为
$$
(x,y)=(1,0),\quad \lambda=-\tfrac12;
\qquad
(x,y)=(-1,0),\quad \lambda=\tfrac12.
$$
圆上 $-1\le x\le1$，所以 $(1,0)$ 是全局极大点，$(-1,0)$ 是全局极小点。事实上，取充分小的非零 $t$，可行点 $(\cos t,\sin t)$ 的目标值小于 $1$，所以 $(1,0)$ 连相对局部极小点也不是。虽然目标是线性的、因而是凸的，圆的约束并非仿射等式，不能套用命题 4.6 的充分性。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** $Dg(s,t)=(t,s)$，所以 $Dg(0,0)=(0,0)$，其核包含 $(1,1)^\top$。假设有可行曲线 $\gamma(\tau)=(s(\tau),t(\tau))$，经过原点且在零处的速度为 $(1,1)^\top$。由可微性，
$$
\frac{s(\tau)}{\tau}\longrightarrow 1,\qquad
\frac{t(\tau)}{\tau}\longrightarrow 1.
$$
但对非零的 $\tau$，这两个差商的积等于 $g(\gamma(\tau))/\tau^2=0$，不可能趋于 $1$。因此这个速度不可实现。

另一方面，两条坐标轴都在可行集中。若 $f$ 在原点取得相对局部极小，则 $s\mapsto f(s,0)$ 和 $t\mapsto f(0,t)$ 都在零处取局部极小。用命题 4.4 证明中的两侧差商论证，两者导数都为零。这正给出 $\nabla f(0,0)=(0,0)^\top$。于是式 (4.3) 对每个 $\lambda\in\mathbb R$ 都成立。正则条件在这里不成立，却没有妨碍乘子的存在。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 对第一坐标平移后的变量 $u-1$ 应用例题 5.5 的平方函数凸性不等式，再乘以 $1/2$，可知 $f$ 凸。梯度为 $\nabla f(u,v)=(u-1,0)$，所以任意两点之间的梯度差的范数为 $|u-\tilde u|$，不超过两点的欧氏距离。函数非负，且恰在 $u=1$ 时取零，因此全局极小点为所有 $(1,v)$，其中 $v\in\mathbb R$。

步长为 $1$ 时，更新为 $(u,v)\mapsto (u,v)-(u-1,0)=(1,v)$。所以 $x_n=(1,2)$ 对所有 $n\ge1$ 成立。此时 $f(x_n)=0=f(1,0)$，但 $x_n$ 到 $(1,0)$ 的距离恒为 $2$，并不趋于这个指定的极小点。

对于任一极小点 $(1,v)$，初始平方距离为
$$
\|(3,2)-(1,v)\|^2=4+(2-v)^2.
$$
它在 $v=2$ 时最小。因此在定理 5.4 中选 $x^*=(1,2)$，给出的右端最小，等于 $2/n$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 引理 5.2 不要求凸性。用它导出的 (5.2)，在任意 $x$ 处取 $\alpha=1/M$，得到
$$
f_{\inf}\le f\left(x-\frac1M\nabla f(x)\right)
\le f(x)-\frac1{2M}\|\nabla f(x)\|^2.
$$
移项即得第一问。

同一条一步下降不等式用于迭代中的每个 $x_k$，给出
$$
\frac1{2M}\|\nabla f(x_k)\|^2\le f(x_k)-f(x_{k+1}).
$$
对 $k=0,\ldots,n-1$ 求和，右端相消为 $f(x_0)-f(x_n)$，而它不超过 $f(x_0)-f_{\inf}$。左端的 $n$ 个梯度范数平方之和，至少是其中最小值的 $n$ 倍。因此
$$
\frac{n}{2M}\min_{0\le k<n}\|\nabla f(x_k)\|^2
\le f(x_0)-f_{\inf}.
$$
这就是所求估计。这里取最小值的范围是 $x_0$ 到 $x_{n-1}$，即前 $n$ 次更新实际使用了梯度的点。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 记 $g_k=\nabla f(x_k)$，$\Delta_k=f(x_k)-f(x^*)$，$D_k=\|x_k-x^*\|^2$。由 $\alpha_k\le1/M$，有 $1-M\alpha_k/2\ge1/2$。将 $\alpha_k$ 代入引理 5.2 导出的 (5.2)，得到
$$
f(x_{k+1})\le f(x_k)-\frac{\alpha_k}{2}\|g_k\|^2.
$$
所以函数值单调不增。又由命题 5.3 的 (5.3)，$\Delta_k\le\langle g_k,x_k-x^*\rangle$。因此
$$
\Delta_{k+1}\le\langle g_k,x_k-x^*\rangle-\frac{\alpha_k}{2}\|g_k\|^2.
$$
将 $x_{k+1}-x^*=x_k-x^*-\alpha_k g_k$ 的平方展开，得到
$$
D_{k+1}=D_k-2\alpha_k\langle g_k,x_k-x^*\rangle+\alpha_k^2\|g_k\|^2.
$$
故 $\alpha_k\Delta_{k+1}\le(D_k-D_{k+1})/2$。按步长加权的好处是，右端求和时仍然逐项相消。由于对 $0\le k<n$ 有 $\Delta_{k+1}\ge\Delta_n$，且所有权重都为正，
$$
\Delta_n\sum_{k=0}^{n-1}\alpha_k
\le\sum_{k=0}^{n-1}\alpha_k\Delta_{k+1}
\le\frac{D_0-D_n}{2}\le\frac{D_0}{2}.
$$
分母 $\sum_{k=0}^{n-1}\alpha_k$ 对 $n\ge1$ 为正，除过去即得所求上界。若步长之和发散，上界趋于零，而 $\Delta_n\ge0$，所以 $f(x_n)\to f(x^*)$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 在两个接点 $x=\pm a$，内外两段的函数值都接到 $a^2/2$。两侧导数在 $-a$ 处都等于 $-a$，在 $a$ 处都等于 $a$。因此 $h_a$ 处处可微，且
$$
h_a'(x)=
\begin{cases}
-a,&x<-a,\\
x,&-a\le x\le a,\\
a,&x>a.
\end{cases}
$$
任取 $x<y$，用落在 $[x,y]$ 内的接点把区间分段。每一段上，导数的增量要么为零，要么等于该段长度。加起来得到 $0\le h_a'(y)-h_a'(x)\le y-x$，所以导数不减且是 $1$-Lipschitz 的。

由导数连续和一元微积分基本定理，
$$
h_a(y)-h_a(x)-h_a'(x)(y-x)
=\int_x^y\big(h_a'(s)-h_a'(x)\big)\,ds\ge0.
$$
当 $y\ge x$ 时，被积函数非负；当 $y<x$ 时，被积函数在 $[y,x]$ 上非正，而积分方向相反。为得到凸性，对任意 $x,y\in\mathbb R$ 和 $t\in[0,1]$，令 $z=(1-t)x+ty$。以上述不等式分别从 $z$ 比较到 $x$ 和 $y$，按权重 $1-t$ 和 $t$ 相加。导数项因 $(1-t)(x-z)+t(y-z)=0$ 而抵消，得到 $h_a(z)\le (1-t)h_a(x)+t h_a(y)$。此外，由分段表达式，$h_a$ 在 $0$ 取最小值 $0$，其余各点函数值为正。

现在取 $a=1/(2N)$。当 $0\le k<N$ 时，若 $x_k=1-ka$，则 $x_k\ge\tfrac12+a>a$，所以 $h_a'(x_k)=a$，下一步得到 $x_{k+1}=1-(k+1)a$。由 $x_0=1$ 归纳可得 $x_N=1-Na=1/2$。因为 $x_N\ge a$，且两段表达式在接点相等，
$$
h_a(x_N)-h_a(0)
=\frac a2-\frac{a^2}{2}
=\frac1{4N}-\frac1{8N^2}
\ge\frac1{8N}.
$$
若存在统一的 $C$ 使误差不超过 $C/N^2$，就有 $N\le8C$ 对所有正整数 $N$ 成立，矛盾。这一族函数共用 Lipschitz 上界 $1$ 和初始距离 $1$，所以不能仅凭这两个量把定理 5.4 的通用上界改为 $C/N^2$。这里随 $N$ 改变的是函数 $h_a$，并不是在断言某个固定函数的渐近误差。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 积分中的 $L(t,z,v)=\tfrac12v^2-2z$ 是 $C^2$ 函数。由命题 6.2，对每个端点为零的 $C^1$ 方向 $h$，
$$
\delta J[y;h]=\int_0^1(y'h'-2h)\,dt.
$$
由于 $L_{vv}=1$，定理 6.4 和命题 6.6 给出驻点方程 $y''=-2$。积分两次并代入端点条件，得到唯一候选 $y_*(t)=t(1-t)$。它满足定理 6.4 的方程，且 $p=y_*'$ 属于 $C^1$，所以确为驻点。

任意容许曲线可写成 $y_*+h$，其中 $h$ 两端为零。展开能量，利用定理 6.4 所给的 $\delta J[y_*;h]=0$，得到
$$
J[y_*+h]-J[y_*]=\tfrac12\int_0^1(h')^2\,dt.
$$
右端非负；若等于零，则由连续性 $h'=0$，再由端点条件 $h=0$。所以 $y_*$ 是唯一全局极小曲线。代入 $\int_0^1(y_*')^2\,dt=1/3$、$\int_0^1y_*\,dt=1/6$，得最小值 $-1/6$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** $L(t,z,v)=\tfrac12(1+t)v^2$ 为 $C^2$，$L_z=0$。定理 6.4 表明驻点必须满足 $((1+t)y')'=0$，故 $(1+t)y'$ 为常数。由两个端点条件，唯一候选为
$$
y_*(t)=\frac{\log(1+t)}{\log 2}.
$$

对任意容许曲线，由微积分基本定理 $\int_0^1 y'\,dt=1$。对连续函数 $\sqrt{1+t}\,y'$ 与 $(1+t)^{-1/2}$ 使用积分的 Cauchy–Schwarz 不等式，得到
$$
1\le \left(\int_0^1(1+t)(y')^2\,dt\right)
       \left(\int_0^1\frac{dt}{1+t}\right)
=2J[y]\log 2.
$$
第二个函数处处非零，等号成立当且仅当第一个函数是第二个函数的常数倍。对这里的连续函数，比例关系在整个区间上成立。于是等号恰要求 $(1+t)y'$ 为常数，端点条件又把这一常数确定为 $1/\log 2$。$y_*$ 达到下界，且是唯一全局极小曲线；最小值为 $1/(2\log 2)$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 取引理 6.3 证明中构造的试验函数 $\eta$，使 $\int_a^b\eta\,dt=1$。记 $k=\int_a^b f\eta'\,dt$。对任意 $\psi\in C_c^\infty(a,b)$，函数 $\psi-(\int_a^b\psi\,dt)\eta$ 的积分为零。将它代入题设，得到
$$
\int_a^b f\psi'\,dt=k\int_a^b\psi\,dt.
$$
又因 $\psi$ 的边界值为零，分部积分给出 $\int_a^b t\psi'\,dt=-\int_a^b\psi\,dt$。所以 $\int_a^b(f+kt)\psi'\,dt=0$ 对每个试验函数都成立。$f+kt$ 连续，由引理 6.3 第 2 条，它是常数。于是 $f(t)=\alpha-kt$。

反过来，若 $f(t)=\alpha+\beta t$，则对任意试验函数 $\varphi$，分部积分给出 $\int_a^b f\varphi'\,dt=-\beta\int_a^b\varphi\,dt$。当 $\varphi$ 的积分为零时，这正是所需条件。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 由反例 6.7，$y_*$ 是容许曲线，且 $r(t)=y_*'(t)$ 满足 $r(t)^3=t$。对任意容许曲线 $y$，记 $v=y'$、$h=y-y_*$。逐点有
$$
\tfrac14 v^4-\tfrac14 r^4-r^3(v-r)
=\tfrac14(v-r)^2\bigl((v+r)^2+2r^2\bigr)\ge0.
$$
等号当且仅当 $v=r$：如果括号为零，则 $r=0$ 且 $v+r=0$，同样得到 $v=r$。在能量差中补上刚才减掉的线性项，其积分恰好与高度项抵消：
$$
\int_{-1}^1\bigl(r^3(v-r)+h\bigr)\,dt
=\int_{-1}^1(t h'+h)\,dt=[t h(t)]_{-1}^1=0.
$$
因此 $J[y]-J[y_*]$ 正是上述非负余项的积分。若这个积分为零，余项的连续性迫使它处处为零，于是 $y'=y_*'$。两条曲线有同样的端点值，故 $y=y_*$。这证明了全局极小性和唯一性。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 这里 $L$ 是 $C^2$ 函数，$L_v=v$、$L_z=-\lambda z$。在零曲线上，$p=L_v$ 恒为零且 $p'=L_z=0$，所以由定理 6.4，零曲线对每个 $\lambda$ 都是驻点。

设 $u(t)=\sin(\pi t)$。在 $(0,1)$ 上 $u>0$，令 $w=u'/u$，则 $w'+w^2=u''/u=-\pi^2$。展开平方可得
$$
(y')^2-\pi^2 y^2=(y'-wy)^2+(w y^2)'.
$$
在 $[\varepsilon,1-\varepsilon]$ 上积分，再令 $\varepsilon\downarrow0$。为处理边界项，记 $M=\max_{[0,1]}|y'|$。由两个端点值为零，$|y(t)|\le M\min(t,1-t)$。又有 $tw(t)\to1$（$t\downarrow0$）和 $(1-t)w(t)\to-1$（$t\uparrow1$），所以 $w(t)y(t)^2$ 在两端都趋于零。故
$$
\int_0^1\bigl((y')^2-\pi^2y^2\bigr)\,dt
=\lim_{\varepsilon\downarrow0}\int_\varepsilon^{1-\varepsilon}(y'-wy)^2\,dt\ge0.
$$
若等号成立，任一内部闭子区间上平方项的积分都为零，由连续性得到 $y'-wy=0$ 在 $(0,1)$ 上处处成立。于是 $(y/u)'=0$，即 $y=c\,u$；这个等式由连续性延伸到端点。反过来，$y=c\,u$ 时平方项为零，等号成立。

现在将 $2J_\lambda[y]$ 写成上面的非负积分加上 $(\pi^2-\lambda)\int_0^1 y^2\,dt$：

- 若 $\lambda<\pi^2$，两项都非负，且第二项只有在 $y=0$ 时才为零。因此最小值为零，只由零曲线取得。
- 若 $\lambda=\pi^2$，最小值仍为零，恰由全部曲线 $y(t)=c\sin(\pi t)$（$c\in\mathbb R$）取得。
- 若 $\lambda>\pi^2$，取 $y=c\,u$，则 $J_\lambda[c\,u]=(\pi^2-\lambda)c^2/4$。令 $|c|\to\infty$，能量趋于 $-\infty$，所以没有全局最小值。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 记取最大值的三个仿射函数为 $\ell_1,\ell_2,\ell_3$。对于 $u,v\in\mathbb R$ 和 $\theta\in[0,1]$，每个 $\ell_i$ 都满足
$$
\ell_i(\theta u+(1-\theta)v)
=\theta\ell_i(u)+(1-\theta)\ell_i(v)
\le\theta H(u)+(1-\theta)H(v).
$$
对左边取最大值，得到 $H$ 的凸性。

比较三项可知，$H$ 在 $t<0$ 时为 $0$，在 $0<t<1$ 时为 $t$，在 $t>1$ 时为 $2t-1$。在这三个开区间上，$H$ 都在各点附近可微，由命题 7.4 得到次微分分别为 $\{0\}$、$\{1\}$、$\{2\}$。

在 $t=0$ 处，$H(0)=0$。按定义 7.2，在 $y<0$ 时检验 $H(y)\ge py$，得到 $p\ge0$；在 $0<y<1$ 时检验，得到 $p\le1$。反过来，若 $0\le p\le1$，则 $y\le0$ 时 $py\le0\le H(y)$，而 $y\ge0$ 时 $py\le y\le H(y)$。所以 $\partial H(0)=[0,1]$。

在 $t=1$ 处，$H(1)=1$。将 $1+p(y-1)\le H(y)$ 分别在 $0<y<1$ 和 $y>1$ 检验，得到 $p\ge1$ 和 $p\le2$。反过来，若 $1\le p\le2$，则
$$
1+p(y-1)\le
\begin{cases}
y,&y\le1,\\
2y-1,&y\ge1.
\end{cases}
$$
两个分支都不超过 $H(y)$，故 $\partial H(1)=[1,2]$。综上，
$$
\partial H(t)=
\begin{cases}
\{0\},&t<0,\\
[0,1],&t=0,\\
\{1\},&0<t<1,\\
[1,2],&t=1,\\
\{2\},&t>1.
\end{cases}
$$
其中恰在 $t\le0$ 时包含零，由命题 7.3，全局极小点集合为 $(-\infty,0]$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 记 $q(x)=\tfrac12\|x-a\|^2$，$N(x)=\|x\|$。平方展开给出
$$
q(y)-q(x)=\langle x-a,y-x\rangle+\tfrac12\|y-x\|^2.
$$
若 $p\in\partial N(x)$，则由定义 7.2 以及 $\lambda>0$，
$$
J(y)-J(x)\ge
\langle x-a+\lambda p,y-x\rangle+\tfrac12\|y-x\|^2
\qquad\text{对所有 }y\in\mathbb R^d.
$$
因此只要找到 $x$ 和 $p\in\partial N(x)$ 使 $x-a+\lambda p=0$，那么 $x$ 就是全局极小点。而且对 $y\ne x$，平方项严格为正，故极小点唯一。

若 $\|a\|\le\lambda$，取 $x=0$ 和 $p=a/\lambda$。因为 $\|p\|\le1$，例 7.6 保证 $p\in\partial N(0)$，且 $-a+\lambda p=0$。这包括 $\|a\|=\lambda$ 和 $a=0$。

若 $\|a\|>\lambda$，可在非零点使用例 7.6 的 $p=x/\|x\|$。此时所求等式为 $a=(1+\lambda/\|x\|)x$，所以 $x$ 与 $a$ 同向，且 $\|x\|=\|a\|-\lambda$。取 $x=(1-\lambda/\|a\|)a$，它确实非零，且代入 $p=x/\|x\|=a/\|a\|$ 就满足等式。综上，唯一的全局极小点是
$$
x_*=
\begin{cases}
0,&\|a\|\le\lambda,\\[2pt]
\bigl(1-\lambda/\|a\|\bigr)a,&\|a\|>\lambda.
\end{cases}
$$

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** $\iota_C$ 的有效定义域是非空凸集 $C$，且它在 $C$ 上恒为零，所以它满足定义 7.1。对任意 $x\in C$，定义 7.2 直接给出
$$
\partial\iota_C(x)
=\{p\in\mathbb R^d:\langle p,y-x\rangle\le0
   \ \text{对所有 }y\in C\}.
$$

两个圆盘都是非空凸集：它们各自包含圆心，且由三角不等式可知，圆盘内两点的凸组合到圆心的距离仍不超过 $1$。两盘都含原点。写 $p=(p_1,p_2)$，把 $z\in C_\pm$ 写成 $z=\pm e_1+w$，其中 $\|w\|\le1$。柯西–施瓦茨不等式给出 $\langle p,w\rangle\le\|p\|$；当 $p\ne0$ 时，取 $w=p/\|p\|$ 达到上界，$p=0$ 时则任意 $w$ 都达到上界。因此
$$
\sup_{z\in C_\pm}\langle p,z\rangle=\pm p_1+\|p\|.
$$
在 $x=0$ 处，属于 $\partial\iota_{C_\pm}(0)$ 的条件就是相应的上确界不大于零。对 $C_+$，这要求 $\|p\|\le -p_1$，恰在 $p_2=0$ 且 $p_1\le0$ 时成立；对 $C_-$，条件为 $\|p\|\le p_1$，恰在 $p_2=0$ 且 $p_1\ge0$ 时成立。所以
$$
\partial\iota_{C_+}(0)=(-\infty,0]\times\{0\},
\qquad
\partial\iota_{C_-}(0)=[0,+\infty)\times\{0\}.
$$

$C_+$ 中的点第一坐标非负，$C_-$ 中的点第一坐标非正。若一点同时在两盘内，则第一坐标为零，代回任一圆盘的不等式得到第二坐标也为零。因此 $C_+\cap C_-=\{0\}$，和函数为 $\iota_{\{0\}}$。在原点，它的支撑不等式只需对 $y=0$ 检验，故
$$
\partial(\iota_{C_+}+\iota_{C_-})(0)=\mathbb R^2.
$$
两个次微分都非空，但它们的集合和只是 $\mathbb R\times\{0\}$，所以命题 7.9 在这里仍是严格包含。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。**

1. $g$ 在 $x$ 的开邻域内取实值并在 $x$ 处可微，由命题 7.4，$\partial g(x)=\{\nabla g(x)\}$。又因为 $x$ 是共同有效定义域的点，命题 7.9 给出
   $$
   \{u+\nabla g(x):u\in\partial f(x)\}\subseteq\partial(f+g)(x).
   $$
   对反向包含，取 $p\in\partial(f+g)(x)$ 及任意 $y\in\operatorname{dom}f$。令 $z_t=x+t(y-x)$。当 $0<t<1$ 时，$z_t\in\operatorname{dom}f$；当 $t$ 还足够小时，$z_t$ 也在 $g$ 取有限值的开邻域内。对这样的 $t$，先用定义 7.2，再用 $f$ 的凸性，得到
   $$
   \begin{aligned}
   t\langle p,y-x\rangle
   &\le f(z_t)-f(x)+g(z_t)-g(x)\\
   &\le t\bigl(f(y)-f(x)\bigr)+g(z_t)-g(x).
   \end{aligned}
   $$
   除以 $t$ 并令 $t\downarrow0$，由 $g$ 在 $x$ 处可微，
   $$
   \langle p,y-x\rangle\le f(y)-f(x)+\langle\nabla g(x),y-x\rangle.
   $$
   这对每个 $y\in\operatorname{dom}f$ 成立，不要求 $g(y)$ 有限。于是 $p-\nabla g(x)\in\partial f(x)$，得到反向包含。

2. 取 $f=\iota_C$ 和 $g(z)=\tfrac12\|z-a\|^2$。由练习 7.3，$f$ 是 proper 凸函数。对任意 $u,v\in\mathbb R^d$ 和 $\theta\in[0,1]$，展开平方可得
   $$
   \theta g(u)+(1-\theta)g(v)-g(\theta u+(1-\theta)v)
   =\tfrac12\theta(1-\theta)\|u-v\|^2\ge0,
   $$
   所以 $g$ 凸。它处处取有限值，且由平方项的展开 $g(x+h)-g(x)=\langle x-a,h\rangle+\tfrac12\|h\|^2$，有 $\nabla g(x)=x-a$。

   距离非负，平方不改变大小比较。因此 $x\in C$ 到 $a$ 的距离在 $C$ 中最小，等价于 $x$ 是 $\iota_C+g$ 的全局极小点。由命题 7.3 和第 1 问，这又等价于 $a-x\in\partial\iota_C(x)$。代入练习 7.3 的次微分公式，恰得 $\langle a-x,y-x\rangle\le0$ 对所有 $y\in C$ 成立。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1。** 记 $z=(1-t)x+ty$，$g_m=f-\tfrac m2\|\cdot\|^2$。展开内积，有
$$
(1-t)\|x\|^2+t\|y\|^2-\|z\|^2
=t(1-t)\|y-x\|^2.
$$
因此，对任意 $x,y\in E$ 和 $t\in[0,1]$，不等式 $g_m(z)\le(1-t)g_m(x)+tg_m(y)$ 等价于
$$
f(z)\le (1-t)f(x)+tf(y)-\frac m2t(1-t)\|y-x\|^2.
$$
前一个不等式对所有这样的 $x,y,t$ 成立，恰好就是 $g_m$ 凸。由定义 8.1，这证明了所求的等价关系。若 $x\ne y$ 且 $0<t<1$，减去的二次项严格为正，所以 $f(z)<(1-t)f(x)+tf(y)$，即 $f$ 严格凸。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2。** 取 $x=(s,t)$，$d=(u,v)$。直接展开两个平方项，得到
$$
F_\lambda(x+d)-F_\lambda(x)-\langle\nabla F_\lambda(x),d\rangle
=\frac12(u+v)^2+\frac{\lambda}{2}(u^2+v^2).
$$
若 $\lambda>0$，右边至少为 $\tfrac\lambda2\|d\|^2$，由命题 8.3，$F_\lambda$ 是 $\lambda$-强凸的。取 $d=(1,-1)$ 时，上式右边恰等于 $\tfrac\lambda2\|d\|^2$，所以没有更大的强凸常数。若 $\lambda=0$，同一位移使余量为零，而 $\|d\|^2=2$，故命题 8.3 排除了任何正的强凸常数。此时余量仍处处非负，所以由引理 8.2，$F_0$ 凸。

当 $\lambda>0$ 时，由定理 8.5，只需求唯一的零梯度点。两个梯度分量为 $s+t-1+\lambda s$ 和 $s+t-1+\lambda t$。令它们为零并相减，得 $\lambda(s-t)=0$，即 $s=t$。代回得 $(2+\lambda)s=1$，因此唯一的全局极小点为
$$
(s,t)=\left(\frac1{2+\lambda},\frac1{2+\lambda}\right).
$$
当 $\lambda=0$ 时，$F_0(s,t)=\tfrac12(s+t-1)^2$，最小值为零，全部全局极小点恰好组成直线 $s+t=1$。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3。** 令 $g_m(x)=f(x)-\tfrac m2\|x\|^2$。它处处可微，$\nabla g_m(x)=\nabla f(x)-mx$。从题设的式 (8.3) 减去 $m\|y-x\|^2$，得到
$$
\langle\nabla g_m(y)-\nabla g_m(x),y-x\rangle\ge0
$$
对任意 $x,y\in E$ 成立。固定 $x,y$，令 $d=y-x$，并定义 $\phi(t)=g_m(x+td)$。对 $0<t<1$，把上式用于 $x$ 和 $x+td$，再除以 $t>0$，得到
$$
\phi'(t)-\phi'(0)=\langle\nabla g_m(x+td)-\nabla g_m(x),d\rangle\ge0 .
$$
$\phi$ 在 $[0,1]$ 上连续，在 $(0,1)$ 上可微。一元中值定理给出某个 $\theta\in(0,1)$，使得 $\phi(1)-\phi(0)=\phi'(\theta)\ge\phi'(0)$。写回原变量，就是
$$
g_m(y)-g_m(x)\ge\langle\nabla g_m(x),y-x\rangle .
$$
由于 $x,y$ 任取，引理 8.2 说明 $g_m$ 凸，再由定义 8.1 得 $f$ 是 $m$-强凸的。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4。** 由定理 8.5，$x_*$ 存在且 $\nabla f(x_*)=0$。令 $d=x-x_*$，$p=\nabla f(x)$。把命题 8.4 用于 $x_*,x$，再用柯西–施瓦茨不等式，得到
$$
m\|d\|^2\le\langle p,d\rangle\le\|p\|\|d\|.
$$
若 $d=0$，第一个不等式直接成立；若 $d\ne0$，除以 $m\|d\|$ 即可。

第二个不等式要以当前点 $x$ 为基点。由命题 8.3，在式 (8.2) 中取 $y=x_*$，移项并配方，得到
$$
\begin{aligned}
f(x)-f(x_*)
&\le\langle p,d\rangle-\frac m2\|d\|^2\\
&=\frac{\|p\|^2}{2m}-\frac m2\left\|d-\frac{p}{m}\right\|^2
\le \frac{\|p\|^2}{2m}.
\end{aligned}
$$
两个估计可以同时取等号。取 $E=\mathbb R$，$f(x)=mx^2/2$。按定义 8.1，扣去 $mx^2/2$ 后得到凸的零函数，所以 $f$ 是 $m$-强凸的。此时 $x_*=0$，且对任意 $x\ne0$，有 $|f'(x)|/m=|x|$ 和 $|f'(x)|^2/(2m)=mx^2/2=f(x)-f(0)$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5。** 两侧的表达式在 $t=1$ 处都给出函数值 $1$，在 $t=2$ 处都给出函数值 $3$；在每个连接点，左右导数都等于 $2$。所以 $G$ 处处可微。它的导数在三段上依次为 $2t$、$2$、$2t-2$，在整个实轴上非减。

对任意 $x\ne y$，由一元中值定理，$G(y)-G(x)=G'(\xi)(y-x)$，其中 $\xi$ 介于 $x,y$ 之间。若 $y>x$，则 $G'(\xi)\ge G'(x)$；若 $y<x$，则 $G'(\xi)\le G'(x)$，而 $y-x<0$。两种情形都得到 $G(y)-G(x)\ge G'(x)(y-x)$，$x=y$ 时等号成立。由引理 8.2，$G$ 凸。但在 $x=1,y=2$ 时，$G(2)-G(1)-G'(1)(2-1)=3-1-2=0$。由命题 8.3，任何 $m>0$ 都不可能是强凸常数。

另一方面，$G(0)=0$，且
$$
G(t)-\frac23t^2=
\begin{cases}
\frac13t^2,&t\le1,\\
\frac13+\frac23(t-1)(2-t),&1<t\le2,\\
\frac13(t-3)^2,&t>2.
\end{cases}
$$
三段都非负，所以 $\gamma=4/3$ 可用，也说明 $0$ 是唯一的全局极小点。在 $t=3$ 处，上式取等且 $t\ne0$，因此任何更大的 $\gamma$ 都不可用。所求最大值为 $4/3$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 因 $\alpha\ge0$，函数 $f$ 有限、连续且凸。固定 $x\in E$，按定义 9.4 展开目标，去掉与 $u$ 无关的项，得到
$$
\frac{1+\lambda\alpha}{2\lambda}\|u\|^2
-\frac{1}{\lambda}\langle x+\lambda\alpha a-\lambda b,u\rangle.
$$
配方后，这是 $\|u-p\|^2$ 的正倍数加常数，其中
$$
p=\frac{x+\lambda\alpha a-\lambda b}{1+\lambda\alpha}.
$$
因此 $T(x)=p$。对任意 $x,y$，有 $T(x)-T(y)=(x-y)/(1+\lambda\alpha)$。由于 $d\ge1$，可取 $x\ne y$，故最小 Lipschitz 常数恰为 $1/(1+\lambda\alpha)$。当 $\alpha=0$ 时，$T(x)=x-\lambda b$ 是平移；若同时 $b=0$，它就是恒等映射。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 区间非空且闭凸，例题 9.9 给出 $\iota_C$ 的正常性、下半连续性与凸性。再加上连续凸函数 $|\cdot|$，三项性质仍成立。因此命题 9.3 适用。令
$$
G(u)=|u|+\frac{(u-x)^2}{2\lambda},\qquad s=S_\lambda(x).
$$
按例题 9.8，$s$ 是 $G$ 在 $\mathbb R$ 上的唯一极小点；所求近端点则是 $G$ 在 $C$ 内的极小点。若 $s\in C$，答案就是 $s$。若 $a=b$，答案只能是 $a$。以下设 $a<b$。

若 $s<a$，对任意 $u\in(a,b]$，有 $a=(1-t)s+tu$，其中 $t=(a-s)/(u-s)\in(0,1)$。由 $G$ 的凸性和 $G(s)<G(u)$，
$$
G(a)\le (1-t)G(s)+tG(u)<G(u).
$$
所以约束极小点是 $a$。若 $s>b$，则对任意 $u\in[a,b)$，有 $b=(1-t)s+tu$，其中 $t=(s-b)/(s-u)\in(0,1)$，由此 $G(b)\le (1-t)G(s)+tG(u)<G(u)$，所以约束极小点是 $b$。在这两种情形中，靠近 $s$ 的区间端点也正是 $s$ 的最近点：分别有 $u-s\ge a-s>0$ 或 $s-u\ge s-b>0$。三种位置关系给出的答案合起来就是 $P_C(s)$。

取 $\lambda=1$、$C=[1,3]$、$x=4$。先做软阈值得到 $3$，再投影仍是 $3$；先投影得到 $3$，再做软阈值却得到 $2$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 函数在 $-1,1$ 处有限，因而正常。在这两点，函数值 $0$ 是全局下界；若序列趋向其他点，它最终在闭集 $\{-1,1\}$ 外，函数值为 $+\infty$。这验证了下半连续性。但两端点的函数值都是零，中点的值却为 $+\infty$，所以不凸。

目标只在 $-1,1$ 处有限。在 $1$ 处的值减去在 $-1$ 处的值，等于
$$
\frac{(1-x)^2-(-1-x)^2}{2\lambda}=-\frac{2x}{\lambda}.
$$
因此 $x<0$ 时极小点集合是 $\{-1\}$，$x>0$ 时是 $\{1\}$，$x=0$ 时是 $\{-1,1\}$。不论怎样在 $x=0$ 处选点，任取 $0<\varepsilon<1$，两个输入 $-\varepsilon,\varepsilon$ 的输出距离都是 $2$，大于输入距离 $2\varepsilon$。故不存在非扩张的选取。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 对任意 $x,y\in E$，记 $h=x-y$、$d=T(x)-T(y)$。则
$$
\|(2T-I)(x)-(2T-I)(y)\|^2-\|h\|^2
=\|2d-h\|^2-\|h\|^2
=4\bigl(\|d\|^2-\langle d,h\rangle\bigr).
$$
由于范数非负，左侧对所有 $x,y$ 非正，等价于 $2T-I$ 非扩张。右侧对所有 $x,y$ 非正，按定义 9.10，等价于 $T$ 牢固非扩张。

若 $T$ 牢固非扩张，则 $2T-I$ 非扩张，取负号不改变输出之间的距离，故 $2(I-T)-I=-(2T-I)$ 也非扩张。把刚证出的等价关系用于 $I-T$，即知 $I-T$ 牢固非扩张。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 令 $g(u)=f(u)-\frac{\mu}{2}\|u\|^2$。减去有限连续函数不改变有效域，并保留下半连续性，所以 $g$ 正常且下半连续；题设给出它的凸性。记 $c=1+\lambda\mu$、$\gamma=\lambda/c>0$。对任意 $x\in E$，配方得到
$$
f(u)+\frac{\|u-x\|^2}{2\lambda}
=g(u)+\frac{1}{2\gamma}\left\|u-\frac{x}{c}\right\|^2
+\frac{1-1/c}{2\lambda}\|x\|^2.
$$
末项与 $u$ 无关，故按定义 9.4，$P(x)=\operatorname{prox}_{\gamma g}(x/c)$。用命题 9.11 比较输入 $x/c$ 和 $y/c$，得到
$$
\|P(x)-P(y)\|^2
\le \left\langle P(x)-P(y),\frac{x-y}{c}\right\rangle .
$$
乘以 $c$ 即得所求不等式。若 $P(x)=P(y)$，距离估计直接成立；否则由 Cauchy–Schwarz 不等式并除以 $\|P(x)-P(y)\|$，得
$$
\|P(x)-P(y)\|\le \frac{1}{1+\lambda\mu}\|x-y\|.
$$
在 $\mathbb R$ 上取 $f(u)=\mu u^2/2$，此时 $g=0$，满足题设。由练习 9.1 的结果，$P(x)=x/(1+\lambda\mu)$，对任意不同的输入，距离估计都取等号。因此这个上界不能统一减小。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** 在 $[0,1]$ 上，$t$ 越大，非负距离 $2-t$ 越小，所以唯一最小点是 $1$。由 $f'(t)=t-2$，试走点为 $(1-\eta)x_k+2\eta$。它非负，故投影只需把超过 $1$ 的部分截去：
$$
x_{k+1}=\min\{1,(1-\eta)x_k+2\eta\}.
$$
若 $\eta=1$，试走点每次都是 $2$，因此 $x_0=0$，且 $x_k=1$ 对所有 $k\ge 1$ 成立。第一次到达的下标是 $1$。

若 $0<\eta<1$，设 $y_k=2(1-(1-\eta)^k)$。它满足 $y_0=0$ 和 $y_{k+1}=(1-\eta)y_k+2\eta$。下面验证 $x_k=\min\{1,y_k\}$。初值一致；若 $y_k<1$，代入递推便有 $x_{k+1}=\min\{1,y_{k+1}\}$。若 $y_k\ge 1$，则 $x_k=1$，下一试走点为 $1+\eta$；同时 $y_{k+1}\ge 1+\eta$，故等式仍成立。由归纳法，
$$
x_k=\min\{1,2(1-(1-\eta)^k)\},\qquad k\ge 0.
$$
第一次达到 $1$，等价于第一次有 $(1-\eta)^k\le 1/2$。因为 $\log(1-\eta)<0$，所求下标为
$$
\left\lceil\frac{\log(1/2)}{\log(1-\eta)}\right\rceil.
$$

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** 若 $x$ 是最小点，任取 $u\in C$。由凸集的线段性质，$x+t(u-x)\in C$ 对 $0<t\le 1$ 成立，故
$$
\frac{f(x+t(u-x))-f(x)}{t}\ge 0.
$$
令 $t$ 从右侧趋于零，由可微性得 $\langle\nabla f(x),u-x\rangle\ge 0$。反过来，引理 10.2 证明中的线性下界只用到凸性和可微性，因而对这里的 $f$ 仍有
$$
f(u)\ge f(x)+\langle\nabla f(x),u-x\rangle.
$$
若内积对所有 $u\in C$ 非负，则 $f(u)\ge f(x)$，所以 $x$ 是最小点。

在投影的变分刻画 (10.1) 中取 $p=x$、$z=x-\eta\nabla f(x)$。由于 $C$ 非空闭凸且 $x\in C$，投影等式等价于
$$
-\eta\langle\nabla f(x),u-x\rangle\le 0
\quad\text{对每个 }u\in C.
$$
对任意 $\eta>0$，这又等价于同一个梯度内积条件。因此，若投影等式对某个正步长成立，它就对所有正步长成立。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** 定义 $c=\max\{0,\eta L-1\}/(2-\eta L)$，分母为正。若 $\eta L\le 1$，由引理 10.2 的式 (10.2) 去掉非正的平方步长项；若 $1<\eta L<2$，用命题 10.5 证明中对该项的估计。两种情况下，对任意最小点 $u\in C$ 都有
$$
2\eta\bigl(f(x_{i+1})-f(u)\bigr)
\le D_i(u)-D_{i+1}(u),
\qquad
D_i(u)=\|x_i-u\|^2+2\eta c\bigl(f(x_i)-f(u)\bigr).
$$
左端非负，所以 $D_i(u)$ 不增。又因为目标值误差非负，$\|x_i-u\|^2\le D_i(u)\le D_0(u)$。固定一个最小点 $u$，这就给出了点列的有界性。

有限维欧氏空间中的有界点列有收敛子列，记 $x_{i_j}\to\bar x$。由 $C$ 的闭性，$\bar x\in C$。定理 10.3 和命题 10.5 各自覆盖相应的步长范围，给出 $f(x_i)\to f(u)$；再由 $f$ 连续，$f(\bar x)=f(u)$。因此 $\bar x$ 也是最小点。

现在用 $\bar x$ 作参照。$D_i(\bar x)$ 非负且不增，而沿子列，距离平方与目标值误差都趋于零，所以 $D_{i_j}(\bar x)\to 0$。对任意正误差限，一旦子列中有一项低于它，所有后续项也低于它。因此 $D_i(\bar x)\to0$，由 $\|x_i-\bar x\|^2\le D_i(\bar x)$ 得到整个点列收敛到 $\bar x$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** 反例 10.8 给出 $\inf_C f=0$。由于 $f'(x)=x/\sqrt{1+x^2}-1<0$，从 $x_0=1$ 出发，试走点总比当前点大，因而可行，无需改动。特别地，$x_k\ge1$，且
$$
d_k:=x_{k+1}-x_k
=1-\frac{x_k}{\sqrt{1+x_k^2}}
=\frac{1}{\sqrt{1+x_k^2}\bigl(\sqrt{1+x_k^2}+x_k\bigr)}.
$$
对 $x\ge 1$，有 $x\le\sqrt{1+x^2}\le 2x$，故
$$
\frac{1}{6x_k^2}\le d_k\le\frac{1}{2x_k^2}.
$$
展开立方，得
$$
x_{k+1}^3-x_k^3=3x_k^2d_k+3x_k d_k^2+d_k^3.
$$
第一项至少为 $1/2$，其余两项非负。用 $d_k$ 的上界和 $x_k\ge1$，三项分别至多为 $3/2$、$3/4$ 和 $1/8$。求和得到
$$
1+\frac{k}{2}\le x_k^3\le 1+\frac{19k}{8}.
$$
又因为 $2x_k\le\sqrt{1+x_k^2}+x_k\le3x_k$，所以
$$
\frac{1}{3(1+19k/8)^{1/3}}\le f(x_k)\le
\frac{1}{2(1+k/2)^{1/3}}.
$$
对 $k\ge1$，这给出题设的双边界，例如可取 $a=2/9$、$b=2^{1/3}/2$。特别地，$k(f(x_k)-\inf_C f)\ge a k^{2/3}$ 趋于无穷，故误差不是 $O(1/k)$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** 对给定的 $N\ge 1$，取
$$
f_N(s,t)=\frac{s}{2N}+\frac12t^2,\qquad (s,t)\in\mathbb R^2.
$$
它是仿射项与凸平方项的和，故凸且可微。梯度是 $(1/(2N),t)$，两点的梯度差范数等于纵坐标差的绝对值，不超过两点的距离，故 $f_N$ 是 $1$ 光滑的。在 $C$ 上，横坐标项在 $s=0$ 处取到最小值，纵坐标项在 $t=0$ 处取到最小值。因此 $x_*=(0,0)$，$f_N(x_*)=0$，且 $\|x_0-x_*\|=1$。

在 $\eta=1$ 时，试走一步把横坐标减去 $1/(2N)$，把纵坐标变为零。从 $x_0=(1,0)$ 开始，前 $N$ 步的这些试走点都可行：归纳地，对 $0\le k\le N$，$x_k=(1-k/(2N),0)$。于是
$$
f_N(x_N)-f_N(x_*)=\frac{1}{4N}.
$$
如果对所有这些问题都有同一个误差上界 $b_k=o(1/k)$，那么对每个 $N$ 用相应的 $f_N$，就会得到 $N b_N\ge 1/4$，与 $N b_N\to 0$ 矛盾。这里随 $N$ 改变的是问题实例；这个结论不排除某个固定实例收敛得更快。

</div>
