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

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 写 $S_\tau(z)=\operatorname{sign}(z)\max(|z|-\tau,0)$，由近端问题按坐标分开，
$$
(T_\eta(y))_i=S_{\eta\lambda}\bigl((1-\eta a_i)y_i+\eta a_i b_i\bigr).
$$
最优性条件是 $0\in a_i(x_i-b_i)+\lambda\partial|x_i|$，分别检查正、零、负三种情形，得 $(x_*)_i=S_{\lambda/a_i}(b_i)$。当 $a_i=\max_j a_j$ 且 $\eta=1/a_i$，更新不再依赖 $y_i$，直接等于 $S_{\lambda/a_i}(b_i)$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 可以。梯度在整个空间定义，而指标函数的近端在所有输入上都是到 $C$ 的投影，故 $p=P_C(y-\eta\nabla f(y))\in C$。比较点 $x$ 必须在 $C$，使 $F(x)$ 有限。若 $y\notin C$，用 $x=y$ 会令 $F(x)=+\infty$，不满足引理的比较条件；不能把这种式子当成可行迭代的下降证据。加速法会用另一个已知可行的比较点。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 将 $F(x_j)-F(x_{j+1})\ge (\eta/2)\|G_\eta(x_j)\|^2$ 从 $j=0$ 加到 $k-1$，得
$$
\frac\eta2\sum_{j=0}^{k-1}\|G_\eta(x_j)\|^2\le F(x_0)-F(x_k)\le F(x_0)-F_* .
$$
最小平方范数不超过平均值，开平方得到要求。若最小值在 $j$ 达到，则 $x_{j+1}=T_\eta(x_j)$ 有一个次梯度，范数至多是右端乘 $1+\eta L\le2$，由命题 11.2 直接构造。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 此时 $T_\eta(y)$ 是 $p\mapsto\mu p^2/2+(p-y)^2/(2\eta)$ 的极小点，正规条件给 $p=(1+\eta\mu)^{-1}y$。最优点为零，距离恰按 $(1+\eta\mu)^{-1}$ 倍收缩（非零输入时）。推论 11.5 保证的是 $(1+\eta\mu)^{-1/2}$ 倍，较接近 $1$，所以对本例保守，也并不与真实收缩矛盾。常梯度零确实满足任意正的 Lipschitz 上界。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 引理的推导只需要 $\eta>0$ 才能定义近端问题；令 $x=y$ 时，即使 $1/\eta-L<0$，两项合并后仍得到
$$
F(T_\eta(y))-F(y)\le -(1/\eta-L/2)\|T_\eta(y)-y\|^2
$$
（$F(y)$ 必须有限）。在 $0<\eta<2/L$ 时系数为正，非固定点严格下降。取 $f(x)=Lx^2/2,g=0$，步长 $2/L$ 时 $T_\eta(x)=x-2x=-x$。非零初值在两点间来回运动，函数值不变，迭代点不收敛。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** $t_2=(1+\sqrt5)/2$，且 $t_3=(1+\sqrt{1+4t_2^2})/2=(1+\sqrt{7+2\sqrt5})/2$。算法令 $y_1=x_0$、$y_2=x_1$（因 $t_1-1=0$），故 $x_1=T_\eta(x_0),x_2=T_\eta(x_1)$。第三步 $y_3=x_2+\frac{t_2-1}{t_3}(x_2-x_1)$，若差向量为非零，则试探点与普通法不同（两个近端输出未必不同）。若 $x_2=x_1$，惯性项为零，第三步与普通法相同，且 $x_1$ 已是近端固定点，因此之后也不会变化。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 设 $t_k=(k+1)/2$，仍有 $t_1=1$。外推定义足以保证 $t_k y_k-(t_k-1)x_{k-1}=z_{k-1}$，与具体的 $t_k$ 递推无关。对 $k\ge2$，
$$
t_k^2-t_k=(k^2-1)/4\le k^2/4=t_{k-1}^2.
$$
因 $\delta_{k-1}\ge0$，定理 12.1 证明中上一轮的目标权重可以改用这个更大的上界，势函数同样不增。首步的权重 $t_1^2-t_1=0$ 仍消去初始误差项，所以 $2\eta t_k^2\delta_k\le\|x_0-x_*\|^2$，代入 $t_k=(k+1)/2$ 得所述界。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 对可行点 $x_k$ 做一次普通近端步，从定理 11.4 证明中的下降式得
$$
\frac\eta2\|G_\eta(x_k)\|^2\le F(x_k)-F(T_\eta(x_k))\le F(x_k)-F_*.
$$
用定理 12.1 代入右边，再开平方得到给定的残差界。它说的是在可行输出 $x_k$ 上额外评估的残差。标准加速法在 $y_k$ 处评估，$y_k$ 甚至可能不在有效域内，不能把上述下降式直接改用 $y_k$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 命题 12.3 要求 $m+1\ge\sqrt{8/(\eta\mu)}=\sqrt{128}$。最小的整数 $m+1$ 为 $12$，故 $m=11$。段末误差按至多 $2^{-r}$ 控制；因 $1/256=2^{-8}$，跑八段足够，步数为 $8\cdot11=88$。这是按逐段减半的保证计算的步数，不排除实际提前达到更小误差。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 设 $\beta_2=(t_2-1)/t_3>0,\ \beta_3=(t_3-1)/t_4>0$，取 $f(x)=(1-q)x^2/2$，则 $g=0,\eta=1$ 时 $T_\eta(y)=qy$，且 $L=1$ 是合法的光滑上界。由初值可得 $x_1=q,x_2=q^2$，所以
$$
x_3=q\bigl(q^2+\beta_2(q^2-q)\bigr)
=q^2\bigl((1+\beta_2)q-\beta_2\bigr).
$$
令 $q=\beta_2/(1+\beta_2)\in(0,1)$，就有 $x_3=0$。但是 $x_4=q(0+\beta_3(0-q^2))=-\beta_3q^3\ne0$。故 $F(x_4)>F(x_3)=0$，加速迭代的函数值不单调，势函数的单调性并未对此作出承诺。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** $(0,1/2)$ 严格满足两条不等式。取候选 $(1,0)$，两条约束都取等，梯度为 $(-1,-1)$；取 $g_1=x+y-1,\ g_2=-y$，向量方程是 $-1+\lambda_1=0$、$-1+\lambda_1-\lambda_2=0$。故 $\lambda_1=1,\lambda_2=0$，满足全部 KKT 条件。由严格凸性原最优点唯一，且第二条紧约束没有正乘子。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** $x_*=\min(2,b)$，因为无约束极小在 $2$，而目标在 $x<2$ 上严格下降。若 $b<2$，则 $v(b)=(2-b)^2/2$，驻点条件给 $\lambda_*=2-b$；若 $b\ge2$，则 $v(b)=0,\lambda_*=0$。在 $b=2$，左右导数都为零，故对全部 $b$ 都有 $v'(b)=-\lambda_*$。放宽上限不能提高最优值。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 原可行点仍仅有 $x=0$，故原最优值为一。$\lambda>0$ 时，$2x+1+\lambda x^2=\lambda(x+1/\lambda)^2+1-1/\lambda$，对偶值为 $1-1/\lambda$；$\lambda=0$ 时无下界。因此对偶上确界是一，但不取到。原点处 $\nabla(x^2)=0$ 而目标导数为 $2$，所以无论有限 $\lambda$ 多大，都不能满足驻点式。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 代 $y=2-x$ 后，目标导数为 $2x-4$，在 $x\le1/2$ 上严格为负，最优点为 $(1/2,3/2)$，值 $[(5/2)^2+(1/2)^2]/2=13/4$。写 $\eta(x+y-2)+\lambda(x-1/2)$，驻点式为 $-5/2+\eta+\lambda=0$ 与 $1/2+\eta=0$，解为 $\eta=-1/2,\lambda=3$。不等式取等，且点 $(0,2)$ 严格可行，和定理相符。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 对新可行 $x$，$f(x)+\langle\lambda_*,u\rangle\ge f(x)+\langle\lambda_*,g(x)\rangle\ge p_*$，对 $x$ 取下确界即得。例中原点最优，乘子为一，原最优值为一。扰动后约束为 $x\ge-u$，因此实际值为 $e^{-u}$，凸性切线不等式 $e^{-u}\ge1-u$ 正好给出证书的下界。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 由 $x_*=b$、$x_*-a+y_*=0$ 得 $y_*=a-b$。原一阶式给 $x^{k+1}=(a+\rho b-y^k)/(1+\rho)$，故 $r^{k+1}=(y_*-y^k)/(1+\rho)$。代入乘子更新后，$y^{k+1}-y_*=(y^k-y_*)/(1+\rho)$。因此第 $j$ 个残差为 $(y_*-y^0)/(1+\rho)^j$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 乘子每次只沿 $(1,2)$ 移动，因为两个残差总是 $(x-1,2(x-1))$；所以 $2y_1^k-y_2^k=0$ 保持不变。$x_*=1$ 的驻点式为 $-2+y_1+2y_2=0$。与不变量联立得到极限 $(2/5,4/5)$。这里 $S=(1,2)^\top(1,2)$，其唯一正特征值为 $5$，故该方向确以因子 $(1+5\rho)^{-1}$ 收缩；零方向由初值固定。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** $Q=\operatorname{diag}(2,5)$，$S=1/2+1/5=7/10$。因此 $(1+2S)y^1=-4$，有 $y^1=-5/3$，$x^1=-Q^{-1}A^\top y^1=(5/6,1/3)$。此时残差为 $-5/6$，也核对了 $y^1=2r^1$。原最优点要求 $Sy_*=-2$，所以 $y_*=-20/7$、$x_*=(10/7,4/7)$，乘子的缩差因子是 $(1+2S)^{-1}=5/12$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 对两个近端输入 $u,v$ 及相应输出 $P(u),P(v)$，一阶条件写成 $u-P(u)=\rho\nabla\Theta(P(u))$。两式作差，再和 $P(u)-P(v)$ 点乘，由凸梯度单调性得
$\|P(u)-P(v)\|^2\le\langle u-v,P(u)-P(v)\rangle$。故 $P$ 非扩张。取相邻输入 $y^j,y^{j-1}$，得到 $\|y^{j+1}-y^j\|\le\|y^j-y^{j-1}\|$。除以 $\rho$，即残差范数非增，(14.2) 的最小值在 $j=K$ 取得。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 只最小化 $\tfrac12(x-1)^2+\rho x^2/2$ 时，唯一极小点是 $x=1/(1+\rho)$，固定有限 $\rho$ 不可行，多次求解也一直如此。增广迭代从 $y^0=0$ 出发时，目标乘子是 $y_*=1$；按第 14.1 题的公式，残差即 $x^j=(1+\rho)^{-j}\to0$，所以固定 $\rho$ 也得到正确的可行极限。区别在于是否把残差累进乘子，并非是否使用了同一个平方项。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 所有候选都满足 $\int_0^1u'=b-a$。Jensen 给 $\int_0^1|u'|^p/p\ge |b-a|^p/p$，而 $u(x)=a+(b-a)x$ 的常斜率可以使它取等。$|s|^p$ 在 $p>1$ 时严格凸，因此取等迫使 $u'$ 几乎处处为常数；结合左端点，只有这条仿射曲线。这里已有显示候选，不需要抽取极小序列。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 记 $c=b-a-\int_0^1 g(x)\,dx$。所有 $r=u'-g$ 的平均值都是 $c$，所以 $\int r^2\ge c^2$，且差恰等于 $\int(r-c)^2$。因此唯一最优为 $u'(x)=g(x)+c$，即 $u(x)=a+\int_0^x g(t)\,dt+cx$，极小值为 $c^2/2$。可以完整照抄 $g$ 的零平均部分；只能把整体平均替换为端点规定的 $b-a$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 方程为 $w''=\kappa^2w$，由 $w(0)=0,w(1)=1$ 得 $w(x)=\sinh(\kappa x)/\sinh\kappa$。对任意合法曲线，写 $u=w+h$，其中 $h$ 两端为零。分部积分给
$$
\int_0^1(w'h'+\kappa^2wh)\,dx
=\int_0^1(-w''+\kappa^2w)h\,dx=0 .
$$
因此 $E(u)-E(w)=\tfrac12\int_0^1((h')^2+\kappa^2h^2)\,dx$，非负且只在 $h=0$ 时为零。再由 $(ww')'=(w')^2+\kappa^2w^2$，极小值为 $\tfrac12 w(1)w'(1)=\tfrac{\kappa}{2}\coth\kappa$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 取 $u_j(x)=(1-j(1-x))_+$，在右端前长 $1/j$ 的小区间才从零爬到一。它有指定端点，$u_j'=j\mathbf1_{(1-1/j,1)}$，故 $\|u_j'\|_1=1$，但 $\|u_j\|_1=1/(2j)\to0$。零函数的绝对连续代表不具有右端点值一。若某个斜率子列弱趋于 $v$ 于 $L^1$，用支撑在 $[0,1-\delta]$ 的任意有界测试函数，其极限积分均为零，故 $v=0$ 几乎处处于该段。令 $\delta\downarrow0$ 得 $v=0$ 几乎处处；但常数测试函数 $1$ 给 $\int v=1$，矛盾。失效的两步分别是 (15.1) 不再给正的 Hölder 指数，以及有界的 $L^1$ 序列不必有弱收敛子列。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 令 $t=\|u'\|_p$，则
$$
\int_0^1 f(u')-\int_0^1hu\ge
ct^p-C-\|h\|_1(|a|+t).
$$
因 $p>1$，右端在 $t\to\infty$ 时趋向正无穷并有有限下界。仿射曲线给有限竞争能量，所以任何极小序列的斜率仍一致有界。用引理 15.1 抽取一致收敛的位置与弱收敛的斜率；线性势能的差由 $\|h\|_1\|u_j-u\|_\infty$ 控制并趋零，斜率部分由引理 15.2 取下极限。合法极限达到最小值。若 $f$ 严格凸，两条不同曲线的斜率在正测集上不同，平均会严格减少斜率能量，却保持线性势能为算术平均，故极小者唯一。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 对任意候选，由 $f\ge F$ 与 Jensen，
$$
\int_0^1 f(u')\ge \int_0^1 F(u')\ge F\!\left(\int_0^1u'\right)=F(d).
$$
若 $|d|\le1$，在前 $(1+d)/2$ 长度取斜率 $+1$，在后段取 $-1$，从零出发恰好抵达 $d$；每处斜率均在阱底，能量为 $0=F(d)$。若 $|d|>1$，直线 $u=dx$ 的能量为 $(d^2-1)^2=F(d)$。此时 $F$ 在 $d$ 的邻域严格凸，其在 $d$ 的切线只在 $d$ 处取等：若另有 $s$ 取等，凸性会迫使两点间整段仿射，与 $d$ 邻域的严格凸性冲突。达到下界必须使切线比较几乎处处取等，故 $u'=d$ 几乎处处，极小曲线唯一。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 每段的真实斜率能量为零。记每段长度为 $h=1/n$，该段的两半是 $u=s$ 和 $u=h-s$（$s$ 自段首起计），故每段的位置能量为 $2\int_0^{h/2}s^2\,ds=h^3/12$。总能量是 $nh^3/12=1/(12n^2)$。然而 $|u_n'|=1$ 几乎处处，$\|u_n'\|_4=1$，所以斜率不会强趋于零，即使曲线轮廓一致趋零。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 因 $f_\alpha(s)=\alpha^4 f(s/\alpha)$，把 (16.1) 同样缩放即可得凸包络 $F_\alpha(s)=0$（$|s|\le\alpha$）、$F_\alpha(s)=f_\alpha(s)$（$|s|\ge\alpha$）：缩放保持凸性和点态大小次序，故也保持最大性。取 $\theta=(1+s/\alpha)/2$，在段长 $L$ 的前 $\theta L$ 取斜率 $\alpha$，其余长处取 $-\alpha$。总增量为 $\alpha L(2\theta-1)=sL$，因此若从同一端点出发，终点也不变，且整段代价为零。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 左半段 $u'=2$，原密度和凸包络密度均为 $9$；右半段 $u'=0$，两密度分别为 $1$ 与 $0$。所以 $E(u)=5$、$\overline E(u)=9/2$。保持左半段不变，将右半段等分为 $n$ 段，各段从高度 $1$ 开始，前半以斜率 $+1$ 上升，后半以 $-1$ 返回 $1$。斜率仍一致有界，右半段逐段均值为零，故导数在 $L^4$ 弱趋于 $u'$；轮廓与 $u$ 的一致距离不超过 $1/(4n)$。恢复曲线的能量每个 $n$ 都等于 $9/2$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 因式分解给
$$
|f(s)-f(t)|=|s-t|\,|s+t|\,|s^2+t^2-2|
\le C|s-t|(1+|s|^3+|t|^3).
$$
Hölder 给积分误差上界 $C\|v_j-v\|_4(1+\|v_j\|_4^3+\|v\|_4^3)$，由强收敛趋零。如果一列恢复曲线的导数强趋于零，则原斜率能量必趋向 $\int_0^1 f(0)=1$；弛豫要求的是 $\int_0^1 F(0)=0$，二者矛盾。这里的微结构必须保留在弱而非强的梯度极限里。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 任意 $x_n\to x$ 都有 $x_n$ 有界，所以 $(x_n-n)^2-1\to+\infty$，最终 $G_n(x_n)=x_n^2\to x^2$。这同时给下界与取常值的恢复序列，故极限为 $G(x)=x^2$，最小值为零。另一方面，$G_n(n)=-1$，且两个候选式均不低于 $-1$，所以所有尺度的最小值为 $-1$。次水平集 $\bigcup_n\{G_n\le-1\}$ 包含所有正整数 $n$，不相对紧，故失败的假设是等度强制。逃向无穷的极小序列没有参与在有限点处取极限的两条不等式。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 若 $x_n\to x\ne0$，最终 $|x_n-1/n|\ge |x|/2$，所以 $H_n(x_n)\to+\infty$。在零点附近任意试探的下界是 $0$，取 $x_n=1/n$ 可精确达到 $0$。故 $\Gamma$ 极限只在 $x=0$ 取 $0$，其余为 $+\infty$；各尺度唯一极小点为 $1/n$。对 $M<0$ 次水平集为空；对 $M\ge0$，$H_n(x)\le M$ 蕴含 $|x|\le 1/n+\sqrt{M/n}\le1+\sqrt M$。共同闭包在实线上紧，证明等度强制。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 取连续 $\Psi(x)=-x^2$，则 $F_n+\Psi$ 恒为零，$\Gamma$ 极限也是零，却有整个实线作为零次水平集。对于不连续扰动反例，取上一题 $H_n$ 与 $\widetilde\Psi(0)=1$、$\widetilde\Psi(x)=0$（$x\ne0$）。在非零点的任何趋近序列上能量仍趋于 $+\infty$；在原点下界仍为零，恢复序列 $x_n=1/n$ 的能量又仍为零。所以 $\Gamma$ 极限仍是上一题的 $H$，但 $H+\widetilde\Psi$ 在原点取值 $1$。不连续时不能把沿恢复序列的扰动值替换为极限点的扰动值。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 若 $x_n\to x$ 于范数，$\langle x_n,e_n\rangle=\langle x,e_n\rangle+O(\|x_n-x\|)\to0$，所以 $F_n(x_n)=\|x_n\|^2+1-2\langle x_n,e_n\rangle\to\|x\|^2+1$。强拓扑下的两条条件成立，恢复序列可取 $x_n=x$。若 $x_n\rightharpoonup x$，因 $e_n\rightharpoonup0$，有 $x_n-e_n\rightharpoonup x$；弱下半连续性给 $\liminf\|x_n-e_n\|^2\ge\|x\|^2$。取 $x_n=x+e_n$ 得同一弱极限且能量恰为 $\|x\|^2$，所以弱序列版本的极限为 $\|x\|^2$。所有极小点 $e_n$ 都落在强拓扑的共同零次水平集，彼此距离 $\sqrt2$，没有范数收敛子列；故强等度强制失败，各尺度最小值零而强 $\Gamma$ 极限最小值为一。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** $|x|\ge2$ 时 $(x^2-1)^2\ge x^4/4$，所以 $G_n(x)\ge x^4/4-|x|$，其右端趋于 $+\infty$，给共同次水平集有界；在 $|x|\le2$ 的区间还有共同实数下界 $-2$。对每个 $x_n\to x$，$(x_n^2-1)^2+x_n/n\to (x^2-1)^2$，给出下界和取常值的恢复序列。极限的两个极小点为 $\pm1$。按定理 17.4，$\inf G_n\to0$；两条常值序列 $x_n=1$、$z_n=-1$ 各给能量 $\pm1/n$，相对 $\inf G_n$ 的差都趋零，却趋于两个不同极小点。这不冲突：定理不要求不同的近似极小序列选择同一个点，除非极限极小点唯一。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 因为整个区间包含 $n$ 个完整周期，$\int b_n=(1+1/4)/2=5/8$。由命题 18.3，通量为 $8/5$，两层斜率分别为 $8/5$ 和 $2/5$；每个周期增量恰为 $1/n$。极小能量等于 $8/5$。直接代入斜率恒为一的仿射输入得到 $\int a_n=(1+4)/2=5/2$，它没有允许斜率向低导热层集中，故结果偏高。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 用 Cauchy–Schwarz 得 $1=(\int_0^1\sqrt a\sqrt{1/a})^2\le(\int_0^1 a)(\int_0^1 1/a)$。所以 $a_{\rm h}\le\bar a$。等号当且仅当两因子成比例，等价于 $a$ 几乎处处为同一个正常数。设两种材料的导热系数分别为 $a_1,a_2>0$，则
$$
a_{\rm h}=\big(\theta/a_1+(1-\theta)/a_2\big)^{-1}.
$$
固定的是总温差以及稳态中任意截面的同一通量；局部斜率可以不同，而且必须按导热系数的倒数分配，才能同时满足这两个限制。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** $\varepsilon_n Q(x/\varepsilon_n)$ 的弱导数恰为 $q(x/\varepsilon_n)-\bar q$。两者有一维绝对连续代表，所以分部积分给
$$
\int_0^1 g(x)(q(x/\varepsilon_n)-\bar q)\,dx
=\varepsilon_n[g(x)Q(x/\varepsilon_n)]_{0}^{1}
-\varepsilon_n\int_0^1 g'(x)Q(x/\varepsilon_n)\,dx .
$$
故可取 $C=\|Q\|_\infty(|g(0)|+|g(1)|+\|g'\|_1)$。由于这里保留了端点项，不必假设正好铺完整数个周期。若正好铺完且使用从零起积分的 $Q$，端点项还会消失，但并非得到 $O(\varepsilon_n)$ 的必要条件。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 每个周期开始与结束时，$u_n$ 都与 $x$ 重合。在半个周期内差的斜率为 $3/5$，后半为 $-3/5$，所以 $\|u_n-x\|_\infty=3/(10n)\to0$。导数总是 $a_{\rm h}b_n$ 且在整周期的平均为一；引理 18.1 对任意 $L^2$ 测试也成立，因为有限区间上 $L^2\subset L^1$，故导数弱趋于一。不过导数与一的差始终有绝对值 $3/5$（层间点可忽略），所以 $\|u_n'-1\|_2=3/5$。宏观曲线收敛与微观斜率抖动并不矛盾。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 有效能量为 $a_{\rm h}\int|u'|^2-2f_0\int u$，零端值下的驻点满足 $-a_{\rm h}u''=f_0$，解为 $u_*(x)=f_0 x(1-x)/(2a_{\rm h})$。按驻点方程将 $u=u_*+v$ 展开，交叉项相消，能量差仅为 $a_{\rm h}\int|v'|^2$，故极小点唯一。用 $u_*$ 测试方程得到 $a_{\rm h}\int|u_*'|^2=f_0\int u_*$，最小能量是 $-f_0\int u_*=-f_0^2/(12a_{\rm h})$。由定理 18.2 和定理 17.4，有限尺度的最小能量趋于此值，任意误差趋零的近似极小曲线都在 $L^2$ 中趋于 $u_*$；未由此断言其导数强收敛。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1。** 记最小特征值为 $h_1$。若 $h_1>0$，目标为正定齐次二次式，只在 $x=0$ 取最小值零。若 $h_1=0$，目标半正定，恰在 $\ker H$ 上取零，因此全体最小点为 $\{x\in\ker H:\|x\|\le\Delta\}$。若 $h_1<0$，任意可行点有
$$
q(x)\ge \tfrac{h_1}{2}\|x\|^2\ge\tfrac{h_1}{2}\Delta^2 .
$$
第一个等号要求 $x$ 在最低特征空间，第二个要求在球面。该特征空间非零，故最小值确为 $h_1\Delta^2/2$，条件同时给出了全部最小点。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2。** $H+2I=\operatorname{diag}(4,10)$ 正定，解 $(H+2I)x=-g$ 得 $x=(1/2,4/5)^{\mathsf T}$。它的范数平方为 $1/4+16/25=89/100$，与 $\Delta^2$ 一致，故三个证书条件均成立；正定性还给唯一性。无约束最小点是 $-H^{-1}g=(1,1)^{\mathsf T}$，范数为 $\sqrt2>\Delta$，越过球面，不能当作可行答案。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3。** 对 $x=(0,1)$，梯度为 $(0,-1)$，故 $\lambda=1$ 满足驻点式且非负，也有 $\|x\|=1$。但移位矩阵为 $\operatorname{diag}(-1,2)$，不是半正定。实际取 $y=(\sqrt3/2,1/2)$，范数一，且 $q(y)=-13/8<-3/2=q(x)$。另取 $\lambda=2$，移位矩阵变成 $\operatorname{diag}(0,3)$，驻点式要求第二坐标为 $2/3$；因乘子为正，第一坐标必须为 $\pm\sqrt5/3$ 才在球面。两点均满足证书。由推论 19.2，任一最小点只能沿第一坐标方向改变且仍在球面，所以这两点已是全部。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4。** $\lambda=0$ 的移位仍有负特征值，故 $D(0)=-\infty$。在 $\lambda=1$，移位矩阵为 $\operatorname{diag}(0,3)$，$g$ 在其像中；式（19.5）给 $D(1)=-\tfrac12(4/3)-1/2=-7/6$。在 $\lambda=2$，移位矩阵为 $\operatorname{diag}(1,4)$，给 $D(2)=-\tfrac12(4/4)-1=-3/2$。取 $x=(\sqrt5/3,2/3)$，在原球面，且解 $\operatorname{diag}(0,3)x=-g$，因此在 $\lambda=1$ 具备全证书。它的目标值就是 $-7/6$，所以这一下界真正取等；$-3/2$ 虽有效却偏低。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5。** 目标为 $q(x)=\frac32(x_2-1)^2-\frac32$，没有 $x_1$ 项。两种半径下都可取 $\lambda=0$，移位矩阵仍是 $\operatorname{diag}(0,3)$。要取最小值必须 $x_2=1$。在 $\Delta=2$，可取全部 $(t,1)$，$|t|\le\sqrt3$；在 $\Delta=1$，可行性把 $t$ 钉为零。后一情形的仿射解线与球只有一个交点，即使矩阵有一维核，球约束仍使最优点唯一。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1。** $\ell=2$，通常分支 $x(\lambda)=(0,1/(3+\lambda))$，左极限 $L=1/5$。当 $\Delta=1/10$，$L>\Delta$，求根得 $\lambda=7$、唯一解 $(0,1/10)$。当 $\Delta=1/5$，乘子取端点二，$x_0=(0,1/5)$ 已在球面，零空间中不能再补任何非零向量，所以这是唯一解。$\Delta=1/2$ 时仍取乘子二，此时必须沿第一坐标补长 $\sqrt{1/4-1/25}=\sqrt{21}/10$，全部最优点为 $(\pm\sqrt{21}/10,1/5)$。同一份矩阵与线性项只因给定半径变化就出现了三类行为。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2。** $\ell=1$，移位为 $\operatorname{diag}(0,0,4)$，最短解 $x_0=(0,0,1/2)$，零空间是前两坐标张成的平面。需补的长度为 $\sqrt{1-1/4}=\sqrt3/2$，故全部解为
$$
\{(a,b,1/2):a^2+b^2=3/4\}.
$$
这是平移后的圆而非一对点，因为最低特征值的重数是二。用端点对偶值公式得最小值 $-\tfrac12(4/4)-1/2=-1$。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3。** $\ell=1$。若 $\gamma\ne0$，$g$ 在移位矩阵的核上有非零分量，故左极限无穷，存在唯一常规根 $\lambda_\gamma>1$，相应解
$$
x_\gamma=\left(-\frac{\gamma}{\lambda_\gamma-1},
\ \frac{3}{2(\lambda_\gamma+2)}\right),\qquad \|x_\gamma\|=1 .
$$
固定任意 $\eta>0$，在乘子 $1+\eta$ 处，步长当 $\gamma\to0$ 时趋于 $3/[2(3+\eta)]<1$，故对于充分小的非零 $\gamma$，根在 $(1,1+\eta)$。于是 $\lambda_\gamma\to1$，第二坐标趋 $1/2$，第一坐标绝对值趋 $\sqrt3/2$。第一坐标符号与 $\gamma$ 相反，故两侧极限分别为 $(-\sqrt3/2,1/2)$ 与 $(\sqrt3/2,1/2)$。由第一坐标公式还有 $\lambda_\gamma-1=|\gamma|/|x_{\gamma,1}|\sim2|\gamma|/\sqrt3$。这两个极限正是 $\gamma=0$ 硬情形的两个解，微小的线性扰动选择了其中一个。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4。** 无约束最小点是 $x=2$。当 $0<\Delta<2$，最优点取 $x=\Delta$，驻点式给 $\lambda=6/\Delta-3>0$，值为 $v(\Delta)=-6\Delta+3\Delta^2/2$。当 $\Delta\ge2$，仍能用 $x=2$ 和 $\lambda=0$，最优值固定为 $-6$。直接微分，在第一段有 $v'=-6+3\Delta=-(6/\Delta-3)\Delta$，在第二段为零，满足式（20.5）；第一段导数在 $\Delta\uparrow2$ 时也趋零，故一阶导数接上。第一段的乘子导数为 $-6/\Delta^2$，代入式（20.5）的第一式，因 $3+\lambda=6/\Delta$，得 $-\Delta/(36/(6/\Delta)^3)=-6/\Delta^2$，同样吻合。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5。** $\ell=4$。若 $g=(1,0)$，核投影非零，$\phi(\lambda)=1/(\lambda-4)$，求根得 $\lambda=7$、$x=(-1/3,0)$。式（20.2）所给的上端 $4+1/(1/3)=7$ 恰好就是根。若 $g=(0,1)$，核投影变成零，左极限 $\phi(4+)=1/6<1/3$，且 $\phi$ 往右递减，因此根不在 $(4,7]$，甚至不存在常规根。应取端点乘子四，最短解为 $(0,-1/6)$，再沿第一特征方向补长 $\sqrt{1/9-1/36}=\sqrt3/6$，得两解 $(\pm\sqrt3/6,-1/6)$。相同的 $\|g\|$ 保证相同的右端估计，却不保证左端高于目标半径。

</div>


## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1** 方程为 $(3+|p|)p=6$，所以 $p>0$ 且 $p^2+3p-6=0$。唯一解是 $p=(\sqrt{33}-3)/2$，移位量 $\lambda=p$。矩阵 $3+\lambda>0$，证书成立。利用 $6=3p+p^2$ 可直接化简最优值为 $-3p^2/2-2p^3/3$；这也等于把该根代回原模型所得的值。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2** $\ell=2$，端点矩阵为 $\operatorname{diag}(0,0,3)$，最短解 $p_0=(0,0,1)$。所需步长是 $\ell/\sigma=2$，故 (21.5) 给 $p=(u,v,1)$、$u^2+v^2=3$。它不是两个离散点，因为最低特征空间是二维。代入模型，线性项是 $-3$，二次项是 $(-2\cdot3+1)/2=-5/2$，三次项为 $8/3$，总值 $-17/6$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3** 对 $p>0$，导数为 $1/2-2p+p^2$，取较大根 $p_+=1+1/\sqrt2$，二阶导数 $-2+2p_+>0$。但是移位量 $\lambda=p_+<2$，移位矩阵 $-2+\lambda<0$，故不是全局极小点。对 $p<0$，导数变为 $1/2-2p-p^2$，其负根为 $p_-=-1-\sqrt{3/2}$。此时 $\lambda=|p_-|>2$，方程与正定性均成立，故它是唯一的全局极小点。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4** 普通根时移位矩阵正定，$y\ne p$ 在 (21.3) 的第一项已给严格正差。谱端点由 (21.5)，若补量为零则只能取 $w=0$；若补量严格为正且核非零，任一补量都有不同的反号伙伴，故不唯一。在补量为零的奇异情形，第一项允许 $y-p\in W$，但 $p=p_0\perp W$，沿任意非零核向量去到 $y$ 会使 $\|y\|>\|p\|$，于是 (21.3) 的第二项严格为正。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5** $g=0$ 且 $\ell>0$ 时，证书要求在最低特征空间内取任一长度 $\ell/\sigma$ 的向量。因此
$$
 v(\sigma)=-\tfrac{\ell}{2}(\ell/\sigma)^2
            +\tfrac{\sigma}{3}(\ell/\sigma)^3
           =-\frac{\ell^3}{6\sigma^2},\qquad
 v'(\sigma)=\frac{\ell^3}{3\sigma^3}=\frac{r(\sigma)^3}{3}.
$$
若 $H\succeq0$，二次与三次项都非负，三次项只在零点消失。唯一极小点为零，$v(\sigma)=0$、$r(\sigma)=0$，公式依然成立。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1** 对 $t\ne0$ 有 $f''(t)=L|t|$，连续延拓到零的值为零，也等于直接从 $f'$ 得到的二阶导数。因为 $\bigl||t|-|s|\bigr|\le |t-s|$ 且取 $s=0$ 时取等，Lipschitz 常数恰为 $L$。在零点梯度、Hessian 都是零，真实增量正是 $L|p|^3/6$；与 $\sigma|p|^3/3$ 比较，条件正好是 $\sigma\ge L/2$。这给的是统一上包络条件的锐性，不是在宣称更小的系数对每个函数都失败。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2** 此时 $g=\mu x>0$、$H=\mu>0$，所以移位方程令步为负，$p=-r$。证书等价于 $\mu r+\sigma r^2=\mu x$，正根唯一。故 $0<r<x$，且 $x_+=x-r=(\sigma/\mu)r^2\le(\sigma/\mu)x^2$。从任意正的 $x$ 开始新点都更小且仍为正，所以序列单调趋于某个非负极限；取步长方程的极限，因 $r=x-x_+\to0$，该极限只能为零。又 $x=r+(\sigma/\mu)r^2$ 给 $r/x\to1$，于是 $x_+/x^2\to\sigma/\mu$，近零处确为二次收敛。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3** 起点梯度为零、二阶导数为 $-1$，所以最优步为 $p=\pm1/\sigma$。在从零到这些步端点的线段上，$|x|\le 1/\sigma\le1$，而 $f''(x)=3x^2-1$ 在 $[-1,1]$ 上的 Lipschitz 常数为 $6$。因此这一步允许用相同 Taylor 估计，$\sigma\ge L/2$。直接计算
$$
 f(0)-f(p)=\frac{1}{2\sigma^2}-\frac{1}{4\sigma^4}
           \ge \frac{1}{6\sigma^2}=\frac{\sigma}{6}|p|^3
$$
对 $\sigma\ge3$ 成立。另有 $|f'(p)|=|p|(1-p^2)\le1/\sigma\le(\sigma+3)|p|^2$，且 $f''(p)=-1+3/\sigma^2\ge-1-6/\sigma=-(\sigma+6)|p|$，三项均核对了。全空间的 Hessian 并不 Lipschitz，所以不能用这个局部估计直接声称适用于全空间迭代的统一常数。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4** 梯度界为 $2r^2$，要求 $r\le1/(2\sqrt2)$；曲率界为 $-3r$，要求 $r\le1/6$。因此同时达到两条的阈值是 $\rho=1/6$。代入 (22.4) 得 $N\ge6(1/6)/(1\cdot(1/6)^3)=216$。查的是某个同一新点对应的最小步长，并非分别找梯度最小和曲率最好的两个不相同的点。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5** $c=\sigma/6-\sigma/24-\sigma/24=\sigma/12>0$，所以模型残差与少量未消掉的负曲率一共只用掉原下降预算的一半。取一维 $g=0,H=-1$，$p=0$ 时模型梯度残差为零，但 $r=0$ 会把第二条变成 $-1\ge0$，不成立。只按梯度残差停，就在一个负曲率的驻点错误宣布「再也没有下降方向」；实际上 $p=\pm1/\sigma$ 在模型中都给严格下降。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** 平移变量配方：
$$
 a\cdot y+b+\frac{\|y-x\|^2}{2\lambda}
 =a\cdot x+b-\frac{\lambda\|a\|^2}{2}
       +\frac{\|y-(x-\lambda a)\|^2}{2\lambda}.
$$
因此近端点为 $x-\lambda a$，包络为 $a\cdot x+b-\lambda\|a\|^2/2$。近端目标的超额恰好等于 (23.2) 的右侧平方项，故对每个测试点都是等号。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** 指标函数始终非负，所以每个弱收敛序列都满足零函数的下界。对于任意固定 $x\in\ell^2$，取
$$
              y_n=x-\langle x,e_n\rangle e_n\in C_n.
$$
有 $F_n(y_n)=0$，并且 $\|y_n-x\|=|\langle x,e_n\rangle|\to0$。这给出强恢复。由正交投影的勾股分解，距 $x$ 最近的 $C_n$ 中点就是 $y_n$；任何 $\lambda>0$ 的近端点都等于它，直接得到强收敛到 $x$，即零函数的近端点。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** 若 $x_n\to x$ 强，则
$$
   |\langle e_n,x_n\rangle|
       \le \|x_n-x\|+|\langle e_n,x\rangle|\longrightarrow0.
$$
所以强下界和取 $x_n=x$ 的强恢复均指向零。任何 Mosco 极限的弱下界应用于常数列会给 $F(x)\le0$；任意强恢复列的值仍趋于零，又给 $F(x)\ge0$。可是一旦取 $x_n=-e_n\rightharpoonup0$，却有 $F_n(x_n)=-1$，违反这个唯一候选极限的弱下界。由 23.1，近端点 $x-\lambda e_n$ 距目标 $x$ 恒为 $\lambda$，包络 $\langle e_n,x\rangle-\lambda/2$ 趋于 $-\lambda/2$ 而非零。两种响应都能诊断缺失的弱下界。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 若 $x_n\rightharpoonup x$，每个固定坐标均收敛。对任意正整数 $k$，
$$
 \liminf_n F_n(x_n)
       \ge \frac12\sum_{j=1}^k a_j|x_j|^2.
$$
令 $k\to\infty$ 得弱下界。若 $F(x)<\infty$，记 $x^{[k]}$ 为只取前 $k$ 坐标的截断；选严格递增的阈值 $N_k$，使 $n\ge N_k$ 就有 $|F_n(x^{[k]})-F(x^{[k]})|\le 1/k$。当 $N_k\le n<N_{k+1}$ 时取 $x^{[k]}$，所得序列在 $\ell^2$ 强收敛，同时能量趋于 $F(x)$。无限值时无需控制恢复的上界。

各坐标的唯一最优点为 $y_{n,j}=x_j/(1+\lambda a_{n,j})$。它确实是整体候选：$|y_{n,j}|\le |x_j|$，而 $a/(1+\lambda a)^2\le 1/(4\lambda)$ 保证该点能量有限。逐项求和坐标最小值不等式便得全局最优；用 $a_j$ 替换 $a_{n,j}$ 得极限近端点。坐标逐点收敛和平方可和支配也直接验证了强收敛。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** 在中间插入固定输入处的 $J_\lambda^{F_n}x$。由非扩张性，
$$
 \|J_\lambda^{F_n}x_n-J_\lambda^Fx\|
   \le \|x_n-x\|+\|J_\lambda^{F_n}x-J_\lambda^Fx\|.
$$
第一项由输入强收敛趋于零；第二项是 (23.4) 的固定输入结论。并不需要 $F_n$ 可微。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 配方或对近端目标求梯度得
$$
 J_\lambda^F x=\frac{x}{1+\alpha\lambda},\qquad
 e_\lambda F(x)=\frac{\alpha\|x\|^2}{2(1+\alpha\lambda)}.
$$
关于 $x$ 的梯度为 $\alpha x/(1+\alpha\lambda)=(x-J_\lambda^Fx)/\lambda$，关于 $\lambda$ 的导数为 $-\alpha^2\|x\|^2/(2(1+\alpha\lambda)^2)$，是同一残差向量的负半平方范数。两个导数分别核对了 (24.1) 与 (24.2)。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 加法常数不影响极小点，所以任意输入、任意正参数的近端映射保持原样。极小值则平移，$e_\lambda F_n(x)=e_\lambda F(x)+(-1)^n$，任何固定参数、任何固定输入处都没有极限。若存在某个真下半连续凸的 Mosco 极限，定理 24.3 的必要方向会保证这些有限包络值收敛，矛盾。失败与所提名的极限函数无关。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 指标函数的近端点是 $P_{C_n}x$，包络是 $\|x-P_{C_n}x\|^2/(2\lambda)$。因此任取一个正尺度及一个输入，投影的强收敛便同时给定理要求的近端映射收敛和高度归一化。所得 Mosco 条件为：(i) 每个沿指标趋于无穷的子列 $x_{n_k}\in C_{n_k}$ 若弱趋于 $x$，则 $x\in C$；(ii) 对每个 $x\in C$，存在 $x_n\in C_n$ 强趋于它。第一个条件保证指标在有有限下极限时不会在集合外取有限极限；反向可用同一个弱极限补齐漏掉的索引再应用弱下界。第二个条件就是在集合内取到有限恢复值；原恢复序列须最终在集合内，有限前缀可任选 $C_n$ 中的点。集合外没有额外恢复要求。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 固定 $\lambda$，所有 $J_\lambda^{F_n}$ 及极限映射都为 $1$-Lipschitz；再由逐点强收敛可用任意紧集的有限 $\delta$-网控制其余点，误差不超过网点误差加 $2\delta$。对包络，记梯度为 $u_n$。任选固定输入 $x_0$，$u_n(x_0)$ 强收敛，所以范数统一有界。若一个球半径 $R$、中心 $x_0$，则球内 $\|u_n(x)\|\le \sup_n\|u_n(x_0)\|+R/\lambda$，极限梯度也满足同样的界。沿球内线段积分，得到全体包络和极限共同的 Lipschitz 常数 $L$。对容纳紧集的球作同样的有限网估计，网外误差最多增加 $2L\delta$；网点处的包络值逐点收敛，最后令 $\delta$ 降为零。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 固定 $x$ 并记 $u_n=(x-J_\lambda^{F_n}x)/\lambda$。上一章的固定尺度强收敛使 $\sup_n\|u_n\|$ 有限。由 $(x-J_\lambda^{F_n}x)/\lambda\in\partial F_n(J_\lambda^{F_n}x)$，
$$
 J_\lambda^{F_n}x
   =J_{\lambda_n}^{F_n}\bigl(x+(\lambda_n-\lambda)u_n\bigr).
$$
非扩张性给出
$$
 \|J_{\lambda_n}^{F_n}x_n-J_\lambda^Fx\|
 \le \|x_n-x\|+|\lambda_n-\lambda|\|u_n\|
                  +\|J_\lambda^{F_n}x-J_\lambda^Fx\|.
$$
三项依次由输入、尺度及固定输入尺度的近端结论趋于零。这里只需要固定尺度处的残差有界。

</div>

## 第二十五章

[返回本章](25_ekeland_variational_principle_and_small_slopes.md)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** 令 $x_*=\log\varepsilon-\max(0,\log\lambda)$。距离为 $\max(0,\log\lambda)\le\lambda$，函数值不增，且 $e^{x_*}\le\varepsilon/\lambda$。由严格凸性，
$$
 e^y>e^{x_*}+e^{x_*}(y-x_*)\ge e^{x_*}-(\varepsilon/\lambda)|y-x_*|
                      \qquad(y\ne x_*).
$$
因此满足全部条件。下界零没有取到，证书限制的是下降斜率，不是声称找到了原函数的极小点。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 此时 $\kappa=\varepsilon/\lambda=1$。若 $x_*>0$，取 $0\le y<x_*$，则 $F(y)+|y-x_*|=x_*=F(x_*)$，违反严格不等式。而 $x_*=0$ 确有 $F(y)+|y|=2y>0$ 对 $y>0$ 成立。所需距离是 $d(x_*,x_0)=\varepsilon=\lambda$，所以不能普遍把 (25.1) 的距离区间再缩小。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** 闭集 $C$ 用继承距离是完备的，故 (25.1) 在 $C$ 内成立。令 $z_t=x_*+t(y-x_*)$，对 $0<t\le1$ 凸性保证 $z_t\in C$。取 $y\ne x_*$ 时代入证书，除以 $t$ 后令 $t\downarrow0$，得到
$$
             DF(x_*)[y-x_*]\ge-(\varepsilon/\lambda)\|y-x_*\|.
$$
若 $y=x_*$ 两侧都为零。这只控制沿线段朝可行方向的下降，不能无条件沿相反方向测试。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 沿线段把梯度差积分，得到
$$
 F(x_0+h)\le F(x_0)+\langle\nabla F(x_0),h\rangle+\frac L2\|h\|^2 .
$$
取 $h=-\nabla F(x_0)/L$，右边为 $F(x_0)-\|\nabla F(x_0)\|^2/(2L)$。因左边至少为 $\inf F$，所以 $\|\nabla F(x_0)\|\le\sqrt{2L\varepsilon}$。这个直接上界控制的就是原点 $x_0$，但需要全局梯度 Lipschitz；Ekeland 可以只用可微性或只读度量斜率，却允许在所给距离内另找一点。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** $F(x)-F(T(x))=(1-e^{-1})e^{-x}>0$，但 $d(x,T(x))=1$。令 $x\to+\infty$，下降量趋零，不能用任何固定正的 $\kappa$ 下界它。虽然函数值按步下降到零，但每步仍走一单位，路程无限，$T$ 没有不动点并不反驳推论。

</div>

## 第二十六章

[返回本章](26_mountain_pass_deformation_and_palais_smale.md)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** 从 $0$ 到 $2$ 的每条连续路径都经过 $1$，故其最高能量至少为 $\Phi(1)=1/4$。直线路径只在 $[0,2]$ 内移动，该区间上 $\Phi$ 在 $1$ 处达最大值 $1/4$，所以 $c=1/4$。且 $\Phi'(1)=1-1^3=0$。路径最高值比较与全空间下确界无关；允许路径跑到负无穷的低能量区域也绕不开必经点。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** 当能量仍在 $[c-\varepsilon,c+\varepsilon]$ 内，截断恰为一，故能量以速度一减小。起点不超过上端，到下端的最长期限就是两个端点的差 $2\varepsilon$。未经控制的 $-\nabla\Phi/\|\nabla\Phi\|^2$ 在梯度趋零时速度可能发散，在临界点甚至没有定义；不能用它来保证存在一个连续且有限时间内有界的形变。截断与梯度下界共同限定了这里可以使用单位能量下降的位置。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** 一切路径在 $x=0$ 处的能量至少是一，沿 $y=0$ 的线段实现最大值一，故 $c=1$。$(0,0)$ 是临界点，Hessian 是 $\operatorname{diag}(-4,1)$，在两个坐标方向分别弯向相反，是鞍点。该函数的子水平集在 $\mathbb R^2$ 有界，因此每个能量趋到一的序列有收敛子列，尤其满足梯度也趋零的序列符合 $(\mathrm{PS})_1$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 写 $W_\rho(y)=e^{-y}+\rho y^2/2$。它严格凸且趋于无穷（两端），唯一最小点满足 $\rho y_\rho=e^{-y_\rho}$，所以 $y_\rho>0$。一切路径在 $x=0$ 处能量至少 $1+W_\rho(y_\rho)$；水平线段 $y=y_\rho$ 实现它。因此
$$
                 c_\rho=1+W_\rho(y_\rho),\qquad x_*=(0,y_\rho).
$$
该点确为临界点。若 $\rho\downarrow0$ 而 $y_\rho$ 有有界子列，等式左侧趋零、右侧保持正下界，矛盾，故 $y_\rho\to\infty$。又 $W_\rho(y_\rho)=e^{-y_\rho}(1+y_\rho/2)\to0$，所以 $c_\rho\to1$，虽有临界值收敛，临界点本身却向无穷远逃去。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** $\nabla\Phi(x)=4(\|x\|^2-1)x$。对每个单位基向量 $e_j$，有 $\Phi(e_j)=0$、$\nabla\Phi(e_j)=0$。任意不同基向量间距离为 $\sqrt2$，故没有强收敛子列，$(\mathrm{PS})_0$ 失败。但对每个 $y\in\ell^2$，$\langle e_j,y\rangle=y_j\to0$，故弱极限为零，其能量 $\Phi(0)=1$。这也说明一般不能把形变论证最后所需的强紧性换成弱紧性。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1 解。** 取 $v(t)=1/(1+t)$。平方积分为
$$
 \int_0^\infty v(t)^2dt=
 \left[-\frac1{1+t}\right]_{0}^{\infty}=1 .
$$
然而任意 $T>0$，$\int_0^T v(t)dt=\log(1+T)$，当 $T\to\infty$ 趋于无穷。于是仅知道 $\int_0^\infty\|x'(t)\|^2dt$ 有限，不能由一般积分不等式推出 $\int_0^\infty\|x'(t)\|dt$ 有限。梯度不等式所提供的附加能量变换恰好补上这一缺口。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2 解。** 梯度流满足 $x'=-x$，初值给 $x(t)=2e^{-t}$，故 $\ell=0$，$e(t)=2e^{-2t}$。梯度范数满足 $|F'(x)|=|x|=\sqrt{2F(x)}$，因此可取 $\theta=1/2,c=\sqrt2$。定理27.1 的尾长度界为
$$
 \frac{e(t)^{1/2}}{\sqrt2(1/2)}
   =2e^{-t}.
$$
直接计算真实尾长 $\int_t^\infty|x'(s)|ds=\int_t^\infty 2e^{-s}ds=2e^{-t}$，故正好取等。能量衰减也满足命题27.2 的第二式 $e(t)=e(0)e^{-2t}$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3 解。** 由 $x'=-x^3$ 得 $(x^{-2})'=2$，所以初值为一时
$$
 x(t)=(1+2t)^{-1/2},
 \qquad e(t)=\tfrac14(1+2t)^{-2}.
$$
位置衰减为 $t^{-1/2}$，能量衰减为 $t^{-2}$。梯度范数 $|x|^3=(4e)^{3/4}$，可取 $\theta=3/4,c=4^{3/4}$。命题27.2 的能量指数 $1/(2\theta-1)=2$、位置指数 $(1-\theta)/(2\theta-1)=1/2$ 均相符；由于此例梯度不等式正好取等，代入常数与初始能量得到的能量上界也为其精确式。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4 解。** 正半轴上的梯度为 $\sqrt x$，故 $x'=-\sqrt x$。在未到零以前，$(\sqrt x)'=-1/2$，由初值给 $\sqrt{x(t)}=1-t/2$。于是 $x(t)=(1-t/2)^2$ 当 $0\le t\le2$，之后取零，首次到零的时间为二。梯度不等式精确为
$$
 |F'(x)|=|x|^{1/2}=(3/2)^{1/3}F(x)^{1/3}.
$$
所以 $\theta=1/3,c=(3/2)^{1/3}$、$e_0=2/3$。由于 $1-2\theta=1/3$，命题27.2 给有限时间上界
$$
 \frac{e_0^{1/3}}{c^2(1/3)}
 =3(2/3)^{1/3}(2/3)^{2/3}=2.
$$
该上界与精确到零时间相等。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5 解。** 强凸性给任意 $y$
$$
 F(y)\ge F(x)+\langle\nabla F(x),y-x\rangle+\tfrac m2\|y-x\|^2 .
$$
对右侧的位移配方，
$$
 \langle\nabla F(x),z\rangle+\tfrac m2\|z\|^2
 =\tfrac m2\|z+\nabla F(x)/m\|^2
      -\frac{\|\nabla F(x)\|^2}{2m}
 \ge-\frac{\|\nabla F(x)\|^2}{2m}.
$$
取 $y=x_*$ 得 $F(x_*)\ge F(x)-\|\nabla F(x)\|^2/(2m)$，即所求不等式。沿梯度流定义 $e_*(t)=F(x(t))-F(x_*)\ge0$，则 $e_*'\le-2me_*$，积分给 $e_*(t)\le e_*(0)e^{-2mt}$，从而极限能量确为 $F(x_*)$。此后可以采用定理27.1，令 $\theta=1/2,c=\sqrt{2m}$ 得位置尾距不超过 $\sqrt{2e_*(t)/m}$；强凸性也保证极小点唯一。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**28.1 解。** 固定步长 $h=1/5$、梯度 Lipschitz 常数 $L=4$，满足 $0<h<2/L=1/2$。由28.4节的计算可取
$$
         a=\frac1h-\frac L2=5-2=3>0,
 \qquad b=\frac1h+L=5+4=9 .
$$
于是每步下降至少为 $3d_k^2$，下一点梯度范数至多为 $9d_k$。这两项均来自已验证的 Lipschitz 梯度条件及固定梯度步，而不是来自仅观察到目标函数在数值上逐次变小。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**28.2 解。** 先求 $\gamma=ac^2/b^2=2\cdot4/16=1/2$。在 $\theta=1/2$ 时 (28.7) 变为 $e_{k-1}-e_k\ge e_k/2$，因此
$$
          e_k\le\frac23 e_{k-1}.
$$
从 $e_K=1$ 起，$m$ 步后的上界为 $(2/3)^m$。要不超过 $1/100$，须 $m\log(3/2)\ge\log100$，所以可取
$$
           m=\left\lceil\frac{\log100}{\log(3/2)}\right\rceil=12.
$$
精确核对 $(2/3)^{11}>1/100$、$(2/3)^{12}<1/100$，因此十二步是这个统一上界保证的步数，实际序列可能更早满足要求。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**28.3 解。** 例28.3 已证明 $x_k\sim(2hk)^{-1/2}$，故
$$
 \lim_{k\to\infty}k x_k^2=\frac1{2h}=2.
$$
又 $F(x_k)=x_k^4/4$，因此
$$
 \lim_{k\to\infty}k^2 F(x_k)
 =\frac14\left(\frac1{2h}\right)^2=1.
$$
两个极限都是严格正的有限数，所以能量 $k^{-2}$、位置 $k^{-1/2}$ 的上界幂次准确反映了这条具体迭代的真实速度，不能把此例误说成指数衰减。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**28.4 解。** 记点为 $x_k=(s_k,y_k)$，能量 $F(x_k)=1/(k+1)\downarrow0$，故 $e_k=1/(k+1)$。本步能量差为
$$
       e_k-e_{k+1}=\frac1{(k+1)(k+2)}.
$$
步长平方是 $(k+2)^{-2}+(y_k-y_{k+1})^2$。第一项不超过能量差；因 $y_k\ge y_{k+1}\ge0$，第二项也不超过 $y_k^2-y_{k+1}^2=e_k-e_{k+1}$。所以 $d_k^2\le2(e_k-e_{k+1})$，即充分下降可取 $a=1/2$。梯度 $\nabla F=(0,2y)$，在线段的这些点上精确满足 $\|\nabla F(x_k)\|=2e_k^{1/2}$，梯度不等式取 $c=2,\theta=1/2$。但相对误差比值为
$$
 \frac{\|\nabla F(x_{k+1})\|}{d_k}
 \ge \frac{2/\sqrt{k+2}}{\sqrt{2/((k+1)(k+2))}}
 =\sqrt{2(k+1)}\longrightarrow\infty.
$$
所以不存在统一常数 $b$。而 $s_k=\sum_{j=0}^{k-1}1/(j+2)$ 由调和级数发散而趋无穷，尽管 $y_k\to0$，整个位置序列并不收敛。此例明确展示相对误差条件不能省略。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**28.5 解。** 此处 $\Phi(e_N)=e_N^{1/2}/(1/2)=2/10=1/5$，$b/a=2$。由 (28.3) 直接得到
$$
 \sum_{k=N}^\infty d_k
 \le \frac1{20}+2\cdot\frac15
 =\frac9{20}.
$$
定理还给 $\|x_N-x_\infty\|\le9/20$。两者使用同一上界，但余下总步长可能大于直线距离，所以不能仅从距离界反向推出相同的总步长界。

</div>

## 第二十九章

[回到本章习题](29_polyhedral_hoffman_error_bounds_from_active_cones.md#习题)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1** 单个坐标投影到非正半轴是 $\min(x_i,0)$，所以投影差为 $([x_1]_+,[x_2]_+)$。$A=I$，任一独立行子集的最小奇异值都为一，故 $H(A)=1$。由坐标投影公式，距离正等于违反量范数。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2** 两行的 Gram 矩阵为 $\begin{pmatrix}1&1\\1&2\end{pmatrix}$，最小本征值为 $(3-\sqrt5)/2$。它给比单行的 $1$ 或 $1/\sqrt2$ 都大的倒奇异值，故 $H(A)=(1+\sqrt5)/2$。将 $(1,2)$ 投影到半空间 $x_1+x_2\le0$ 得 $(-1/2,1/2)$，它还满足 $x_1\le0$，所以也就是投影到交集的点。实际距离为 $3/\sqrt2$，而违反量为 $(1,3)$，定理给 $(1+\sqrt5)\sqrt{10}/2$，是一个偏大的统一界。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3** 三行全相同，任何独立子族只能含一行。其法向单位长度使 $H(A)=1$。若 $r=(a^\mathsf T x-b)_+$，违反量是 $(r,r,r)$、范数 $\sqrt3\,r$，而半空间距离为 $r$。重复行不改变可行集，定理仍对，只是使用该残差表示时上界可能放松。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4** 令 $s=Ex-f$，$v=E^\mathsf T(EE^\mathsf T)^{-1}s$。$E(x-v)=f$，又 $v$ 在 $E$ 行空间中，正交于所有平行于可行仿射集的方向 $\ker E$，故 $x-v$ 恰是投影。$\|v\|\le\|s\|/\sigma_{\min}(E)$ 可由奇异值分解得到；取 $s$ 为最小奇异值对应的左奇异向量便取等。$E$ 满行秩保证这种残差可由某个 $x$ 实现，故常数最优。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5** 若原行法向非零，正部残差乘 $c$，而右端不影响常数，行最小奇异值从 $\|a\|$ 变为 $c\|a\|$，所以 $H$ 除以 $c$。两者乘积与原来相同，这也符合正缩放不改半空间。若原行全零且可行，两种表示的违反量都为零，距离也始终为零。

</div>

## 第三十章

[回到本章习题](30_exact_penalties_and_quadratic_growth_in_polyhedral_least_squares.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1** 当 $x\le0$，罚目标为 $-x$，仅在零取最小零。$x>0$ 时为 $(\gamma-1)x$。所以 $\gamma<1$ 时向正方向无界下降；$\gamma=1$ 时整个 $[0,\infty)$ 都是最优点，出现不可行的最优点；$\gamma>1$ 时仅零保持最优。这个例子中 $L=H=1$，临界等号确实不够。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2** 对 $x>0$，目标为 $\gamma x^2-x$，导数零点 $x=1/(2\gamma)$ 是严格极小点，目标在那里为 $-1/(4\gamma)<0$。对 $x\le0$，目标 $-x$ 至少为零，故这是全局唯一极小。它距离可行集 $1/(2\gamma)>0$，只有罚强度趋无穷时才回到边界。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3** 最优集合为 $\{(y,x_2):x_2\ge0\}$。对可行点 $(x_1,x_2)$，投影就是 $(y,x_2)$，所以距离 $|x_1-y|$，平方目标差位于 (30.2) 的等号。增广矩阵的独立行组都是单个单位方向，或两个相互正交单位方向，故可取 $\mathcal H=1$，沿最优集合的 $x_2$ 方向仍完全没有曲率。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4** 有 $B=1,y=-a$，可行读数为非负实数，故 $z_*=0$，最优集合只含零，最优值为 $a^2/2$。对 $x\ge0$，
$$
 F(x)-F_*=\tfrac12x^2+a x\ge\tfrac12 x^2
                 =\tfrac12\operatorname{dist}(x,\{0\})^2 .
$$
交叉项 $a x$ 是 $(z_*-y)(x-z_*)$，除 $x=0$ 外严格为正；这是因为目标读数在可行区外，最近点条件只给该项非负而不必为零。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5** 近端目标为 $u_1^2/2+[(u_1-x_1)^2+(u_2-x_2)^2]/(2\tau)$，最优得 $u_1=x_1/(1+\tau)$、$u_2=x_2$。解集为第一坐标为零的直线，因此真实距离因子为 $(1+\tau)^{-1}$。式 (30.3) 使用 $m=1$ 时保证的因子为 $(1+\tau)^{-1/2}$，这一例的精确收缩更快，两者都小于一。

</div>


## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

解集为 $S=\{(x,y):x=y\}$，距离为 $|x-y|/\sqrt2$。所以目标 $f=3d^2$，最小值零，按约定 $f-f_*\ge(\mu/2)d^2$ 的最佳 $\mu=6$。梯度为 $3(x-y)(1,-1)$，范数 $3\sqrt2|x-y|=6d$，故 $d\le\kappa\|\nabla f\|$ 的最佳常数 $\kappa=1/6$。非零距离点都实现这两个比值，解集非单点。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

令 $z=P_\tau x$。由次梯度界及 (31.2)，
$$
 d(z,S)\le\frac\kappa\tau\|x-z\|,\qquad
 d(x,S)\le(1+\kappa/\tau)\|x-z\|.
$$
再由 $z$ 处次梯度不等式，
$f(x)-f_*\ge\|x-z\|^2/\tau
 \ge[\tau/(\tau+\kappa)^2]d(x,S)^2$。
这是所求系数。令 $g(\tau)=\tau/(\tau+\kappa)^2$，则
$g'(\tau)=(\kappa-\tau)/(\tau+\kappa)^3$，所以最大值在 $\tau=\kappa$，为 $1/(4\kappa)$，正是定理31.2的选择。如果原函数在某个 $x$ 为 $+\infty$，不等式也自动成立。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

近端目标求导为 $az+(z-x)/\tau$，唯一零点 $z=x/(1+\tau a)$，故
$$
 r_\tau(x)=\frac{\tau a}{1+\tau a}x.
$$
解集为零点，除 $x=0$ 外比值 $d(x,S)/|r_\tau(x)|=(1+\tau a)/(\tau a)$，这就是最佳常数 $C$。定理31.3给增长常数为
$$
 \mu_{\rm cert}=\frac{2}{\tau C^2}
 =\frac{2\tau a^2}{(1+\tau a)^2}.
$$
它小于 $a$，因为 $\mu_{\rm cert}/a=2t/(1+t)^2$（$t=\tau a>0$）至多 $1/2$。一般残差转换保持性质，但此例不保留锐增长常数。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

最小值零、$S=C$。因近端目标只有 $z\in C$ 时有限，$P_\tau x=\operatorname{proj}_C x$ 与 $\tau$ 无关，残差范数恰为 $d(x,C)$，所以 $C=1$ 是可用常数；若 $C$（集合）不是整个空间，它也是最佳常数。对 $x\in C$，目标差和距离均为零；对 $x\notin C$，目标为正无穷，故任意 $\mu>0$ 的二次增长式都成立。这体现广义值约束问题的二次增长不等同于普通可微目标的曲率。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

对 $f=|x|$，次梯度在正数处为 $1$、负数处为 $-1$、零处为 $[-1,1]$。由 (31.2) 得
$$
 P_\tau x=
 \begin{cases}
 x-\tau,&x>\tau,\\
 0,&|x|\le\tau,\\
 x+\tau,&x<-\tau.
 \end{cases}
$$
因此 $|r_\tau(x)|=\min(|x|,\tau)$，而 $d(x,S)=|x|$。当 $|x|$ 无界增长时残差保持为 $\tau$，没有有限全局常数 $C$。但在 $|x|\le\tau$ 内，残差正是 $|x|$，故局部常数一成立。这说明全局误差界与局部误差界确实不同。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

由近端目标分别对两个坐标极小化，$P_\tau(x,y)=(x/(1+\tau a),y)$。代回得 $F_\tau(x,y)=a x^2/[2(1+\tau a)]$。解集为 $S=\{x=0\}$，距离为 $|x|$，最佳增长常数为 $a/(1+\tau a)$。包络沿 $y$ 方向仍完全不变，故不是强凸函数；平滑化和增长传递均未消除原有的多解结构。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

直接迭代 $x_{k+1}=x_k/(1+\tau a)$，所以当 $x_0\ne0$，距离平方比例为
$$
 \frac{|x_k|^2}{|x_0|^2}=(1+\tau a)^{-2k}.
$$
真实二次增长常数 $\mu=a$，(32.7) 的统一估计为 $(1+\tau a)^{-k}$。在 $k>0$ 时前者严格更小；一般证明保留了到解集的可保证收缩率，并非在单点二次函数上锐。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

对于指示函数，包络只在 $z\in C$ 中最小化平方距离，所以 $F_\tau(x)=d(x,C)^2/(2\tau)$，$S=C$。如果 $C\ne\mathbb R^n$，存在正距离点且该表达式恰为二次增长系数 $1/\tau$ 的等式，故它是最佳常数。上一章证明原函数满足任意有限 $\mu>0$ 的增长界；在 (32.4) 中令 $\mu\to\infty$，下界系数 $\mu/(1+\tau\mu)\to1/\tau$，与精确表达相符。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

$1+\tau\mu=2$，故 $d(x_k,S)^2\le9\,2^{-k}$。欲使其不大于 $(3/8)^2=9/64$，取 $k=6$ 即足够，按这个证书是最少整数步。对于同一步 $x_6$ 的目标差，由 (32.7) 的第二式取 $k=5$，
$$
 f(x_6)-f_*\le\frac9{2\tau}2^{-5}=\frac9{32}.
$$
不能直接将该第二式的下标 $k$ 填六而误得关于 $x_7$ 的上界。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

对任意 $z$，因 $\tau_2>\tau_1>0$，有
$f(z)+\|z-x\|^2/(2\tau_2)\le f(z)+\|z-x\|^2/(2\tau_1)$。对 $z$ 取下确界得两个包络的次序；取 $z=x$ 给 $F_{\tau_1}(x)\le f(x)$（$f(x)=+\infty$ 时显然）。传递的增长常数为 $\mu_{\tau_i}=\mu/(1+\tau_i\mu)$，故 $\mu_{\tau_2}<\mu_{\tau_1}$。增大包络尺度使统一的增长下界系数变小，而不是变强；同时其梯度 Lipschitz 上界 $1/\tau$ 也变小。

</div>


## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

两个定义域都为 $\mathbb R$，所以 $D=\mathbb R$，相对内部条件成立。$f^*(a)=2a+a^2/2$、$g^*(y)=\delta_{[-1,1]}(y)$，故在 $|y|\le1$ 时对偶目标为 $2y-y^2/2$，其他点为 $-\infty$。区间内目标严格递增，最大点 $y_*=1$，最大值 $3/2$。原最优点为 $x_*=1$，因为 $-y_*=-1=f'(1)$、$y_*=1\in\partial|x|(1)$；由 (33.7) 得精确证书。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

$B=0$、$\operatorname{dom}g=\{0\}$，故 $D=\{0\}$，其相对内部正是自身。原问题 $\inf_x(x^2+1)=1$；$v(0)=1$、$v(z)=+\infty$ 对 $z\ne0$。因 $f^*(0)=-1$ 且 $g^*(y)=0$ 对所有 $y$ 成立，$d(y)=1$ 与 $y$ 无关。因此任意 $y$ 均为最大点，对应 $\partial v(0)=\mathbb R$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

扰动约束 $x+z=0$ 给 $x=-z$，故 $v(z)=(z+3)^2/2$。其在零处的次梯度为斜率 $3$，原值 $9/2$。由 $f^*(a)=3a+a^2/2$、$g^*=0$，得 $d(y)=3y-y^2/2$，最大值在 $y=3$ 取得，恰等于原值。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

若 $z_2=0$，扰动约束 $Bx+z=(1,0)$ 迫使 $x=1-z_1$，故 $v(z)=(1-z_1)^2/2$；否则不可行，值为 $+\infty$。零处次梯度的第一分量为 $-1$，第二分量任意，即集合 $\{(-1,y_2):y_2\in\mathbb R\}$。原最优点 $x=1$ 时 $-B^{\mathsf T}y=-y_1=1=f'(1)$，而 $g$ 是单点的示性函数，$\partial g((1,0))=\mathbb R^2$。两个次梯度条件同时成立。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

$C$ 凸：两点的真正凸组合若第一坐标正，第二坐标不受限制；若第一坐标零，则原两点第一坐标皆零、第二坐标皆非负，组合仍可行。故 $f$ 真凸（本章未要求它闭）。扰动约束给 $s=-z$，所以 $D=(-\infty,0]$。在 $z=0$ 时只能取 $u\ge0$，原值 $v(0)=0$；在 $z<0$ 时，$s>0$，允许 $u$ 任意负，故 $v(z)=-\infty$；在 $z>0$ 时无可行点，值为 $+\infty$。虽然原值有限，但零仅是 $D$ 的端点，不在相对内部，故不满足引理33.1的相对内部假设。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

对 $z<0$，共轭候选为 $yz$；在零点候选为 $-2$。若 $y<0$，令 $z\to-\infty$ 得 $w^*(y)=+\infty$；若 $y\ge0$，对负 $z$ 的上确界为零，因此 $w^*(y)=0$。所以 $w^{**}(0)=\sup_y(-w^*(y))=0$，原值却为二。这里的差正是由零点向上的跳跃造成。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

原约束 $s=0$ 迫使 $t=a$，原值 $a$ 并且取得。若 $s>0$，取 $t=0,u=a^2/s$ 即可行。于是对偶 $d(y)=\inf_{C}(t+ys)$ 在 $y\ge0$ 时为零（非负下界，令上述 $s\downarrow0$），在 $y<0$ 时为 $-\infty$（令 $s\to+\infty$）。最大值零、所有 $y\ge0$ 为对偶最大点，间隙为 $a>0$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

令 $r=x^{1/3}\ge0$，则 $d(y)=\inf_{r\ge0}(yr^3-r)$。当 $y>0$ 时导数 $3yr^2-1=0$ 给唯一最小点 $r=(3y)^{-1/2}$，目标值

$$
 d(y)=\frac{r}{3}-r=-\frac{2}{3\sqrt{3y}}.
$$

当 $y\le0$，下确界 $-\infty$。原值为零，对偶上确界随 $y\to+\infty$ 趋零，却未被任意有限 $y$ 取得。故仍无间隙但无对偶最大点。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

$w^*(y)=0$ 对任意 $y$，因为唯一有限值的点为零。因此 $w^{**}(z)=\sup_y yz$，当 $z=0$ 时值零；当 $z\ne0$ 时，取 $y=k\,\operatorname{sgn}(z)$、$k\to+\infty$，值趋 $+\infty$。所有 $u\mapsto yu$ 都在唯一的域点零与 $w$ 相等，因此都是全局仿射下界。这对应上图闭包证明中定义域外可使用斜率无界的分离情形。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

原值 $\inf_x(e^{-x}+2)=2$，但有限 $x$ 上严格大于二，所以不能取得。$B=0$ 给 $f^*(0)=-2$、$g^*(y)=0$，故 $d(y)=2$ 对所有 $y$，对偶取得且无间隙。扰动函数仅在 $z=0$ 有有限值二，其余为 $+\infty$，因此任意实斜率都支撑它于零，$\partial v(0)=\mathbb R$。这与全部 $y$ 均为对偶最大点一致。

</div>


## 第三十五章习题解答

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

若方向 $d=(a,b)$ 属于后退锥，从 $(0,0)\in C$ 出发的射线必须满足 $tb\ge t^2a^2$ 对所有 $t\ge0$。取 $t>0$ 除去 $t$ 后得 $b\ge ta^2$；令 $t\to\infty$ 即迫使 $a=0$，再有 $b\ge0$。反过来这样的方向保持任意点的首坐标不变，只使第二坐标增加，故属于后退锥。于是 $\operatorname{rec}C=\{(0,b):b\ge0\}$。存在非零后退方向，所以 $C$ 无界。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

从原点计算 (35.2)，由于 $f(td)=t\max(2d,-d)$ 对 $t>0$，有 $f^\infty(d)=\max(2d,-d)$。共轭为 $\sup_x(px-\max(2x,-x))$。若 $-1\le p\le2$，对 $x\ge0$ 有 $(p-2)x\le0$，对 $x<0$ 有 $(p+1)x\le0$，且 $x=0$ 取零，所以 $f^*(p)=0$；若 $p>2$，令 $x\to+\infty$ 得无穷，若 $p<-1$，令 $x\to-\infty$ 得无穷。故有效域为 $[-1,2]$，其支撑函数是 $\max(2d,-d)$，核对 (35.4)。每个 $d\ne0$ 时该值严格正，故所有非空子水平集紧。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

展开方向斜率，

$$
 \frac{\|Ax-b+tAd\|^2-\|Ax-b\|^2}t
 =2(Ax-b)\cdot Ad+t\|Ad\|^2.
$$

所以当 $Ad\ne0$ 时后退函数为 $+\infty$，当 $Ad=0$ 时为零。严格正条件恰等价于 $\ker A=\{0\}$，即 $A$ 单射。即使不单射，最小二乘仍有解：有限维线性子空间 $\operatorname{im}A$ 闭，$b$ 在此子空间有正交投影，取其任意原像即可最小化距离。若核非平凡，最优原像加任意核向量仍最优，故存在极小点不意味着子水平集有界。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

取 $x\in C$，则 $f(x)=0$。若 $d\in\operatorname{rec}C$，所有 $x+td\in C$，斜率恒零，后退函数为零。若 $d\notin\operatorname{rec}C$，根据引理35.1，从该起点的射线不可能全部留在 $C$ 内，所以存在 $t>0$ 使 $f(x+td)=+\infty$；由割线斜率单调性，后退函数为 $+\infty$。这正是示性函数 $\iota_{\operatorname{rec}C}$。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

从原点计算，$f^\infty(d_1,d_2)=d_1+|d_2|$。方向 $(-1,0)$ 的值为 $-1$，沿该方向从原点出发 $f(-t,0)=-t\to-\infty$，故下确界为 $-\infty$。非零方向 $(-1,1)$ 的后退值则是 $-1+1=0$。

</div>

## 第三十六章习题解答

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

两函数对任意非零方向的后退值均为 $+\infty$，所以 (36.4) 成立。在 (36.8) 取 $a=1,b=3$，得 $y_*=x/4$，$h(x)=x^2/8$。独立计算共轭函数 $f^*(p)=p^2/2$、$g^*(p)=3p^2/2$，其和为 $2p^2$。再共轭时 $\sup_p(px-2p^2)$ 由 $p=x/4$ 取最大，值为 $x^2/8$，一致。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

后退函数分别是 $|d|$ 和 $|-d|$，和为 $2|d|>0$ 对非零方向成立。三角不等式得 $|y|+|x-y|\ge |x|$，当 $y$ 与 $x-y$ 同号或其中一个为零时取等，即 $y$ 位于端点 $0,x$ 之间的闭区间。故 $h(x)=|x|$，所有最优 $y\in[\min(0,x),\max(0,x)]$。当 $x\ne0$ 时有无穷多个最优分配，所以取得并不保证唯一。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

后退和为 $c\cdot d+\|d\|_2$，由 Cauchy–Schwarz 至少为 $(1-\|c\|_2)\|d\|_2$。若 $\|c\|_2<1$，它对所有非零 $d$ 严格正；若 $\|c\|_2\ge1$，取 $d=-c\ne0$ 得 $-\|c\|_2^2+\|c\|_2\le0$，故条件不成立。因此 (36.4) 恰等价于 $\|c\|_2<1$。

在严格情形，令 $z=x-y$，则目标为 $c\cdot x+(\|z\|_2-c\cdot z)$，括号内至少为 $(1-\|c\|_2)\|z\|_2$，仅在 $z=0$ 取到最小零。故 $h(x)=c\cdot x$，唯一最优分配为 $y=x,z=0$。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

对于任意 $(u,v)\in\mathbb R^2$，都有 $(u,v)=(u,u^2)+(0,v-u^2)$，对应两分量分别在 $C,L$ 中，所以 $C+L=\mathbb R^2$。于是 $h$ 恒为零，闭、凸，而且每个观测点均具有上述取得下确界的分配。由第35章示性函数的后退公式，取 $d=(0,1)$，它属于 $\operatorname{rec}C$，而 $-d\in L=\operatorname{rec}L$，故两项后退值均为零，(36.4) 不成立。此例说明条件并非必要。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

由于 $z_j$ 的第一坐标为零，$y_j$ 第一坐标必须是 $1/j$。从 $y_j\in C$，其第二坐标至少 $1/(1/j)=j$，所以 $\|y_j\|\ge j$，与选择哪个可行分配无关。对应 $z_j$ 的第二坐标则必须至多 $-j$ 才能抵消成观测第二坐标零。观测点列本身有界且趋向 $(0,0)$，但所有可行分配无界，直接体现竖直逃逸及值函数的不闭性。

</div>


## 第三十七章习题解答

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

沿方向 $d$ 的割线斜率恒为 $ad$，故 $f^\infty(d)=ad$。正尺度透视为 $ax+bt$，零尺度为 $ax$，所以 $P_f(x,t)=ax+bt$ 当 $t\ge0$，否则 $+\infty$。共轭 $f^*(p)=\sup_z[(p-a)z-b]$ 在 $p=a$ 时为 $-b$，其他处无穷。因此 $C_f=\{(a,r):r\le b\}$。其支撑函数在 $t\ge0$ 时为 $ax+bt$（$t=0$ 时任意允许 $r$ 均可），负尺度时为无穷，和闭透视相同。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

$f^\infty(d)=|d|$，因为常数在分子的两个 $f$ 值中相消，范数差的割线斜率趋于 $|d|$。因此 $P_f(x,t)=|x|+2t$ 当 $t>0$，$P_f(x,0)=|x|$，$t<0$ 时为 $+\infty$。也可统一写成在 $t\ge0$ 时 $|x|+2t$。常数二乘尺度后趋零，由此和后退函数的定义完全一致。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

当 $t>0$，$x/t\in[1,\infty)$ 等价于 $x\ge t$，在那里透视值为零、其他处无穷。零尺度处 $\operatorname{rec}[1,\infty)=[0,\infty)$，故 $P_f(x,0)=0$ 当且仅当 $x\ge0$。负尺度无穷。合并得 $P_f$ 为闭凸锥 $\{(x,t):x\ge t\ge0\}$ 的指示函数。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

$f$ 的后退函数在 $d=0$ 时为零，在 $d\ne0$ 时为无穷，因为二次割线斜率含 $s d^2/2$。因此 $P_f(0,0)=0$、$P_f(1,0)=+\infty$。取 $x=t$ 且 $t\downarrow0$，则 $P_f(t,t)=t f(1)=0$ 恒成立，且趋于 $(0,0)$，直接展现正确闭边界值。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

配平方得 $f^*(p)=\|p\|^2/2$，故 $C_f=\{(p,r):r\le-\|p\|^2/2\}$。当 $t>0$，固定 $p$ 时取最高 $r$，于是

$$
 \sup_{p}\left(p\cdot x-\frac{t}{2}\|p\|^2\right)
   =\frac{\|x\|^2}{2t},
$$

极大点 $p=x/t$，可配平方为 $\|x\|^2/(2t)-t\|p-x/t\|^2/2$。这与 (37.7) 相同。

</div>

## 第三十八章习题解答

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

由习题37.1，$f^*(a)=-b$、其他处无穷，且 $\partial f(z)=\{a\}$。所以 $t>0$ 时 (38.4) 给唯一 $(a,b)$。零尺度处 $f^\infty(x)=ax$，因此 $p=a$ 自动达到支持值，由 (38.6) 得 $\partial P_f(x,0)=\{(a,r):r\le b\}$。差异是正尺度要求尺度系数在对偶约束下达到最大，零尺度不再要求这一最大化；向下全部可行，因为负尺度禁止。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

使用 (38.10)。对 $(5,-1)$，$\gamma=2$ 给第一坐标 $5-2=3$，第二坐标 $\max(-1,0)=0$，故输出 $(3,0)$。对 $(1,3)$，第一坐标因 $|1|\le2$ 缩为零，第二坐标 $3$ 保留，输出 $(0,3)$。这是范数阈值操作与非负尺度投影独立作用的结果。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

缩放输入仍为 $(a,b)=(2,-3)$。$b+a^2/2=-3+2=-1\le0$，故 $(a,b)\in C_f$，投影即输入本身。由 (38.9)，近端点为 $(0,0)$。这也符合平方透视在零尺度仅允许原点的事实。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

此时 $(a,b)=(2,1/2)$，$b+a^2/2=5/2>0$。方程为 $\lambda-1/2-2/(1+\lambda)^2=0$，代入 $\lambda=1$ 得零，严格单调性给唯一正根。于是 $p=2/(1+1)=1$、$r=1/2-1=-1/2$，近端点由 (38.14) 为 $(1,1)$。

在 $t>0$ 时平方透视为 $x^2/(2t)$，两个偏导为 $x/t,-x^2/(2t^2)$。在 $(1,1)$ 得 $(1,-1/2)$，加上距离平方项在 $\gamma=1$ 下的梯度 $(1-2,1-1/2)=(-1,1/2)$，总梯度为零。全局凸性和强凸距离项保证唯一最优，与投影结果相符。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

由上一章 $P_f=\iota_K$，其中
$K=\overline{\{(tz,t):t>0,z\in D\}}$ 是相应的闭凸锥。对任何 $\gamma>0$，近端目标的有限值仅在 $K$ 上，且等于 $\|v-y\|^2/(2\gamma)$；最小化时正系数不影响极小者。因此 $\operatorname{prox}_{\gamma P_f}(y)=\Pi_K(y)$。从 (38.8) 看，$C_f=\{c:\sigma_K(c)\le0\}=K^\circ$（这里 $K^\circ$ 指极锥 $\{c:c\cdot v\le0\ \forall v\in K\}$）。确实 $\iota_K^*=\sigma_K$，而 $P_f^*=\iota_{C_f}$，且对锥的支持函数非零方向只有零或无穷，所以二者识别为同一极锥指示函数。于是 $\gamma\Pi_{C_f}(y/\gamma)=\Pi_{C_f}(y)$（闭凸锥的投影由缩放不变性为正齐次），得到 $\Pi_K(y)=y-\Pi_{C_f}(y)$，亦显示与 $\gamma$ 无关。

</div>

## 第三十九章　留在可行域内部，怎样知道离最优还差多少

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1 解。** 取 $x=(1/2,1/4,1/4)$、$y=-1$、$s=(1,2,2)$。各坐标为正，$\sum_i x_i=1$，$A^\top y+s=(0,1,1)=c$，三个积 $x_i s_i$ 都为 $1/2$。所以这就是中心三元组。原目标为 $1/2$，对偶目标为 $-1$，其差为 $3/2=3\mu$。原问题的目标误差至多为这个间隙。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2 解。** 可取 $U=1,\gamma=0$。起点坐标乘积为 $1/32$，故 $F_1(x^0)=\log32$。代入命题的下界给每个 $x_i\ge e^{-\log32}=1/32$。该问题在三个坐标互换下不变，唯一极小点也必须在任意互换下保持不变。所以三坐标相同，中心是 $(1/3,1/3,1/3)$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3 解。** 严格可行，例如 $x=(1,1)$。令 $y^0=0$、$s^0=(2,3)>0$，则 $c=A^\top y^0+s^0$。在 $x_1=1$ 上，障碍目标是 $2+3x_2-\mu\log x_2$，一阶条件给 $x_2=\mu/3$，二阶导数严格为正。故中心是 $(1,\mu/3)$，由中心乘积式得 $s=(\mu,3)$、$y=2-\mu$。两目标分别为 $2+\mu$ 与 $2-\mu$，间隙 $2\mu$。若删去 $3x_2$，障碍目标为 $2-\mu\log x_2$，沿 $x_2\to\infty$ 趋向 $-\infty$，因而没有极小点。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4 解。** 原最优解是边 $(t,1-t,0)$，$0\le t\le1$，原最优值为零。障碍问题的唯一极小点在交换前两个坐标下不变，因此 $x_1(\mu)=x_2(\mu)$。目标界 (39.2) 给 $0\le x_3(\mu)\le3\mu$，故 $x_3(\mu)\to0$。由等式可知剩下两坐标各趋于 $1/2$，所以这族中心趋向 $(1/2,1/2,0)$，是整条最优边上的一个点。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5 解。** $x$ 两坐标非负且和为一；$s\ge0$，且 $A^\top y+s=(-1/2,-1/2)+(1/2,3/2)=(0,1)=c$，所以双方可行。原目标 $1/2$ 减去对偶目标 $-1/2$ 得一。两坐标的乘积为 $1/4$ 与 $3/4$，相对 $\mu=1/2$ 的偏差分别为 $-1/4$ 与 $1/4$。中心条件用来让间隙预先化为 $n\mu$。本题虽未处于中心，原可行值仍是原最优值的上界，对偶可行值仍是下界，故直接算出的间隙一样给出证书。

</div>

## 第四十章　怎样走 Newton 步而不越过零坐标

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1 解。** 这里 $g=(-2,0),H=4I$，切向方向有 $d_1+d_2=0$。代入 (40.1) 得 $\lambda=1$、$d=(1/4,-1/4)$、$g^\top d=-1/2$。完整步后的点是 $(3/4,1/4)$，两坐标均为正。障碍值变化为 $-1/2+\log(4/3)\le-1/2+1/3=-1/6$，小于 $\sigma g^\top d=-1/8$，因此完整步通过。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2 解。** $d=(5/4,-5/4)$。$t=1$ 时第二坐标为 $-3/4$，$t=1/2$ 时为 $-1/8$，两者都不能计算障碍值。$t=1/4$ 时试探点为 $(13/16,3/16)$，严格可行。障碍值变化为
$$
-\frac{25}{8}+\log(64/39)\le-\frac{25}{8}+\frac{25}{39}
<-\frac{25}{32}.
$$
而 $g^\top d=-25/2$，故 $\sigma t g^\top d=-25/32$。第三个步长正性与下降均通过。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3 解。** 由 $\mu/x=(1/2,1)$ 得 $g=(-1/2,0)$。用 $A=(1,1)$，$AA^\top=2$，所以 $y=-1/4$、$e=(-1/4,1/4)$、$s=(1/4,5/4)$。$x$ 正且满足等式，$s\ge0$ 且 $A^\top y+s=c$，所以双方可行。实际间隙为 $1/3+1/4=7/12$，也等于 $n\mu+x^\top e=2/3-1/12$。式 (40.3) 的范数上界是 $2/3+1\cdot1/4=11/12$。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4 解。** 两个非平凡限制分别是 $\delta/(2B)=1/16$ 和 $2(1-\sigma)h_0/L=3/128$，所以 $\tau_0=3/128$。回溯保证接受步长至少 $\beta\tau_0=3/256$。变化的障碍参数会改变子水平集及其坐标下界，也会改变梯度、Hessian 和方向估计。因此 $\delta,B,h_0,L$ 需在新参数下重新核验，而原先选定的 $\sigma,\beta$ 可以继续使用。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5 解。** 因 $x_i\le2$，有 $\mu/x_i\ge(1/60)/2=1/120$。即使某个残差达到负的界，也只会使 $s_i=\mu/x_i+e_i$ 降至零，所以对偶仍可行。又因 $\|x\|_1\le6$，由 (40.3)，
$$
c^\top x-b^\top y\le3/60+6/120=1/10.
$$
原最优值夹在这两个可行目标之间，故现有预算足以给出所求证书。

</div>
