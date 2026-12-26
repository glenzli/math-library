# 习题解答

## 第一章　Lyness 递推怎样把轨道锁在等值线上

<div data-mb-solution="sol-lyness-01-positive-inverse" data-mb-for="lyness-01-positive-inverse">

**1.1** 由逆映射，$p_{-1}=T_1^{-1}(1,2)=((1+1)/2,1)=(1,1)$，所以 $x_{-1}=1$。正向计算得

$$
(x_2,x_3,x_4,x_5,x_6)=(3,2,1,1,2).
$$

例如 $x_3=(1+3)/2=2$，$x_4=(1+2)/3=1$。第五步的状态 $(x_5,x_6)=(1,2)$ 恢复初值，初始状态的两个坐标不同，所以它不是固定点。由命题 1.2，其最小正周期为 $5$。

</div>

<div data-mb-solution="sol-lyness-01-invariant-comparison" data-mb-for="lyness-01-invariant-comparison">

**1.2** 前两步分别到达 $(2,4)$ 与 $(4,3)$，第二步用了 $(2+4)/2=3$。三个状态代入给

$$
H_2(1,2)=\frac{2\cdot3\cdot5}{2}=15,\quad
H_2(2,4)=\frac{3\cdot5\cdot8}{8}=15,\quad
H_2(4,3)=\frac{5\cdot4\cdot9}{12}=15 .
$$

因此定理 1.1 的上下界是 $2/15\le x_n\le15$，对任意整数 $n$ 均成立。

</div>

<div data-mb-solution="sol-lyness-01-equilibrium-level" data-mb-for="lyness-01-equilibrium-level">

**1.3** 写 $r=r_a$。由 $a=r^2-r$，有 $a+2r=r^2+r=r(r+1)$。所以

$$
H_a(r,r)=\frac{(r+1)^2(a+2r)}{r^2}=\frac{(r+1)^3}{r}.
$$

当 $a=2$，正根是 $r=2$，故固定点为 $(2,2)$，守恒量为 $27/2$。

</div>

<div data-mb-solution="sol-lyness-01-zero-parameter" data-mb-for="lyness-01-zero-parameter">

**1.4** 当 $a=0$ 且两初值都为正，递推和逆递推仍为正。令 $u_n=\log x_n$，则 $u_{n+2}=u_{n+1}-u_n$。从 $(u_0,u_1)=(u,v)$ 出发，八项依次为

$$
u,\ v,\ v-u,\ -u,\ -v,\ u-v,\ u,\ v .
$$

故六步状态返回，最小正周期只能是 $1,2,3,6$。若周期为 $1$，有 $u=v=v-u$，推出 $u=v=0$。若两步返回，则 $(v-u,-u)=(u,v)$，得到 $v=2u$、$v=-u$，也只可能 $u=v=0$。若三步返回，则 $(-u,-v)=(u,v)$，仍为零。因此除了对数状态 $(0,0)$，即实状态 $(1,1)$，所有状态的最小正周期均为 $6$。

</div>

<div data-mb-solution="sol-lyness-01-no-two-cycle" data-mb-for="lyness-01-no-two-cycle">

**1.5** 若 $T_a^2(x,y)=(x,y)$，说明递推的第三项等于 $x$、第四项等于 $y$。因而 $x^2=a+y$ 且 $y^2=a+x$。两式相减得 $(x-y)(x+y+1)=0$。由于 $x,y>0$，必有 $x=y$。此时 $x^2=x+a$，所以这是第一章求出的固定点。

</div>

## 第二章　对数面积怎样给出圆周旋转坐标

<div data-mb-solution="sol-lyness-02-weighted-plane-area" data-mb-for="lyness-02-weighted-plane-area">

**2.1** 对 $T_a(x,y)=(y,z)$ 求导，

$$
DT_a(x,y)=
\begin{pmatrix}
0&1\\
-(a+y)/x^2&1/x
\end{pmatrix},\qquad
\det DT_a(x,y)=\frac{a+y}{x^2}=\frac{z}{x}>0 .
$$

原面元转到像平面后乘以 $z/x$，而像点的密度系数为 $1/(yz)$。乘积为 $(z/x)/(yz)=1/(xy)$，所以按变量换元即得这一加权面积的保持。当 $a=2$ 且 $x=y=1$，$z=3$，行列式为 $3$，说明普通面积在该点的局部伸缩因子是 $3$。

</div>

<div data-mb-solution="sol-lyness-02-equilibrium-hessian" data-mb-for="lyness-02-equilibrium-hessian">

**2.2** 前两个对数项分别在各自的对角元贡献 $r/(1+r)^2$。最后一项的两个指数权重相同，均为 $r/(a+2r)=1/(1+r)$。若把这一权重记为 $w$，最后一项的 Hessian 对角元为 $w-w^2=r/(1+r)^2$，两个非对角元为 $-w^2=-1/(1+r)^2$。因此

$$
D^2L_a(p_\star)=\frac1{(1+r)^2}
\begin{pmatrix}2r&-1\\-1&2r\end{pmatrix}.
$$

作用于 $(1,1)$ 得特征值 $(2r-1)/(1+r)^2$，作用于 $(1,-1)$ 得 $(2r+1)/(1+r)^2$。二者都正，因为 $r>1$。

</div>

<div data-mb-solution="sol-lyness-02-linearized-step" data-mb-for="lyness-02-linearized-step">

**2.3** 由式 (2.3) 与 $a+r_a=r_a^2$，

$$
DF_a(p_\star)=
\begin{pmatrix}0&1\\-1&1/r_a\end{pmatrix},\qquad
\det(\lambda I-DF_a(p_\star))=\lambda^2-\lambda/r_a+1 .
$$

判别式 $1/r_a^2-4<0$，所以根互为共轭。根的乘积为 $1$，故两根模长都为一。根的和为 $1/r_a$，所以每根的实部为 $1/(2r_a)$。

</div>

<div data-mb-solution="sol-lyness-02-period-denominator" data-mb-for="lyness-02-period-denominator">

**2.4** 由命题 1.2，五步后返回，所以 $5\omega_\ell=0$ 模 $1$。如果 $\omega_\ell=0$，整条等值线上的点都会固定，而唯一固定点在极小层上。因此 $\omega_\ell$ 只能属于 $\{1/5,2/5,3/5,4/5\}$。

对初值 $(1,2)$，依次记状态为 $p_0,\ldots,p_4$。习题 1.1 给出其正实坐标

$$
(1,2),\ (2,3),\ (3,2),\ (2,1),\ (1,1).
$$

在对数平面中，以 $p_\star$ 为原点看方向，因为 $1<r_a<2$，$p_0$ 在第二象限，$p_4$ 在第三象限，$p_3$ 在第四象限。$p_1,p_2$ 在第一象限，$p_1$ 在对角线以上，$p_2$ 在对角线以下。由等值线的射线参数化，从 $p_0$ 开始按正向遇到的顺序是 $p_4,p_3,p_2,p_1$。这些点在旋转坐标中等间距，因为五次迭代包含 $j/5$ 的全部余数。从 $p_0$ 一步到 $p_1$，在正向上跨过四个等间隔，因此这一层的角度为 $4/5$。

</div>

<div data-mb-solution="sol-lyness-02-dense-irrational-level" data-mb-for="lyness-02-dense-irrational-level">

**2.5** 给定 $\varepsilon>0$，选整数 $N$ 使 $1/N<\varepsilon$。圆周上 $0,\omega_\ell,\ldots,N\omega_\ell$ 的小数部分共有 $N+1$ 个且互异。按长度 $1/N$ 分成 $N$ 个区间，其中两个小数部分落在同一区间。将较大的减去较小的，得到 $\delta\in(0,1/N)$，它等于某个非零整数倍的 $\omega_\ell$ 模 $1$。取 $0,\delta,2\delta,\ldots,\lfloor 1/\delta\rfloor\delta$ 模 $1$，相邻间隙和最后回到 $0$ 的间隙都至多为 $\delta$。这些点都属于零点的双向轨道。任意初始相位的轨道是这条轨道的平移，因而也进入每段长度大于 $\varepsilon$ 的弧。经等值线的可逆圆周坐标拉回，得到稠密性。

</div>
