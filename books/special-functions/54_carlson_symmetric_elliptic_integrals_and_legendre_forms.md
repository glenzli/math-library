# 第五十四章　Carlson 对称椭圆积分与 Legendre 形式

前三类 Legendre 椭圆积分分别以振幅、椭圆参数和额外特征参数来表示，适合研究 Jacobi 振幅与各种实周期。但是某些恒等式和数值算法并不需要把所有参数区分成不同的几何角色。将积分变量换成非负实轴上的坐标，可以得到 Carlson 对称积分，其中三个平方根因子对称排列。这一形式同时容纳三种 Legendre 积分，并具有直接可见的齐次性和导数关系，为随后建立统一的倍换算法做好准备。

## 54.1 实参数域和三个对称积分

取 $x,y,z\ge0$，其中至多一个为零，另取 $q>0$。定义

$$
R_F(x,y,z)=\frac12\int_0^\infty
\frac{dt}{\sqrt{(t+x)(t+y)(t+z)}},
$$

$$
R_J(x,y,z,q)=\frac32\int_0^\infty
\frac{dt}{(t+q)\sqrt{(t+x)(t+y)(t+z)}}.
$$

在 $z>0$ 时定义 $R_D(x,y,z)=R_J(x,y,z,z)$。所有平方根取非负实支。因为最多一个平方根因子在零点消失，积分在零附近最多有 $t^{-1/2}$ 型奇性；$q>0$ 保证附加因子在此有界。在无穷远，$R_F$ 与 $R_J$ 的被积函数分别为 $O(t^{-3/2})$、$O(t^{-5/2})$，所以两者都收敛且为正。$R_F$ 和 $R_J$ 对前三个变量全对称；$R_D$ 的第三个变量还有附加有理因子，故只保证对前两个变量对称。

对任意 $\lambda>0$，以 $t=\lambda u$ 换元立即得到

$$
R_F(\lambda x,\lambda y,\lambda z)=\lambda^{-1/2}R_F(x,y,z),
$$

$$
R_J(\lambda x,\lambda y,\lambda z,\lambda q)=\lambda^{-3/2}R_J(x,y,z,q),
$$

$R_D$ 具有同样的 $-3/2$ 次齐次性。特别，对 $a>0$，

$$
R_F(a,a,a)=a^{-1/2},\qquad R_J(a,a,a,a)=R_D(a,a,a)=a^{-3/2}.
$$

这两个值由直接积分 $(t+a)^{-3/2}$ 和 $(t+a)^{-5/2}$ 得到，并确立了两个不同的归一化因子。

## 54.2 Legendre 三类不完全积分的统一变量代换

沿用第50、53章的参数记号，设 $0\le m<1$、$0\le\phi\le\pi/2$、$\nu\sin^2\phi<1$。定义

$$
F(\phi\mid m)=\int_0^\phi\frac{d\theta}{\sqrt{1-m\sin^2\theta}},\quad
E(\phi\mid m)=\int_0^\phi\sqrt{1-m\sin^2\theta}\,d\theta,
$$

$$
\Pi(\nu;\phi\mid m)=\int_0^\phi\frac{d\theta}{(1-\nu\sin^2\theta)\sqrt{1-m\sin^2\theta}}.
$$

对 $\phi>0$ 置 $s=\sin\phi$、$x=1-s^2$、$y=1-ms^2$、$q=1-\nu s^2$，并取积分变量

$$
u=\sin\theta,\qquad t=s^2/u^2-1.
$$

在 $0<\theta<\phi$ 内，$u=s/\sqrt{t+1}$、$du=-s\,dt/[2(t+1)^{3/2}]$，且 $\sqrt{1-u^2}=\sqrt{t+x}/\sqrt{t+1}$、$\sqrt{1-mu^2}=\sqrt{t+y}/\sqrt{t+1}$。翻转积分端点，得

$$
F(\phi\mid m)=sR_F(x,y,1).
$$

另外，第二类积分的被积函数是第一类的被积函数乘以 $1-mu^2$，而第三类的额外因子为

$$
\frac1{1-\nu u^2}=1+\frac{\nu s^2}{t+q}.
$$

所以同一个换元给

$$
E(\phi\mid m)=sR_F(x,y,1)-\frac{ms^3}{3}R_D(x,y,1),
$$

$$
\Pi(\nu;\phi\mid m)=sR_F(x,y,1)+\frac{\nu s^3}{3}R_J(x,y,1,q).
$$

当 $\phi=0$ 时三式按 $s=0$ 直接成立。$\phi=\pi/2$ 时可能出现 $x=0$，但 $y=1-m>0$、$q>0$，因此对称表示的收敛条件仍满足。这说明三类积分可在同一参数域内用相同数量结构组织，而不需要引入另外的复平方根分支。

## 54.3 完全积分和参数微分

在 $\phi=\pi/2$，把完全积分记成 $K(m),E(m),\Pi(\nu\mid m)$，则

$$
K(m)=R_F(0,1-m,1),\qquad
E(m)=R_F(0,1-m,1)-\frac m3R_D(0,1-m,1),
$$

$$
\Pi(\nu\mid m)=R_F(0,1-m,1)+\frac{\nu}{3}R_J(0,1-m,1,1-\nu).
$$

其中第三式要求 $\nu<1$。当 $x,y,z>0$，可直接对 $R_F$ 被积函数微分。例如在某个紧的正参数邻域，导数在零附近被常数控制，在无穷远被常数倍 $t^{-5/2}$ 控制。因此支配收敛给

$$
\frac{\partial R_F(x,y,z)}{\partial x}
=-\frac16R_J(x,y,z,x),
$$

关于 $y,z$ 的公式由对称性得出。齐次关系的微分给

$$
xR_J(x,y,z,x)+yR_J(x,y,z,y)+zR_J(x,y,z,z)=3R_F(x,y,z).
$$

另一个关系来自共同平移：把 $(x,y,z)$ 同时加上 $h$，则代入 $u=t+h$ 后，积分只改变下限。对 $h$ 在零处求导，

$$
(\partial_x+\partial_y+\partial_z)R_F(x,y,z)=-\frac1{2\sqrt{xyz}}.
$$

所以

$$
R_J(x,y,z,x)+R_J(x,y,z,y)+R_J(x,y,z,z)=\frac3{\sqrt{xyz}}.
$$

这两个恒等式都避开了分别求三个二次有理因子积分的工作。但推导假设参数严格为正；当 $x=0$ 等边界出现时，个别导数或相应第四参数为零的积分可能发散，不能直接把公式延到这个点。

## 54.4 习题

<div data-mb-exercise="ch54-ex01">

由定义证明 $R_F,R_J,R_D$ 的齐次性，推导其等参数值并核对归一化常数。

</div>

<div data-mb-exercise="ch54-ex02">

用 $t=s^2/\sin^2\theta-1$ 独立写出第一类不完全积分的换元全过程，说明在 $\phi=\pi/2$ 时仍然合法的原因。

</div>

<div data-mb-exercise="ch54-ex03">

在 $0<\phi\le\pi/2$ 及无极点的实参数域内，从第一类换元导出第二、第三类积分的公式。特别求 $\Pi(0;\phi\mid m)$ 与 $F(\phi\mid m)$ 的关系。

</div>

<div data-mb-exercise="ch54-ex04">

对严格正参数由积分微分求出 $\partial_xR_F$，再利用齐次性得到三个 $R_J$ 的加权恒等式。

</div>

<div data-mb-exercise="ch54-ex05">

用共同平移求出 $(\partial_x+\partial_y+\partial_z)R_F$。当 $x=y=z=a>0$ 时，用显式等参数公式复核相应的无权 $R_J$ 恒等式。

</div>

[本章习题解答](SOLUTIONS.md#第五十四章)
