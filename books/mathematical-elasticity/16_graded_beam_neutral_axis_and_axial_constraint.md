# 第十六章　梁的哪一层不伸不缩，为什么不总在几何中线

一根均匀梁向一个方向弯曲时，上下两侧一边拉长、一边缩短，几何中线常常不伸不缩。若两层材料的弹性模量不同，让较硬的材料多拉长一点就要多付能量，中性轴于是会移动。更进一步，若两端的轴向位移已被固定，中性轴即使选对，某一截面的弯曲也可能通过总伸长约束影响整根梁。

## 16.1 先说明减成了一根什么样的梁

令 $x\in(0,L)$ 为轴向坐标，$z$ 为截面内沿弯曲方向的坐标。采用小变形 Euler–Bernoulli 运动学：在所考虑的弯曲平面内，位移为
$$
u_x(x,z)=u(x)-z\,w'(x),\qquad u_z(x,z)=w(x).
\tag{16.1}
$$
这个假设让截面只随中线转动，并使线性剪应变中的 $\partial_z u_x+\partial_xu_z$ 为零。轴向应变为 $e_0-z\kappa$，其中 $e_0=u'$、$\kappa=w''$。下文用有效轴向模量 $E(x,z)>0$ 写一维截面能；不把（16.1）当成已从一般三维边值问题证明的薄梁极限，也不处理厚梁中的剪切变形。

在位置 $x$ 的截面上记面积测度为 $dS_x$，并定义
$$
A=\int E\,dS_x,\qquad B=\int Ez\,dS_x,\qquad
D=\int Ez^2\,dS_x .
$$
只要截面上的正权 $E\,dS_x$ 没有集中在一个高度，$A>0$ 且其加权方差严格正。为使用后面的全梁积分，假定系数可测、有界，$A$ 与得到的中性轴刚度都具有正下界。

## 16.2 加权中性轴从配方直接出来

**命题 16.1（截面刚度与轴向力）。** 设 $z_*=B/A$，$D_*=D-B^2/A$。单位长度储能与对应的轴力、弯矩为
$$
\begin{aligned}
W(e_0,\kappa)&=\tfrac12 A(e_0-z_*\kappa)^2+\tfrac12D_*\kappa^2,\qquad
D_*=\int E(z-z_*)^2\,dS_x>0,\\
N&=Ae_0-B\kappa,\qquad M=D\kappa-Be_0 .
\end{aligned}
\tag{16.2}
$$
在 $N=0$ 的纯弯截面，线性应变为 $(z_*-z)\kappa$，而 $M=D_*\kappa$。

**证明。** 将 $\frac12\int E(e_0-z\kappa)^2\,dS_x$ 展开，得 $\frac12(Ae_0^2-2Be_0\kappa+D\kappa^2)$。配方即得第一个式子，展开加权平方验证 $D_*$，严格正来自截面高度不恒定。轴力和弯矩分别是 $W$ 对 $e_0,\kappa$ 的偏导；等价地，若 $\sigma=E(e_0-z\kappa)$，则这里的号数是 $N=\int\sigma\,dS_x$、$M=-\int z\sigma\,dS_x$。最后代入 $N=0$ 等价的 $e_0=z_*\kappa$。

例如单位宽度的两层截面在 $-1<z<0$ 有 $E=1$，在 $0<z<1$ 有 $E=3$。三项矩是 $A=4,B=1,D=4/3$，故纯弯中性轴为 $1/4$，向较硬那层移动；刚度为 $13/12$，并不是把几何中线误作中性轴时的 $4/3$。若更换截面高度的零点，$z_*$ 的数字会跟着平移，但 $\int E(z-z_*)^2\,dS_x$ 不变；它量的是各处距同一实际中性轴的加权平方距离。

## 16.3 固定两端伸长所增加的能量

**定理 16.2（轴向约束的全局修正）。** 给定曲率 $\kappa\in L^2(0,L)$，无分布轴向载荷，且固定总伸长 $\int_0^L e_0\,dx=\Delta$。在所有允许的轴向应变中，唯一极小者为
$$
e_0(x)=z_*(x)\kappa(x)+\frac{N}{A(x)},\qquad
N=\frac{\Delta-\int_0^L z_*\kappa\,dx}{\int_0^L A^{-1}\,dx},
\tag{16.3}
$$
最小总能量为
$$
\frac12\int_0^L D_*\,\kappa^2\,dx+
\frac{(\Delta-\int_0^L z_*\kappa\,dx)^2}{2\int_0^L A^{-1}\,dx}.
\tag{16.4}
$$

**证明。** 对任意允许的 $e_0$，令 $v=e_0-z_*\kappa$，则 $\int v=\Delta-\int z_*\kappa$。由加权 Cauchy–Schwarz，
$$
\left(\int_0^L v\,dx\right)^2\le
\left(\int_0^L Av^2\,dx\right)\left(\int_0^L A^{-1}\,dx\right).
$$
取等要求 $\sqrt A v$ 为 $1/\sqrt A$ 的常倍数，恰为 $v=N/A$；积分约束决定这个常数，又给出（16.4）。允许集合里确有这个应变，因为系数下界与有界性使 $v\in L^2$；令 $u(x)=u(0)+\int_0^x e_0$ 就得到满足端位移差的轴向位移。严格凸的平方项让极小应变唯一。由（16.2），同一个 $N$ 正是每个截面的轴力，故轴力沿梁恒定。

若轴向一端自由且无外加轴力，逐截面最小化可取 $N=0$ 并去掉第二项；若固定两端，只有当 $\Delta=\int z_*\kappa$ 时这项才自动消失。注意修正只依赖整梁的一个积分，却影响每个截面。因此在变截面或分层梁上，不应先逐截面宣布「无轴力」，再另外要求两个端点不移动。

## 继续阅读

- Maria Giovanna Mora、Stefan Müller，[Derivation of the nonlinear bending-torsion theory for inextensible rods by Gamma-convergence](https://www.mis.mpg.de/publications/preprint-repository/article/2002/issue-93)，处理从三维非线性能量严格降维的问题；它不同于本章先指定线性梁运动学再求截面积分的工作。

## 习题

[本章习题解答](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 对宽 $b$、厚 $h$、均匀模量 $E$ 的矩形截面，以几何中面为 $z=0$。求 $A,B,D_*$。宽度不变而厚度翻倍时，轴向刚度与弯曲刚度分别变多少？

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 对正文中单位宽度的两层截面，取纯弯曲率 $\kappa=2$、轴力为零。给出轴向中线应变、两层内的应力以及弯矩，直接核对轴力确为零。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 将截面参考高度从 $z$ 改为 $\widetilde z=z-c$，其中 $c$ 为常数。求变换后的 $e_0,B,D,z_*$，证明 $D_*$ 不变，并求相应弯矩变化。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 梁长 $L$，截面恒定且 $z_*\ne0$，两端的轴向位移差被固定为零。若曲率恒为 $\kappa_0$，求轴力和（16.4）比轴向自由时多出的能量。若改为满足 $\int_0^L\kappa=0$ 的非恒定曲率，又会怎样？

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 两段长度各为一，第一段 $A=2,z_*=0,D_*=2,\kappa=1$，第二段 $A=4,z_*=1/2,D_*=1,\kappa=2$。总伸长固定为零。求公共轴力、每段轴向应变与最小总能量。

</div>
