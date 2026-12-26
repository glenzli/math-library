# 第一章　球面上的电通量怎样决定外部度量

取一叠面积半径不同的球面。如果这些球之间没有电荷源，穿过各球面的有号电通量相同。可是固定通量的电场会随球面大小改变，它的径向应力和切向应力也不同。本章先在球对称度量中算出 Maxwell 通量，再把应力代入 Einstein 方程。径向和时间方向两式决定度量，角方向的式子还要用同一组符号逐项核对。

## 1.1　约定、面积半径与电荷

取 $G=c=1$，度量号差 $(-+++)$，曲率约定为

$$
R^\rho{}_{\sigma\mu\nu}
=\partial_\mu\Gamma^\rho_{\nu\sigma}-\partial_\nu\Gamma^\rho_{\mu\sigma}
+\Gamma^\rho_{\mu\lambda}\Gamma^\lambda_{\nu\sigma}
-\Gamma^\rho_{\nu\lambda}\Gamma^\lambda_{\mu\sigma},
\qquad R_{\sigma\nu}=R^\rho{}_{\sigma\rho\nu}.
$$

记 $G_{\mu\nu}=R_{\mu\nu}-Rg_{\mu\nu}/2$。使用含 $4\pi$ 的电磁归一化，在无电流和其他物质的区域，方程为

$$
dF=0,\qquad d{*F}=0,\qquad
G_{\mu\nu}=8\pi T_{\mu\nu},\qquad
T_{\mu\nu}=\frac1{4\pi}
\left(F_{\mu\alpha}F_\nu{}^\alpha-\frac14 g_{\mu\nu}F_{\alpha\beta}F^{\alpha\beta}\right).
\tag{1.1}
$$

在球对称静态区内，令由球面积 $4\pi r^2$ 定义的 $r>0$ 本身作为坐标，作假设

$$
g=-e^{2\psi(r)}f(r)\,dt^2+f(r)^{-1}\,dr^2+r^2d\Omega^2,\qquad
F=\mathcal E(r)e^{\psi(r)}\,dr\wedge dt,\qquad f(r)>0 ,
\tag{1.2}
$$

其中 $d\Omega^2=d\theta^2+\sin^2\theta\,d\phi^2$，电场取纯径向且无磁荷。设正向正交余标架为

$$
e^0=e^\psi\sqrt f\,dt,\quad e^1=f^{-1/2}dr,\quad
e^2=r\,d\theta,\quad e^3=r\sin\theta\,d\phi .
$$

由 Lorentz 号差，$*(e^0\wedge e^1)=-e^2\wedge e^3$，而 $F=-\mathcal E e^0\wedge e^1$。故 $*F=\mathcal E r^2\sin\theta\,d\theta\wedge d\phi$。第一条 Maxwell 方程直接成立，第二条要求 $(r^2\mathcal E)'=0$；有号的常数是

$$
Q=\frac1{4\pi}\int_{S_r^2}*F,\qquad \mathcal E=\frac Q{r^2}.
\tag{1.3}
$$

在正交标架中 $F_{\alpha\beta}F^{\alpha\beta}=-2\mathcal E^2$，应力张量的混合分量为

$$
8\pi T^\mu{}_\nu
=\frac{Q^2}{r^4}\operatorname{diag}(-1,-1,1,1).
\tag{1.4}
$$

例如 $T_{00}$ 与 $T_{11}$ 在正交标架中分别为 $\mathcal E^2/(8\pi)$ 和 $-\mathcal E^2/(8\pi)$；升起一个时间指标使 $T^0{}_0$ 带负号。这个对角混合张量在 (1.2) 的坐标标架中有相同的对角值。

## 1.2　直接算出时间、径向与角分量

写 $A=\psi+\frac12\log f$、$B=-\frac12\log f$，以撇号表示 $r$ 导数。与径向有关的连接系数为

$$
\Gamma^t_{tr}=A',\quad
\Gamma^r_{tt}=e^{2(A-B)}A',\quad
\Gamma^r_{rr}=B',\quad
\Gamma^r_{\theta\theta}=-rf,\quad
\Gamma^r_{\phi\phi}=-rf\sin^2\theta,\quad
\Gamma^\theta_{r\theta}=\Gamma^\phi_{r\phi}=1/r .
$$

此外有单位球面的 $\Gamma^\theta_{\phi\phi}=-\sin\theta\cos\theta$ 与 $\Gamma^\phi_{\theta\phi}=\cot\theta$，下标可交换。令 $J=A''+(A')^2-A'B'$。代入曲率公式，时间分量的缩并为

$$
R_{tt}
=(e^{2(A-B)}A')'
+e^{2(A-B)}A'(A'+B'+2/r)
-2e^{2(A-B)}(A')^2
=e^{2(A-B)}(J+2A'/r).
$$

径向分量的缩并是

$$
R_{rr}
=B''-(A'+B'+2/r)'
+B'(A'+B'+2/r)-(A')^2-(B')^2-2/r^2
=-J+2B'/r .
$$

角分量中，球面的贡献 $\csc^2\theta-\cot^2\theta$ 等于 $1$。加上径向项，有 $R_{\theta\theta}=1-f-rf'-rf(A'+B')=1-f+rf(B'-A')$，而 $R_{\phi\phi}=\sin^2\theta R_{\theta\theta}$。升起一个指标、取迹并扣除迹项，得到

$$
\begin{aligned}
G^t{}_t&=\frac{f-1}{r^2}+\frac{f'}r,\\
G^r{}_r&=G^t{}_t+\frac{2f\psi'}r,\\
G^\theta{}_\theta&=G^\phi{}_\phi=f\left(J+\frac{A'-B'}r\right).
\end{aligned}
\tag{1.5}
$$

球对称与静态反射对称使其他混合分量为零。

## 1.3　求解径向方程并核对角方程

**定理 1.1（静态球对称电真空）。** 在 (1.2) 的连通静态区上，若满足 (1.1)，常数重标定 $t$ 后有

$$
\psi=0,\qquad f(r)=1-\frac{2M}{r}+\frac{Q^2}{r^2},\qquad
F=\frac{Q}{r^2}\,dr\wedge dt .
\tag{1.6}
$$

反过来，对任意常数 $M,Q$，这些表达式在 $f>0$ 的区间都满足全部方程。这是这里所用的 Reissner–Nordström 形式。

**证明。** 因为 (1.4) 的时间和径向混合应力相等，(1.5) 给出 $2f\psi'/r=0$。由 $f>0$，$\psi$ 为常数，改变量 $t$ 可令其为零。时间方程化为

$$
(rf)'=1-\frac{Q^2}{r^2},
$$

积分后令积分常数为 $-2M$，即得 (1.6)。此时 $A=-B=\frac12\log f$，所以 $J=f''/(2f)$，角分量为 $f''/2+f'/r$。代入 $f$，有

$$
\frac{f''}{2}+\frac{f'}r
=\left(-\frac{2M}{r^3}+\frac{3Q^2}{r^4}\right)
+\left(\frac{2M}{r^3}-\frac{2Q^2}{r^4}\right)
=\frac{Q^2}{r^4},
$$

正好等于 (1.4) 的角分量，反向代入也验证了两条 Maxwell 方程。$\square$

在这个归一化下，若区间延伸到无穷远，则 $g(\partial_t,\partial_t)\to-1$。本定理从可用作坐标的面积半径与静态形式 (1.2) 出发。[第二章](02_ingoing_null_coordinates_and_horizons.md)会以另一组坐标分析 $f=0$。[Tong，《General Relativity》，第 6.2 节](https://davidtong.org/teaching/general-relativity/grhtml/S6)

## 习题

<div data-mb-exercise="maxwell-flux-from-coordinate-divergence">

**1.1　由坐标散度重新求电荷。** 在还没有令 $\psi=0$ 的 (1.2) 中，计算 $\sqrt{|\det g|}$ 和 $F^{rt}$。用 $\partial_r(\sqrt{|\det g|}F^{rt})=0$ 再推一次 (1.3)，并说明 $\psi$ 的因子怎样消去。

</div>

<div data-mb-exercise="electric-stress-tension-and-curvature">

**1.2　电场的径向张力。** 从正交标架中的 $F$ 求能量密度、径向和切向压力，验证 $T^\mu{}_\mu=0$。再用 Einstein 方程求 $R$ 与 $R_{\mu\nu}R^{\mu\nu}$。

</div>

<div data-mb-exercise="electrovac-mass-function-and-asymptote">

**1.3　把径向方程写成质量函数。** 定义 $m(r)=\frac r2(1-f(r))$。由时间方程求 $m'$ 与 $m(r)$，并用 $M=3,Q=2$ 算 $m(4)$。

</div>

<div data-mb-exercise="angular-equation-from-radial-component">

**1.4　用一个导数连接角方程。** 在 $\psi=0$ 时，由 (1.5) 证明 $(r^2G^t{}_t)'=2r G^\theta{}_\theta$。若已知 $G^t{}_t=-Q^2/r^4$，独立求出 $G^\theta{}_\theta$。

</div>

<div data-mb-exercise="dyonic-field-geometry-from-flux">

**1.5　同时加入一个磁通量。** 对 (1.2) 的电场加上 $P\sin\theta\,d\theta\wedge d\phi$，其中 $P$ 是常数。用正交余标架验证两条 Maxwell 方程和磁通量，再求混合应力及 $f$ 中的电荷平方项。

</div>

[查看习题解答](SOLUTIONS.md#第一章)
