# 第四十章　圆盘的首 Dirichlet 特征值在等面积变化下怎样产生精确的 Fourier 二阶代价

圆盘不仅在给定面积时使第一 Dirichlet 特征值最小；它的每一种边界起伏还具有不同的局部频谱代价。上一章分析 Robin 边界时，二阶式中有一个显式的曲率项；固定值的 Dirichlet 边界则把主要代价转入特征函数的法向导数变化。我们将直接展开新的边界条件，得到由 Bessel 函数给出的乘子，再用径向能量判据证明平移恰是零方向，以及高频代价为什么与频率成一次量级。

## 40.1 单位圆盘、形变和特征函数归一化

令 $B=\{x\in\mathbb R^2:|x|<1\}$，$\lambda=\lambda_1(B)$。取唯一归一化的正首特征函数 $u$，即

$$
-\Delta u=\lambda u\ \text{于 }B,\quad u=0\ \text{于 }\partial B,\qquad
\int_B u^2=1.
$$

由旋转对称及首特征值简单性，$u$ 必径向。设 $j=j_{0,1}$ 是 $J_0$ 的第一正零点，则 $\lambda=j^2$，$u(r)=aJ_0(jr)$ 且 $a>0$。由 Hopf 引理边界法向导数严格负，记 $\beta=-u_r(1)>0$。取整体缩放 $B_R$，有 $\lambda_1(B_R)=R^{-2}\lambda$。在 $R=1$ 对半径求导，再用[第七章的 Hadamard 公式](07_hadamard_variation_of_first_dirichlet_eigenvalue.md)，得到

$$
-2\lambda=-\int_{\partial B}\beta^2\,ds=-2\pi\beta^2
\quad\Longrightarrow\quad
\boxed{\beta^2=\lambda/\pi.}
\tag{40.1}
$$

考虑光滑径向图变形 $r_t(\theta)=1+t\rho(\theta)+t^2\kappa(\theta)/2+O(t^3)$，其中 $\rho,\kappa$ 是实光滑周期函数。沿严格固定面积的路径，或者仅要求面积到二阶保持的路径，由 $|\Omega_t|=\frac12\int r_t^2d\theta$ 得

$$
\int_0^{2\pi}\rho\,d\theta=0,\qquad
\int_0^{2\pi}(\rho^2+\kappa)\,d\theta=0.
\tag{40.2}
$$

一阶 Hadamard 形式为 $-\beta^2\int\rho=0$。因此所有这样的路径在基准圆盘上一阶驻定，但这尚不能读出变形代价。

## 40.2 二阶边界条件的严格展开

设 $u_t$ 为随域变化的正首 Dirichlet 特征函数，每刻在 $\Omega_t$ 上作 $L^2$ 归一化，$\lambda_t$ 为其特征值。对固定光滑路径可用一族光滑微分同胚 $T_t:B\to\Omega_t$ 拉回特征问题（在圆周邻域按径向变形，向圆心光滑截断）。拉回的椭圆算子及归一化条件各阶随 $t$ 光滑；在简单首特征值处，对特征函数和特征值作联合隐函数求解的线性化可逆：零边界条件下 $-\Delta-\lambda$ 在 $u$ 的正交补可逆，归一化条件确定沿 $u$ 的分量，而未知特征值的变化负责消掉右边的 $u$ 分量。再由椭圆正则性，在充分高的空间正则范数下得到两次可微的拉回特征函数。于是 Euler 形状导数（在旧域固定空间点求导）$v=\partial_tu_t|_0$、$w=\partial_t^2u_t|_0$ 在内部定义，并由拉回转移和链式法则光滑延至边界。本节的导数计算只对固定光滑路径成立，并不宣称一个对所有高频路径一致的余项界。

在内部两次微分方程，用 $\lambda'_0=0$，

$$
(-\Delta-\lambda)v=0,\qquad
(-\Delta-\lambda)w=\lambda''_0 u.
\tag{40.3}
$$

一次微分归一化积分（边界上 $u=0$）给 $\int_B uv=0$。对边界条件 $u_t(r_t(\theta),\theta)=0$ 作链式微分：

$$
v(1,\theta)=-\rho u_r(1)=\beta\rho,
$$

$$
w(1,\theta)=-2\rho v_r(1,\theta)-\kappa u_r(1)-\rho^2u_{rr}(1).
\tag{40.4}
$$

由径向方程 $u_{rr}+u_r/r=-\lambda u$ 及 $u(1)=0$，有 $u_{rr}(1)=\beta$。将 $w$ 的内部方程与 $u$ 积分作 Green 恒等式，利用 $(-\Delta-\lambda)u=0,u|_{\partial B}=0$，得到

$$
\lambda''_0=\int_Bu(-\Delta-\lambda)w
=\int_{\partial B}w\,u_r\,ds.
$$

代入 (40.4)、$u_r=-\beta$ 和 (40.2) 的二阶面积条件，

$$
\boxed{\lambda''_0
=2\beta\int_0^{2\pi}\rho\,v_r(1,\theta)\,d\theta
+2\beta^2\int_0^{2\pi}\rho^2\,d\theta.}
\tag{40.5}
$$

可见加速项 $\kappa$ 只通过面积条件中的均值传入，并最终消失，剩余的二阶式只依赖一阶速度。若仅有一阶面积约束而未补二阶面积项，最后的常数乘子将不是这里的二倍。

## 40.3 Fourier 分解与角向 Bessel 乘子

写 $\rho=\sum_{m\ge1}\rho_m$，其中 $\rho_m$ 是实函数在 $\cos m\theta,\sin m\theta$ 空间上的投影。平均值零排除了 $m=0$。对纯 $m$ 次模，(40.3) 中 $v$ 的相应径向函数是

$$
v_m(r,\theta)=\beta f_m(r)\rho_m(\theta),\qquad
f_m(r)=\frac{J_m(jr)}{J_m(j)}.
\tag{40.6}
$$

这里 $J_m(j)\ne0$ 的证明不需要假设全部 Bessel 零点次序：若非零的正则角向解 $J_m(jr)\cos m\theta$ 在边界为零，它就是特征值 $\lambda$ 的一个非径向特征函数，与首特征值简单性矛盾。更进一步，$J_m(jr)$ 在 $0<r\le1$ 保持正号，因为若先在内部半径 $r_0<1$ 为零，则成为半径 $r_0$ 圆盘上特征值 $\lambda$ 的 Dirichlet 特征函数，与该小圆盘首值 $\lambda/r_0^2>\lambda$ 矛盾；靠近原点由 Bessel 级数首项为正。各非零模由此唯一给出；可能加上径向同质 Dirichlet 解 $cu$ 的自由度已由 $\int uv=0$ 消去。

记边界导数乘子

$$
\tau_m=f_m'(1)=jJ_m'(j)/J_m(j),\qquad m\ge1.
$$

则 (40.5) 与 Fourier 正交性给

$$
\boxed{\lambda''_0
=2\beta^2\sum_{m\ge1}(1+\tau_m)
\int_0^{2\pi}\rho_m(\theta)^2\,d\theta.}
\tag{40.7}
$$

无穷多模的求和可通过平滑速度的谱展开理解；因每个径向乘子为至多线性增长（下节证明），和绝对收敛，也可从三角多项式速度逼近得到。由 $J'_1(j)=J_0(j)-J_1(j)/j=-J_1(j)/j$，有 $\tau_1=-1$，故平移模的系数零。这与将整圆盘平移而不改变特征值的精确不变性一致。

## 40.4 正定性与高频权重

对 $m\ge1$ 定义径向能量

$$
E_m(f)=\int_0^1\left(r f'^2+\frac{m^2}{r}f^2-\lambda r f^2\right)dr,\qquad f(1)=1.
$$

其空间为在相应角向模式具有有限 $H^1$ 能量的实径向函数。零边界的非零角向函数的 Rayleigh 值严格大于 $\lambda$：在闭角向子空间上存在达到最低值的函数（紧嵌入），若值等于首特征值，便违反简单性。故 $E_m$ 在固定迹仿射空间严格凸且对零迹差强制，唯一极小点为 (40.6)。从径向方程积分分部得 $\tau_m=E_m(f_m)$（中心附近 $f_m=O(r^m)$，端点项趋零）。

对 $m'>m\ge1$，把 $f_{m'}$ 代入 $E_m$ 有

$$
E_{m'}(f_{m'})=E_m(f_{m'})+(m'^2-m^2)\int_0^1 f_{m'}^2/r>\tau_m.
$$

严格性来自边界值一使后一积分正，且前一项至少为极小值 $\tau_m$。因此 $\tau_m$ 随 $m$ 严格增加，$\tau_1=-1$ 推出 $1+\tau_m>0$ 对所有 $m\ge2$。平移以外所有零均值速度均有严格正二阶代价。

高频估计同样来自能量。用 $f(r)=r^m$ 作试探得 $\tau_m\le m-\lambda/(2m+2)<m$。当 $m>j$，令 $a=\sqrt{m^2-\lambda}>0$；由 $r\le1$ 得

$$
E_m(f_m)\ge\int_0^1\left(r f_m'^2+\frac{a^2}{r}f_m^2\right)dr
=\int_0^1 r\left(f_m'-\frac{a f_m}r\right)^2dr+a,
$$

因为交叉项的积分补回 $a(f_m(1)^2-f_m(0)^2)=a$。因此

$$
\sqrt{m^2-\lambda}\le\tau_m\le m-\lambda/(2m+2)
\qquad(m>j).
\tag{40.8}
$$

这给 $\tau_m=m-O(m^{-1})$，且特别有 $1+\tau_m$ 与 $1+m$ 在 $m\ge2$ 上双边可比（有限低模用严格正性补足统一常数）。故这个约束 Hessian 在排除常数模和平移模后，控制的是周期边界函数的 $H^{1/2}$ 范数平方（Fourier 权是 $(1+m^2)^{1/2}$），而不是更强的 $H^1$ 范数平方。

该结论是沿每一固定光滑变形的二阶信息。若要由 Hessian 的正性推出某个无限维邻域中严格的有限变形稳定性，还须以相应范数控制形状余项。这里也没有把 Robin Hessian 的高频二次罚分直接移植到 Dirichlet 问题；两类边界条件的高频 Hessian 确实不同。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 取 $\rho(\theta)=\cos2\theta$。用常数二阶校正构造固定面积到二阶的极径，求首 Dirichlet 特征值的二阶导数表达式。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 将单位圆盘平移 $(t,0)$，求极径 $\rho$ 与 $\kappa$。验证二阶面积关系，并核对 (40.7) 的特征值二阶导数。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 用 Bessel 递推关系 $J_{m+1}(j)=2mJ_m(j)/j-J_{m-1}(j)$，从 $J_0(j)=0$ 算出 $\tau_2$ 的精确表达。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 从径向能量直接证明上界 $\tau_m\le m-\lambda/(2m+2)$；在 $m>j$ 时证明下界，并据此推出 $m-\tau_m=O(m^{-1})$。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 若取 $\rho=\cos(m\theta)$（$m\ge2$），其均方固定不变，说明 Dirichlet Hessian 与 $\int|\rho'|^2$ 的比值为何趋零。此结果与正定性是否矛盾？

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
