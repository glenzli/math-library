# 第三十九章　圆盘边界出现波纹时，Robin 首特征值的二阶代价是多少

圆盘在等面积变化下是一阶驻点，但驻点未必是极小形状。本章保留圆盘边界变形的每个 Fourier 模，求出二阶形状导数的系数，并证明正 Robin 系数下，除了平移方向以外，所有零均值形变的二阶代价均严格为正。整个结论来自可以独立检查的径向能量比较，不需要先假定圆盘全局最优。

## 39.1 变化边界上的首特征函数

固定 $\beta>0$、半径 $R>0$ 的圆盘 $B_R$。记 $\lambda=k^2$、$U=u(R)>0$、$\kappa=1/R$，由[上一章](38_robin_hadamard_shape_derivative_and_scaling.md)知 $u$ 径向且

$$
c=\lambda+\beta^2-\beta\kappa>0,\qquad G=-cU^2.
$$

沿边界法向速度 $V(\theta)$ 任取一个光滑零均值函数，即 $\int_0^{2\pi}V\,d\theta=0$；因 $G$ 为常数，$\lambda'=0$。从 $u_{rr}+\kappa u_r=-\lambda U$ 和 $u_r(R)=-\beta U$ 得 $u_{rr}(R)+\beta u_r(R)=-cU$。于是 (38.4)、(38.5) 简化为

$$
\begin{cases}
(-\Delta-\lambda)u'=0 & \text{于 }B_R,\\
(\partial_r+\beta)u'=cUV & \text{于 }\partial B_R,\\
\displaystyle\int_{B_R}uu'=0 .
\end{cases}
\tag{39.1}
$$

由于右侧零均值，与第一特征函数的相容性成立。由旋转对称性，问题可按角向 Fourier 模分别求解。

对整数 $m\ge1$，设 $f_m(r)$ 是正则的径向解，满足

$$
-f_m''-\frac1r f_m'+\frac{m^2}{r^2}f_m=\lambda f_m,\qquad
f_m(R)=1.
\tag{39.2}
$$

此解是 $J_m(kr)/J_m(kR)$，其中 $J_m$ 为第一类 Bessel 函数。这里 $\lambda$ 严格小于圆盘的第一 Dirichlet 特征值：有限 $\beta$ 时 Robin 变分空间包含 Dirichlet 空间，若两首值相等，则正 Dirichlet 第一特征函数也必须满足 Robin 条件，其零边界值又迫使零法向导数，与正解的 Hopf 边界引理冲突。因此不存在同能量的非零零边界解，(39.2) 唯一存在，Bessel 分母非零。

定义径向 Robin 边界乘子

$$
D_m=f_m'(R)+\beta.
\tag{39.3}
$$

如果 $V$ 是一个纯 $m$ 次角向模，(39.1) 的解就是 $u'(r,\theta)=(cU/D_m)f_m(r)V(\theta)$。在边界上的随动函数值为

$$
\dot u=U(c/D_m-\beta)V.
\tag{39.4}
$$

下面不拿 Bessel 的零点次序作先决条件，而直接建立这些乘子的严格排序。

## 39.2 角向乘子随频率严格递增

对实径向函数 $f(R)=1$、有限相应能量，定义

$$
E_m(f)=\int_0^R
\left[f'(r)^2+\frac{m^2}{r^2}f(r)^2-\lambda f(r)^2\right]r\,dr .
$$

因 $\lambda$ 低于首 Dirichlet 特征值，此泛函在任一固定迹的仿射空间上严格凸、强制于差函数的能量范数。它的唯一极小点即 (39.2)，积分分部给

$$
E_m(f_m)=R f_m'(R)=R(D_m-\beta).
\tag{39.5}
$$

可直接在二维 Dirichlet 能量空间的第 $m$ 个角向子空间中证明这个等式，中心 $r=0$ 无额外边界项，正则解行为 $O(r^m)$。

对 $m\ge1$，以 $f_m(r)\cos(m\theta)$ 为试探函数，从第一 Robin 特征值的变分最小性得 $E_m(f_m)+R\beta\ge0$。若等号成立，该非径向函数也达第一特征值，与第一特征值的简单性矛盾。故 $D_m>0$。

当 $m'>m\ge1$ 时，以 $f_{m'}$ 为 $E_m$ 的试探函数合法（有限能量空间相同），并且

$$
E_{m'}(f_{m'})
=E_m(f_{m'})+(m'^2-m^2)\int_0^R f_{m'}^2/r
>E_m(f_m).
$$

最后一个严格性来自 $f_{m'}(R)=1$ 的非零迹。由 (39.5) 即 $D_{m'}>D_m$。

特别地，沿 $x$ 方向平移圆盘，Euler 导数 $u'=-u_r(r)\cos\theta$，法向速度 $V=\cos\theta$。边界值 $u'(R)=\beta U\cos\theta$；与 (39.1) 的纯一阶模解比较，得到精确关系

$$
\boxed{D_1=c/\beta,\qquad D_m>D_1>0\quad(m>1).}
\tag{39.6}
$$

这条恒等式同时核对了形状导数的边界条件和其中的曲率符号。

## 39.3 等面积二阶导数的 Fourier 对角式

因为 $G=-cU^2$ 为常数，引入拉格朗日泛函 $\mathcal L(\Omega)=\lambda_1(\beta;\Omega)+cU^2|\Omega|$，其中系数固定为初始圆盘处的值。其一阶导数在圆盘对所有法向速度为零。对沿固定体积的真实光滑变形，$\lambda''=\mathcal L''$。在驻点处对 $\mathcal L'=\int_{\partial\Omega}(G+cU^2)V$ 求导，涉及 $V$ 的加速度和面积元素导数的项皆乘零，因而只剩 $\int_{\partial B_R}\dot G V\,ds$。

圆盘上的边界梯度为零，所以 $|\nabla_\tau u|^2$ 的一阶导数为零。曲率（外法向为正）的随动导数为 $\dot H=-\partial_s^2 V-\kappa^2 V$，其中 $s=R\theta$ 是弧长参数。此式也可由曲线切向导数与法向正交关系推出：若 $T$ 是单位切向，$dT/ds=-\kappa\nu,\ d\nu/ds=\kappa T$，则 $\dot T=(\partial_s V)\nu,\ \dot\nu=-(\partial_s V)T$，线元的相对导数是 $\kappa V$，对 $d\nu/ds=\kappa T$ 求导便得上述曲率公式。

因 $\lambda'=0$，直接微分 $G$ 得

$$
\dot G=\beta U^2\dot H-2cU\dot u.
$$

对于纯 $m$ 次模，代入 (39.4)，且 $\partial_s^2V=-m^2V/R^2$，故

$$
\boxed{
\lambda''=U^2\gamma_m\int_{\partial B_R}V^2\,ds,\qquad
\gamma_m=\frac{\beta(m^2-1)}{R^2}
+2c\left(\beta-\frac c{D_m}\right).
}
\tag{39.7}
$$

对一般零均值光滑 $V$，按 $V=\sum_{m\ge1}V_m$ 作正交实 Fourier 分解，由 (39.1) 的线性性及旋转对称性，二阶形式对角化为

$$
\lambda''=U^2\sum_{m\ge1}\gamma_m
\int_{\partial B_R}V_m^2\,ds .
\tag{39.8}
$$

由 (39.6) 和 $c,\beta>0$，一阶模 $\gamma_1=0$ 与平移相符，且每个 $m\ge2$ 有

$$
\gamma_m>\frac{\beta(m^2-1)}{R^2}>0.
$$

因此任意不纯为平移的非零零均值速度都具有严格正的等面积二阶形状导数，并且在剔除平移后有一阶 Sobolev 型强制下界。这里证明的是在圆盘的光滑等面积二阶性质；要由它推出一个给定函数空间拓扑下的严格局部极小性，还须对高阶余项建立一致控制，而全局 Faber–Krahn 型结论更不是 (39.8) 本身直接给出。

## 39.4 高频下曲率项占主要地位

可以进一步检查 (39.8) 的收敛性和高频行为。设 $m$ 大到 $m^2>\lambda R^2$，则对固定迹径向函数有

$$
E_m(f)\ge(1-\lambda R^2/m^2)E_m^{(0)}(f),
$$

其中 $E_m^{(0)}$ 是令 $\lambda=0$ 的径向能量。后者极小点 $f=(r/R)^m$，极小值为 $m$；也可由平方完成 $\int_0^R (f'-mf/r)^2r$ 直接核对。使用同一试探函数作上界，得到

$$
m-\frac{\lambda R^2}{m}\le R(D_m-\beta)
\le m-\frac{\lambda R^2}{2(m+1)} .
$$

故 $D_m=m/R+\beta+O(m^{-1})$。从 (39.7) 读出

$$
\gamma_m=\frac{\beta m^2}{R^2}
+\left(2c\beta-\frac{\beta}{R^2}\right)+O(m^{-1}).
$$

所以高频边界波纹引起的二阶代价主要由 Robin 边界项的曲率变化提供，而边界特征函数的耦合修正只贡献一个有界的低阶项；(39.8) 对光滑速度绝对收敛。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 直接把径向特征函数的微分方程求一次导数，证明 $f_1(r)=-u_r(r)/(\beta U)$ 满足 (39.2)，并独立核对 $D_1=c/\beta$。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 对速度 $V(\theta)=A\cos(m\theta)+B\sin(m\theta)$、$m\ge2$，计算其对应的 $\lambda''$ 并给出只使用 $\beta,R,U,m,A,B$ 的严格正下界（假设 $A^2+B^2>0$）。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 在极坐标定义边界 $r_t(\theta)=R+t\cos(m\theta)+t^2W/2+O(t^3)$，其中 $W$ 为常数。令面积的二阶变化为零，求 $W$，并解释为何二阶拉格朗日方法中不需要独立计算 $W$。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 直接计算试探函数 $(r/R)^m$ 的 $E_m$，并用 $\lambda>0$ 和高频下界证明 (39.4) 中的 $\dot u/V$ 随 $m\to\infty$ 趋于 $-\beta U$。此结论是什么意思？

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 若零均值速度还与 $\cos\theta,\sin\theta$ 正交，证明
$$
\lambda''\ge \frac{3\beta U^2}{4}\int_{\partial B_R}|\partial_sV|^2\,ds.
$$
再证明所有非零合格速度的严格性，并解释它为何还不自动包含关于有限形变的全局最优性陈述。

</div>

[查看本章题解](SOLUTIONS.md#第三十九章)
