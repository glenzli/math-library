# 第三十八章　把 Robin 边界移一点，边界上的弹性项也要怎样变

固定 Robin 系数时，移动一段边界不仅改变域内 Dirichlet 能量，也改变边界本身的面积、法向和特征函数在边界上的取值。如果只搬用固定边界情形的 Hadamard 公式，往往会漏掉一个曲率项。本章从归一化的 Rayleigh 商出发推导精确导数，用平移、放缩和一维问题作几种互相独立的核对。

## 38.1 固定 Robin 系数下的形状导数

设 $\Omega\subset\mathbb R^n$ 是有光滑边界的有界连通域，$n\ge2$，外法向为 $\nu$，Robin 系数 $\beta>0$ 固定。第一特征值和正特征函数满足

$$
-\Delta u=\lambda u,\qquad
\partial_\nu u+\beta u=0,\qquad
\int_\Omega u^2=1.
$$

该特征值为简单正特征值（参见[第 34 章](34_robin_first_eigenvalue_neumann_perturbation.md)的变分问题）。设 $F_t$ 是一族光滑环境微分同胚，$F_0=\mathrm{id}$，$\Omega_t=F_t(\Omega)$；初速度 $W$ 的法向分量为 $V=W\cdot\nu$。记均值曲率的迹为 $H=\operatorname{div}_{\partial\Omega}\nu$，在半径 $R$ 的球上 $H=(n-1)/R$。这里没有除以 $n-1$。

拉回到固定 $\Omega$ 后，Dirichlet 双线性型、Robin 边界型及质量型均依赖 $t$ 光滑。归一化的简单特征对局部可取光滑分支：特征方程和归一化条件对 $(u,\lambda)$ 线性化，其在 $u$ 正交补上的作用由第一、第二特征值之间的正谱隙保证可逆，沿 $u$ 的分量由归一化确定，故可用隐函数定理。以下在光滑数据下使用该分支；域内导数 $u'$ 表示固定空间点的 Euler 导数，而随边界移动的导数为 $u'+du(W)$。因形状导数不依赖边界的切向重新参数化，可取 $W=V\nu$ 于边界。

对能量式

$$
\lambda(t)=\int_{\Omega_t}|\nabla u_t|^2
+\beta\int_{\partial\Omega_t}u_t^2
$$

求导。体积分移动边界时出现一项 $\int_{\partial\Omega}|\nabla u|^2V$；边界面积元的导数为 $HV\,dS$（切向 Jacobian 的一阶导数即表面散度），边界函数值的导数为 $u'+V\partial_\nu u$。又归一化导数给

$$
2\int_\Omega uu'+\int_{\partial\Omega}u^2V=0.
$$

将 $\lambda$ 乘这条归一化导数从能量导数中减去，含 $u'$ 的项是

$$
2\left(
\int_\Omega\nabla u\cdot\nabla u'
+\beta\int_{\partial\Omega}uu'
-\lambda\int_\Omega uu'
\right)=0,
$$

恰由特征函数的弱方程取消。剩余项即

$$
\lambda'=\int_{\partial\Omega}
\left[|\nabla u|^2-\lambda u^2
+\beta(2u\partial_\nu u+Hu^2)\right]V\,dS .
$$

用 $\partial_\nu u=-\beta u$ 和梯度的法、切分解，得到 Robin 的 Hadamard 公式

$$
\boxed{
\lambda'=\int_{\partial\Omega}G V\,dS,\qquad
G=|\nabla_\tau u|^2-
(\lambda+\beta^2-\beta H)u^2 .
}
\tag{38.1}
$$

其中 $\nabla_\tau$ 是表面梯度。对于 $\beta>0$，括号中的曲率修正一般不可省略，也不能直接将固定 Dirichlet 的边界代价 $-(\partial_\nu u)^2$ 当作 $G$。

## 38.2 平移、放缩及等体积的驻点

平移不改变特征值。令 $W=b$ 为任意常向量，(38.1) 给边界向量恒等式

$$
\int_{\partial\Omega}G\nu\,dS=0.
\tag{38.2}
$$

不同形状上常数 $G$ 未必成立，但其合力在每个方向必须为零。

再令 $\Omega_t=(1+t)\Omega$。若先把区域按因子 $r$ 放大，变量代换给

$$
\lambda_1(\beta;r\Omega)=r^{-2}\lambda_1(r\beta;\Omega).
$$

注意右侧的 Robin 系数也乘 $r$。由[第 35 章](35_robin_spectral_parameter_concavity_and_dirichlet_limit.md)中参数导数 $\partial_\beta\lambda_1=\int_{\partial\Omega}u^2$，以及边界法向速度 $V=x\cdot\nu$，可得第二个核对式

$$
\boxed{
\int_{\partial\Omega}G(x\cdot\nu)\,dS
=-2\lambda+\beta\int_{\partial\Omega}u^2\,dS .
}
\tag{38.3}
$$

因 $\lambda=\int_\Omega|\nabla u|^2+\beta\int_{\partial\Omega}u^2$，右边严格负。它说明整体放大使首特征值下降；这不是任意两个嵌套 Robin 域的一般单调性结论。

体积导数为 $|\Omega|'=\int_{\partial\Omega}V$。在光滑等体积变形下，所有积分为零的 $V$ 都可实现为一阶法向速度，因此 (38.1) 给驻点条件：$G$ 必须沿整个边界为同一个常数。若只要求一阶驻点，并不需要假设此常数的符号。球上的第一特征函数因简单性、正性、旋转不变性而径向，故 $\nabla_\tau u=0$ 且 $H$、边界值均常数，球为驻点。它在各形变方向上的二阶性质留待下一章计算。

## 38.3 特征函数导数所满足的边值方程

为了计算二阶导数，需要知道 $u'$。对内部方程和归一化分别求导：

$$
(-\Delta-\lambda)u'=\lambda' u,\qquad
\int_\Omega uu'=-\tfrac12\int_{\partial\Omega}u^2V .
\tag{38.4}
$$

对边界方程，应同时求法向和函数值的随动导数。法向速度为 $V\nu$ 时，$\dot\nu=-\nabla_\tau V$（由法向与移动后的切向量正交求导），所以随动法向导数为 $\partial_\nu u'+V D^2u(\nu,\nu)-\nabla_\tau u\cdot\nabla_\tau V$。

Robin 条件的导数为

$$
\boxed{
(\partial_\nu+\beta)u'
=-V(u_{\nu\nu}+\beta\partial_\nu u)
+\nabla_\tau u\cdot\nabla_\tau V .
}
\tag{38.5}
$$

边界函数 $u|_{\partial\Omega}$ 的随动导数则是 $u'+V\partial_\nu u$，不同于 $u'$。两者混淆即会造成下一章特征值二阶导数中的符号错误。式 (38.4)、(38.5) 联同一阶形状导数给非齐次 Robin 问题，附加归一化条件排除加任意倍原特征函数的自由度。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 在平面上对任意域作刚性转动，证明 $\int_{\partial\Omega}G(Jx\cdot\nu)dS=0$，其中 $J$ 表示逆时针旋转直角的线性映射。解释它与 (38.2) 的联系。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 独立由 Rayleigh 商变量代换推导 $\lambda_1(\beta;r\Omega)=r^{-2}\lambda_1(r\beta;\Omega)$，然后由该式证明 $\frac d{dr}\lambda_1(\beta;r\Omega)|_{r=1}<0$。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 一维区间 $(-L,L)$ 的首 Robin 特征函数是 $u(x)=C\cos(kx)$，其中 $k\tan(kL)=\beta$。通过隐式求导证明
$$
\frac{d\lambda}{dL}=
-\frac{2k^2(k^2+\beta^2)}{\beta+L(k^2+\beta^2)}.
$$
再由归一化计算 $u(L)^2$，核对一维版 (38.1) 的两个端点贡献（无切向和曲率项）。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 对半径 $R$ 的平面圆盘，记首特征函数的边界值为 $U>0$，令 $c=\lambda+\beta^2-\beta/R$。利用 (38.1)、(38.3) 证明 $c>0$，而不直接调用 Bessel 函数不等式。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 设边界法向移动速度为 $V$。从 $u_{\nu\nu}+H\partial_\nu u+\Delta_{\partial\Omega}u=\Delta u$ 出发，把 (38.5) 的右边写成 $V$、$u$、边界梯度与表面 Laplace 算子的表达式；再将它与 $u$ 作边界内积，核对 (38.4) 的可解条件与 (38.1) 相同。

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)
