# 第一百一十章　环面对称 Kähler 势与矩坐标

Kähler 度量通常由复变量中的混合二阶导数描述，但当度量具有独立的环面对称性时，势只需要依赖各坐标的对数模长。此时复 Hessian 可以完全化成实凸函数的 Hessian，而梯度又成为一套新的空间坐标。在这些梯度坐标和原来的角度坐标中，Kähler 形式取极简单的标准表达，体积也变成实梯度映射的 Jacobian。这一转换在环面几何中尤其重要，能够把一部分复杂的复几何方程转化为可直接分析的实凸方程。

## 110.1　对数坐标中的实 Hessian

在 $(\mathbb C^*)^n$ 中写
$$
              z_j=e^{x_j/2+i\theta_j},\qquad
              x_j=\log|z_j|^2\in\mathbb R,\quad
              \theta_j\in\mathbb R/(2\pi\mathbb Z).
$$
设 $B\subset\mathbb R^n$ 是开凸域，$D_B=\{z:x(z)\in B\}$。对光滑实函数 $\phi:B\to\mathbb R$，定义环面对称势 $\Phi(z)=\phi(x(z))$。因 $\partial x_j=dz_j/z_j$，且在 $D_B$ 上 $\partial\bar\partial x_j=0$，
$$
              \frac{\partial^2\Phi}{\partial z_i\partial\bar z_j}
                      =\frac{\phi_{ij}(x)}{z_i\bar z_j}.
\tag{110.1}
$$
记 $H=(\phi_{ij})$ 为实 Hessian。复 Hessian 是 $H$ 通过可逆对角矩阵的合同变换，故 $\Phi$ psh 当且仅当 $H\ge0$，严格 psh 当且仅当 $H>0$。对光滑 $\phi$ 在凸域上，$H\ge0$ 与凸性等价；本章的严格正情形取明确的 $H>0$，比仅仅严格凸强（例如 $x^4$ 在原点的 Hessian 为零）。

更进一步，在局部角坐标中，$\partial x_j=\frac12dx_j+i\,d\theta_j$，$\bar\partial x_j=\frac12dx_j-i\,d\theta_j$。把它们代入 $\mathcal D\Phi$，纯 $dx\wedge dx$ 与纯 $d\theta\wedge d\theta$ 项都因 $\phi_{ij}=\phi_{ji}$ 的对称性消失，两个交叉项合并，得到
$$
       \omega_\Phi=\mathcal D\Phi
                 =\frac1{2\pi}\sum_{i,j=1}^n
                              \phi_{ij}(x)\,dx_i\wedge d\theta_j .
\tag{110.2}
$$
角度的微分在局部变化 $2\pi$ 周期代表时不变，因而这个形式可在整个环面对称域使用。

## 110.2　矩坐标与体积推前

现设 $H>0$。定义梯度坐标
$$
                       y=\nabla\phi(x).
$$
梯度映射在 $B$ 上单射：若 $x\ne x'$，沿包含在凸域内的线段积分，
$$
 (x-x')\cdot(\nabla\phi(x)-\nabla\phi(x'))
   =\int_0^1 (x-x')^T H(x'+t(x-x'))(x-x')\,dt>0 .
$$
又因为每一点的导数 $H$ 可逆，按逆函数定理，$\nabla\phi:B\to Y=\nabla\phi(B)$ 是到其开像的全局光滑微分同胚。这里没有预设开像 $Y$ 必凸；若额外需要在 $Y$ 上的线段凸性，必须另外验证。

以 $y_j=\phi_j$ 改写 (110.2)，得
$$
                 \omega_\Phi=\frac1{2\pi}\sum_{j=1}^n
                                             dy_j\wedge d\theta_j .
\tag{110.3}
$$
这使 $y$ 成为矩坐标：若角方向的周期 $1$ 生成向量取为 $2\pi\partial_{\theta_j}$，它与 $\omega_\Phi$ 的内乘为 $-dy_j$，即采用 $\iota_{X_j}\omega_\Phi=-dy_j$ 的 Hamilton 定义。不同的符号或角周期约定会改变矩坐标的符号、常数倍；此处固定为 (110.3)。

使用与复定向相符的交错坐标次序 $(x_1,\theta_1,\ldots,x_n,\theta_n)$，取外积的顶次形式（其对应的正测度写为普通坐标体积乘密度），
$$
                 \omega_\Phi^n=\frac{n!}{(2\pi)^n}
                                 \det H(x)\,dx\,d\theta .
\tag{110.4}
$$
若 $C\subset B$ 是 Borel 集，在所有角度上积分后，质量为 $n!\int_C\det H\,dx$。由于梯度是微分同胚，实变量换元给
$$
       \int_{\{x(z)\in C\}}\omega_\Phi^n
                              =n!\operatorname{Vol}_{\mathbb R^n}(\nabla\phi(C)).
\tag{110.5}
$$
而若用矩坐标 $y$ 的 Borel 集 $Q\subset Y$，其全部角度纤维上的质量恰为 $n!\operatorname{Vol}(Q)$。这与 (110.3) 直接计算一致。换句话说，体积的矩映射推前为 $n!$ 倍实 Lebesgue 测度。

## 110.3　Fubini–Study 形式的实单纯形

在 $\mathbb P^n$ 的标准仿射图并去掉所有坐标超平面，Fubini–Study 势用对数坐标表示为
$$
                         \phi(x)=\log(1+\sum_{j=1}^n e^{x_j}).
$$
记 $y_j=e^{x_j}/(1+\sum_i e^{x_i})$，以及 $y_0=1/(1+\sum_i e^{x_i})$。显然 $\sum_{j=0}^n y_j=1$，各 $y_j>0$，且 $\nabla\phi=(y_1,\ldots,y_n)$。Hessian 为
$$
                         H=\operatorname{diag}(y_j)-yy^T.
\tag{110.6}
$$
对 $v\ne0$，$v^THv=\sum_j y_j v_j^2-(\sum_j y_jv_j)^2$；这是在令 $v_0=0$ 后以 $y_0,\ldots,y_n$ 为概率权重的方差，因各权重均正，方差为零只可能所有 $v_j=0$。因此 $H$ 正定。

矩坐标的开像为
$$
                     Y=\{y_j>0,\ \sum_{j=1}^n y_j<1\},
\tag{110.7}
$$
因为任意这样的 $y$ 取 $x_j=\log(y_j/y_0)$ 即给梯度逆像。闭单纯形的 Euclidean 体积为 $1/n!$。由 (110.5)，整个稠密环面轨道的 $\omega_{\rm FS}^n$ 总质量为 $1$；补集是复坐标超平面的有限并，在光滑体积中零测，因此 $\int_{\mathbb P^n}\omega_{\rm FS}^n=1$。这也从实单纯形角度核对了第五十一章的归一化。在此例中，矩坐标的概率分布为单纯形上的统一分布（密度 $n!$），后来可用来直接积分某些环面对称势的变分量。

## 习题

<div data-mb-exercise="ch110-ex01">

**练习 110.1。** 在 $n=1$ 时取 $\phi(x)=x^2/2$，求其矩坐标 $y$、Kähler 形式与复 Hessian。说明为什么尽管角度变量周期化，矩坐标可在所有实数上取值。

</div>

<div data-mb-exercise="ch110-ex02">

**练习 110.2。** 设 $\phi(x)=\sum_j e^{a_j x_j}$，所有 $a_j>0$。求梯度映射的像以及实 Hessian。验证由 (110.1) 得到的势在 $(\mathbb C^*)^n$ 中严格 psh。

</div>

<div data-mb-exercise="ch110-ex03">

**练习 110.3。** 利用矩阵行列式引理，证明 (110.6) 的行列式为 $\prod_{j=0}^n y_j$。从此再检验梯度映射的 Jacobian 正性。

</div>

<div data-mb-exercise="ch110-ex04">

**练习 110.4。** 证明对常数 $a>0$，将 Fubini–Study 势乘以 $a$ 后，其矩坐标像为缩放 $a$ 倍的开单纯形，整个 $\mathbb P^n$ 的体积变为 $a^n$。

</div>

<div data-mb-exercise="ch110-ex05">

**练习 110.5。** 若从严格凸势 $\phi$ 改为 $\tilde\phi(x)=\phi(x)+b\cdot x+c$（$b\in\mathbb R^n,c\in\mathbb R$），求 Kähler 形式、矩坐标及矩像的变化。为什么这并不自动保证相同的势差可延拓至紧化的流形？

</div>

[本章习题解答](SOLUTIONS.md#第一百一十章)
