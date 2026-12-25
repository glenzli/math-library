# 第一百一十一章　Legendre 变换如何线性化环面对称测地线

第一百零六章的 Kähler 势测地线方程虽然有漂亮的齐次 Monge–Ampère 表述，但对势仍然是非线性的。在环面对称模型中，势的 Hessian 只取决于实对数坐标，可以进一步改用梯度的反函数，并取 Legendre 对偶势。本章推导一个重要的转换：在矩像固定并具有严格正 Hessian 的情形，原来的非线性测地线方程恰好变成对偶势关于时间的二阶导数为零。利用射影空间上的显式势，我们还可以构造真正位于紧流形上的光滑测地线，并计算它们的速度。

## 111.1　固定矩像上的对偶势

继续第一百一十章的记号，设 $\phi(t,x)$ 是光滑实函数，$x\in B\subset\mathbb R^n$ 为开凸域，时间 $t$ 在一个区间内。假设每个 $\phi_t(x)$ 的实 Hessian $H_t$ 严格正定，梯度映射 $\nabla_x\phi_t:B\to Y$ 的开像 $Y$ 与时间无关。通过第一百一十章的微分同胚以及带参数逆函数定理，记它的光滑逆为 $x=x(t,y)$。定义 Legendre 对偶函数
$$
                       U(t,y)=x(t,y)\cdot y-\phi(t,x(t,y)).
\tag{111.1}
$$
凸性保证当前 $x$ 确实达到 $\sup_{x'\in B}(x'\cdot y-\phi(t,x'))$：在该点梯度为 $y$，且严格正 Hessian 使 $\phi(t,x')>\phi(t,x)+y\cdot(x'-x)$ 当 $x'\ne x$。对 (111.1) 微分，利用 $y=\nabla_x\phi$，所有来自 $dx$ 的项相消，得到
$$
              \nabla_yU=x,\qquad \nabla_y^2 U=H_t^{-1},
                          \qquad \partial_tU=-\partial_t\phi .
\tag{111.2}
$$
最后一个等式右侧在 $x=x(t,y)$ 处求值，左侧固定矩坐标 $y$。因为 $H_t>0$，$U$ 的局部 Hessian 也正定。

## 111.2　时间二阶导数和测地线方程

在固定 $y$ 时对 $\nabla_x\phi(t,x(t,y))=y$ 微分，得到
$$
               H_t\,\partial_t x+\nabla_x(\partial_t\phi)=0,\qquad
               \partial_t x=-H_t^{-1}\nabla_x(\partial_t\phi).
$$
将它代入 (111.2) 的 $\partial_tU=-\partial_t\phi(t,x(t,y))$ 再微分，得到
$$
        \partial_{tt}U=-\partial_{tt}\phi
                         +(\nabla_x\partial_t\phi)^T
                             H_t^{-1}(\nabla_x\partial_t\phi).
\tag{111.3}
$$
另一方面，若 $\Phi(t,z)=\phi(t,x(z))$，则复 Hessian 按 (110.1) 为 $(\phi_{ij}/(z_i\bar z_j))$，且 $\partial_{z_i}\dot\Phi=(\partial_{x_i}\dot\phi)/z_i$。逆度量收缩中，这些对角坐标因子相消，故
$$
      |\partial\dot\Phi|_{g_t}^2
                     =(\nabla_x\partial_t\phi)^TH_t^{-1}
                                                  \nabla_x\partial_t\phi.
\tag{111.4}
$$
第一百零六章的局部测地线方程为 $\ddot\Phi-|\partial\dot\Phi|_{g_t}^2=0$；若势是相对参考势，时间导数相同，所以这个公式也适用。比较 (111.3)–(111.4) 可得
$$
                    \ddot\Phi-|\partial\dot\Phi|_{g_t}^2=0
                     \quad\Longleftrightarrow\quad
                                       \partial_{tt}U=0 .
\tag{111.5}
$$
其中左边可等价理解为乘积空间中的齐次 Monge–Ampère 方程（在空间分块严格正的前提下）。

这提供了构造测地线的办法：若已知两个端点的对偶势 $U_0,U_1$ 在共同矩像 $Y$ 上，令 $U_t=(1-t)U_0+tU_1$，则其 Hessian 是两个正定 Hessian 的凸组合，因此保持正定。若对每个 $t$ 梯度映射 $\nabla U_t$ 恰好给出到共同原像域 $B$ 的微分同胚，并且逆对偶势满足所需边界延拓条件，则可还原为光滑测地线。我们在此明确保留这些条件，因为仅有对偶 Hessian 正定，并不自动保证紧化边界存在合格的光滑延拓。

## 111.3　Fubini–Study 的对偶势与显式路径

第一百一十章中 $\mathbb P^n$ 的稠密环面轨道上有 $\phi(x)=\log(1+\sum_j e^{x_j})$，矩像为开单纯形 $Y$，写 $y_0=1-\sum_{j=1}^n y_j$。利用 $x_j=\log(y_j/y_0)$、$\phi=-\log y_0$，得到
$$
                    U_0(y)=\sum_{j=0}^n y_j\log y_j .
\tag{111.6}
$$
直接求导可以核对 $\partial_{y_j}U_0=\log(y_j/y_0)$，Hessian 为 $\operatorname{diag}(1/y_j)+\mathbf1\mathbf1^T/y_0$，严格正定。

固定 $a=(a_1,\ldots,a_n)\in\mathbb R^n$，令
$$
          \phi_a(x)=\log(1+\sum_{j=1}^n e^{x_j+a_j}).
$$
这只是 $\phi_0(x+a)$，对偶势为 $U_a(y)=U_0(y)-a\cdot y$（在上确界中令 $x'=x+a$）。矩像仍是 $Y$，而 $\nabla U_a$ 的像仍为整个 $\mathbb R^n$。在射影空间的齐次坐标 $[Z_0:\cdots:Z_n]$ 中，相对参考势可全局写为
$$
             \varphi_a([Z])=
                     \log\frac{|Z_0|^2+\sum_{j=1}^n e^{a_j}|Z_j|^2}
                                   {\sum_{j=0}^n|Z_j|^2}.
\tag{111.7}
$$
分子分母均严格正，且同乘齐次缩放的模平方，所以是良定义光滑函数。相应 Kähler 形式是 Fubini–Study 形式在射影自同构 $[Z_0:Z_j]\mapsto[Z_0:e^{a_j/2}Z_j]$ 下的拉回，因而处处严格正。这验证了紧化延拓所需条件。

现在给定两个向量 $a,b$，取 $a_t=(1-t)a+tb$，则对应的对偶势 $U_{a_t}$ 正是 $U_a$、$U_b$ 的线性插值。因此 (111.5) 在稠密环面轨道上给出测地线方程。由于 (111.7) 的势、度量及相关导数都在全射影空间上光滑，等式由连续性在全空间成立。这给出了连接 $\varphi_a,\varphi_b$ 的光滑测地线，而没有使用一般端点测地线存在性定理。

## 111.4　用单纯形分布计算能量与速度

记 $d=b-a$。沿显式路径，在环面坐标中
$$
                      \dot\varphi_{a_t}=\sum_{j=1}^n d_j y_j .
$$
由 (110.5)，对每个 $t$，$\omega_{\varphi_{a_t}}^n$ 的矩坐标推前是 $n!$ 倍单纯形上的 Lebesgue 测度，总质量 $V=1$。该概率测度关于 $y_0,\ldots,y_n$ 的置换对称，且 $\sum_{j=0}^n y_j=1$，因此每个坐标的平均为 $1/(n+1)$。由 (105.2)，
$$
                 \frac d{dt}E(\varphi_{a_t})
                          =\frac{\sum_{j=1}^n d_j}{n+1}.
$$
利用 $\varphi_{0}=0,E(0)=0$，从 $a=0$ 沿路径至任意 $a$ 可得
$$
                          E(\varphi_a)=\frac{\sum_j a_j}{n+1}.
\tag{111.8}
$$

还可计算速度平方。在单纯形上的统一概率分布中，$y_1$ 的边缘密度为 $n(1-s)^{n-1}$（$0<s<1$），因为固定 $y_1=s$ 后其余坐标构成边长因子 $1-s$ 的 $n-1$ 维单纯形。故 $\mathbb E y_j^2=2/((n+1)(n+2))$，由积分 $n\int_0^1 s^2(1-s)^{n-1}\,ds$ 得到；再用 $\mathbb E(\sum_{j=0}^n y_j)^2=1$ 与置换对称性，可得 $i\ne j$ 的 $\mathbb E(y_iy_j)=1/((n+1)(n+2))$。代入 (106.1)，得到
$$
             \|\dot\varphi_{a_t}\|^2_{\varphi_{a_t}}
                    =\mathbb E\left(\sum_{j=1}^n d_j y_j\right)^2
                    =\frac{(\sum_jd_j)^2+\sum_jd_j^2}{(n+1)(n+2)}.
\tag{111.9}
$$
这与第一百零六章推导的测地线速度恒定完全一致，并具体计算了射影对角自同构路径的速度。

## 习题

<div data-mb-exercise="ch111-ex01">

**练习 111.1。** 对严格凸二次势 $\phi(x)=\frac12x^TAx$（$A$ 实对称正定），求其梯度映射和 Legendre 对偶势，核对 (111.2) 的逆 Hessian 公式。

</div>

<div data-mb-exercise="ch111-ex02">

**练习 111.2。** 考察一维势 $\phi_t(x)=a(t)x^2/2$，其中 $a(t)>0$。求其对偶势，判定 $\phi_t$ 何时满足 (111.5) 的测地线方程。

</div>

<div data-mb-exercise="ch111-ex03">

**练习 111.3。** 对 $n=1$ 的射影空间显式路径 $a_t=(1-t)a+tb$，直接在对数坐标计算 $\ddot\phi_{a_t}$ 和 $(\partial_x\dot\phi_{a_t})^2/\partial_{xx}\phi_{a_t}$，核对两者相等。

</div>

<div data-mb-exercise="ch111-ex04">

**练习 111.4。** 在 $\mathbb P^2$ 的显式路径中取 $a=(0,0)$、$b=(1,-1)$，求两端能量差以及路径的速度平方。解释零能量差不意味着度量没有改变。

</div>

<div data-mb-exercise="ch111-ex05">

**练习 111.5。** 在任意 $n$ 维开单纯形中，证明二阶矩公式 $\mathbb E y_i^2=2/((n+1)(n+2))$、$\mathbb E(y_i y_j)=1/((n+1)(n+2))$（$i\ne j$）并说明为何 $y_0$ 也适用。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十一章)
