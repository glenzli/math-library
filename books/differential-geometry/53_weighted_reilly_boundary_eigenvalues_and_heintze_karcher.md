# 第五十三章　边界项怎样控制加权 Laplace 特征值，以及曲率如何约束包围的体积

第四十八章由闭流形上的积分 Bochner 公式建立曲率条件下的谱隙。对具有边界的流形，分部积分还产生边界几何项。通过分析相应项的符号，可以导出 Dirichlet 与 Neumann 谱界以及涉及边界平均曲率和内部体积的比较不等式。本章首先建立适用于加权几何的 Reilly 公式。

## 53.1 边界上的 Hessian 与加权 Laplace

令 $(M^n,g)$ 是紧连通 Riemann 流形，具有非空光滑边界，$f$ 光滑至边界。记 $d\mu=e^{-f}dV_g$、$d\sigma_f=e^{-f}dS_g$。设 $\nu$ 为外法向，边界第二基本形式和平均曲率采用

假定 $n\ge1$；若 $n=1$，边界为零维流形，切空间、第二基本形式及其迹的相应项均为零。以下无权 Euclidean 球的正平均曲率例只取 $n\ge2$。

$$
 \mathrm{II}(X,Y)=\langle\nabla_X\nu,Y\rangle,\qquad
 H_{\partial M}=\operatorname{tr}_{\partial M}\mathrm{II},
 \qquad H_f=H_{\partial M}-\partial_\nu f .
$$

特别地，维数 $n\ge2$ 的 Euclidean 球的 $H_{\partial M}>0$，这里的迹没有除以 $n-1$。令 $u$ 光滑，$z=u|_{\partial M}$，$v=\partial_\nu u$，$\nabla_\partial$ 为边界梯度，$L_f^\partial$ 为使用 $f|_{\partial M}$ 的边界加权 Laplace 算子。沿切向场 $X,Y$，

$$
 \nabla^2u(X,Y)=\nabla_\partial^2z(X,Y)
                     +v\,\mathrm{II}(X,Y).
$$

这由 $\nabla_XY=\nabla_X^\partial Y-\mathrm{II}(X,Y)\nu$ 直接得到。混合项同样可计算：

$$
 \nabla^2u(X,\nu)=X(v)-\mathrm{II}(X,\nabla_\partial z).
$$

所以在边界上

$$
 \begin{aligned}
 L_fu &= \nabla^2u(\nu,\nu)+H_fv+L_f^\partial z,\\
 \tfrac12\partial_\nu|\nabla u|^2
 &=v\nabla^2u(\nu,\nu)+\langle\nabla_\partial z,\nabla_\partial v\rangle
           -\mathrm{II}(\nabla_\partial z,\nabla_\partial z).
 \end{aligned}
 \tag{53.1}
$$

第一式中的 $\partial_\nu f$ 与平均曲率合并为加权平均曲率，故仅凭普通平均曲率的符号不足以判定加权边界项的符号。

## 53.2 完整的加权 Reilly 公式

对光滑 $u$，由加权 Bochner 公式，

$$
 \tfrac12L_f|\nabla u|^2
 =|\nabla^2u|^2+\operatorname{Ric}_f^\infty(\nabla u,\nabla u)
   +\langle\nabla u,\nabla L_fu\rangle .
$$

在 $M$ 上积分，使用 $\int_M L_f w\,d\mu=\int_{\partial M}\partial_\nu w\,d\sigma_f$。最后一项再分部积分，得到

$$
 \begin{aligned}
 \int_M[(L_fu)^2-|\nabla^2u|^2-\operatorname{Ric}_f^\infty(\nabla u,\nabla u)]\,d\mu\\
 =\int_{\partial M}\left[v L_fu-\tfrac12\partial_\nu|\nabla u|^2\right]d\sigma_f .
 \end{aligned}
$$

把 (53.1) 代入，$\nabla^2u(\nu,\nu)$ 消去。由于 $\partial M$ 自身是无边界的紧流形，边界加权分部积分给

$$
 -\int_{\partial M}\langle\nabla_\partial z,\nabla_\partial v\rangle\,d\sigma_f
       =\int_{\partial M}vL_f^\partial z\,d\sigma_f .
$$

于是得到精确恒等式

$$
 \boxed{
 \begin{aligned}
 \int_M[(L_fu)^2-|\nabla^2u|^2-\operatorname{Ric}_f^\infty(\nabla u,\nabla u)]\,d\mu
 &=\int_{\partial M}
  [H_fv^2+2vL_f^\partial z+\mathrm{II}(\nabla_\partial z,\nabla_\partial z)]\,d\sigma_f .
 \end{aligned}}
 \tag{53.2}
$$

当 $z=0$（齐次 Dirichlet 条件）时，边界项简化为 $H_fv^2$；当 $v=0$（齐次 Neumann 条件）时，仅含第二基本形式项。因此两种边界条件对应不同的几何非负性假设。

## 53.3 有限有效维形式

设实数 $N>n$，$d=N-n$，写 $q=\langle\nabla f,\nabla u\rangle$。采用 (48.7) 的有限维配方，也可直接由 $n$ 个 Hessian 特征值及正数权重 $d$ 得

$$
 |\nabla^2u|^2+\frac{q^2}d\ge
 \frac{(\Delta u)^2}n+\frac{q^2}d
 \ge\frac{(\Delta u-q)^2}N=\frac{(L_fu)^2}N.
 \tag{53.3}
$$

第二个不等式的差为 $(d\Delta u+nq)^2/(ndN)$。等号要求 $\nabla^2u=(L_fu/N)g$ 及 $q=-(d/N)L_fu$；因此与上一章整数维纤维解释吻合，而这里不需要 $d$ 为整数。

记 $\mathcal B(u)$ 为 (53.2) 右侧，则把 $\operatorname{Ric}_f^\infty=\operatorname{Ric}_f^N+df\otimes df/d$ 代回，推出

$$
 \boxed{
 \mathcal B(u)\le\frac{N-1}N\int_M(L_fu)^2\,d\mu
     -\int_M\operatorname{Ric}_f^N(\nabla u,\nabla u)\,d\mu .}
 \tag{53.4}
$$

式 (53.4) 由内部的迹不等式得到，不需附加边界几何条件。

## 53.4 Dirichlet 与 Neumann 的严格有限维谱界

设 $\operatorname{Ric}_f^N\ge(N-1)\kappa g$，$\kappa>0$。采用标准紧光滑流形的加权椭圆谱理论：$-L_f$ 的 Dirichlet 和 Neumann 实现分别有光滑特征函数，首个 Dirichlet 特征值为正；Neumann 的零特征值对应常数，以首个正特征值为 $\lambda_1^{\rm Neu}$。

对任一非零特征函数 $-L_fu=\lambda u$，在对应齐次边界条件下，Green 公式给 $\int_M|\nabla u|^2\,d\mu=\lambda\int_Mu^2\,d\mu$。因此 (53.4) 给出

$$
 \mathcal B(u)\le \frac{N-1}N\lambda(\lambda-N\kappa)\int_Mu^2\,d\mu .
$$

如果 $H_f\ge0$（Dirichlet 情形）或者 $\mathrm{II}\ge0$（Neumann 情形），则 $\mathcal B(u)\ge0$。对正 $\lambda$ 化简得到 $\lambda\ge N\kappa$。

而当 $N>n$、权重光滑时，等号事实上不可能成立：若 $\lambda=N\kappa$，则 (53.3) 几乎处处且因光滑性处处取等，因而

事实上等号时 $\mathcal B(u)=0$，且 (53.4) 中两项非负损失的积分之和为零：一项来自 (53.3) 的迹不等式，另一项来自曲率下界。连续非负函数在光滑正测度下积分为零，则在内部处处为零，并由连续性延至边界。

$$
 q=-\frac dN L_fu=\frac{d\lambda}N u .
$$

选择一个满足 $|u|=\max_M|u|>0$ 的点。Dirichlet 条件保证它在内部；Neumann 条件下即使位于边界，其切向梯度为零且法向梯度也为零，仍有 $\nabla u=0$。上述等号关系在该点左侧为零、右侧非零，矛盾。于是

$$
 \begin{cases}
 \lambda_1^{\rm Dir}>N\kappa,& H_f\ge0,\\
 \lambda_1^{\rm Neu}>N\kappa,& \mathrm{II}\ge0 .
 \end{cases}
 \tag{53.5}
$$

严格性来自真实维数与虚拟维数的差，而非额外的严格边界凸性。若改用无权 $N=n$ 情形，则第二配方不采用 $d$ 分母，且不再有这一严格性论证。例如单位圆球半球上的 Dirichlet 正特征函数为高度坐标，特征值为 $n$；其赤道边界全测地。

## 53.5 由 Poisson 方程得到加权 Heintze–Karcher 界

现在曲率条件改为 $\operatorname{Ric}_f^N\ge0$，设 $H_f>0$ 处处成立。令 $u$ 解 Dirichlet 问题

$$
 L_fu=1,\qquad u|_{\partial M}=0 .
$$

标准 Dirichlet 椭圆理论保证唯一光滑解；存在性可由加权 Poincaré、严格凸能量变分及椭圆正则性得到。于是加权散度定理给 $\int_{\partial M}v\,d\sigma_f=\mu(M)$，而 (53.4) 给

例如在零迹 Sobolev 空间上，弱方程为 $\int_M\langle\nabla u,\nabla\varphi\rangle\,d\mu=-\int_M\varphi\,d\mu$。Poincaré 不等式提供强制性，右端是连续线性泛函；Riesz 表示（或等价的严格凸变分）给出唯一弱解，标准椭圆边界正则性再给出光滑解。

$$
 \int_{\partial M}H_f v^2\,d\sigma_f\le\frac{N-1}N\mu(M).
$$

在边界用 Cauchy–Schwarz，

$$
 \mu(M)^2\le
 \left(\int_{\partial M}H_fv^2\,d\sigma_f\right)
 \left(\int_{\partial M}\frac{d\sigma_f}{H_f}\right).
$$

因此

$$
 \boxed{ \int_{\partial M}\frac{d\sigma_f}{H_f}
                   \ge\frac{N}{N-1}\mu(M). }
 \tag{53.6}
$$

对本章 $N>n$ 的光滑权重，等号不能成立：等号要求 $q=-d/N$；然而 $u$ 非恒定且边界为零，其非零绝对值极大点在内部，且 $\nabla u=0$，矛盾。在无权 $N=n\ge2$ 情形，半径为 $R$ 的 Euclidean 球的平均曲率为 $(n-1)/R$，边界面积为 $n\omega_n R^{n-1}$，故 (53.6) 取等。上述 Poisson 方程方法不要求区域为星形。

## 习题

<div data-mb-exercise="ch53-ex01">

**练习 53.1。** 在 $f=0$ 的 Euclidean 半径 $R$ 球上取 $u(x)=|x|^2/(2n)-R^2/(2n)$，分别计算 (53.2) 两边，核对平均曲率的规范。

</div>

<div data-mb-exercise="ch53-ex02">

**练习 53.2。** 在 Euclidean 单位球上设 $f=b|x|^2/2$，计算 $H_f$ 与 $\operatorname{Ric}_f^N$。假设 $0<b<N-n$，求一个显式的正曲率下界，并说明何时可用 (53.5) 的 Dirichlet 版本。

</div>

<div data-mb-exercise="ch53-ex03">

**练习 53.3。** 若 $\mathrm{II}\ge0$ 且 $\operatorname{Ric}_f^N\ge (N-1)\kappa g$，仅用 Green 公式及 (53.4) 推导 Neumann 特征值界，并说明边界处为何也能用于严格不等式的等号反证。

</div>

<div data-mb-exercise="ch53-ex04">

**练习 53.4。** 令 $H_f=h>0$ 在整个边界恒定，且 $\operatorname{Ric}_f^N\ge0$。从 (53.6) 推导加权边界面积与内部体积的严格比较，并检查无权 Euclidean 球的对应等号。

</div>

<div data-mb-exercise="ch53-ex05">

**练习 53.5。** 单位球面半球上的高度函数 $u=x_{n+1}$ 满足 $\nabla^2u=-ug$。证明无权 $N=n$ 时其 Dirichlet 估计取等，说明为何不和本章严格性矛盾。

</div>

[查看本章题解](SOLUTIONS.md#第五十三章)
