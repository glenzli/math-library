# 第一百八十章 动态锚定惯性近端迭代的强收敛选择与图残差估计

上一章建立了惯性近端点算法的历史能量下降式及一般极大单调问题的弱收敛定理。当零点不唯一时，弱收敛性质一般不能确定所选择的零点。本章将静态 Tikhonov 正则化引入惯性近端迭代，利用历史范数建立移动目标跟踪定理、内层图残差估计及定量收敛率，以保证迭代强收敛到距锚点最近的原问题零点。

## 180.1 正则化惯性近端包含式

设 $A$ 为实 Hilbert 空间 $H$ 中的极大单调算子，$Z=\operatorname{zer} A\ne\varnothing$，固定锚点 $a$。第173章给出静态路径

$$
z_\varepsilon=J_{(1/\varepsilon)A}a,\quad
0\in A z_\varepsilon+\varepsilon(z_\varepsilon-a),\qquad
z_\varepsilon\to z_*=P_Za.
$$

记 $D=\|z_*-a\|$。该章还给出相对参数比较估计

$$
\|z_\varepsilon-z_\delta\|
\le D\frac{|\varepsilon-\delta|}{\max(\varepsilon,\delta)}.
$$

固定 $\tau>0,0<\alpha<1/3$ 及任意初始历史 $x_{-1},x_0\in H$，每步选 $\varepsilon_k>0$。令 $d_k=x_k-x_{k-1}$、$y_k=x_k+\alpha d_k$，理想新位置为

$$
\widehat x_{k+1}
=J_{\frac{\tau}{1+\tau\varepsilon_k}A}
\left(\frac{y_k+\tau\varepsilon_k a}{1+\tau\varepsilon_k}\right).
$$

由预解定义，$(y_k-\widehat x_{k+1})/\tau-\varepsilon_k(\widehat x_{k+1}-a)\in A\widehat x_{k+1}$。这等价于对 $A_{\varepsilon_k}=A+\varepsilon_k(I-a)$ 求步长 $\tau$ 的惯性近端更新；$A_{\varepsilon_k}$ 是极大单调（第175章全空间单调 Lipschitz 扰动结论）且 $\varepsilon_k$-强单调，唯一零点为 $z_{\varepsilon_k}$。因此可使用第179章的固定目标强单调历史能量下降式，其中 $\mu=\varepsilon_k$。无需原算子本身强单调。

实际计算允许得到满足

$$
u_{k+1}\in Ax_{k+1},\qquad
r_{k+1}=u_{k+1}+\varepsilon_k(x_{k+1}-a)+(x_{k+1}-y_k)/\tau,\qquad
\|r_{k+1}\|\le\rho_k
$$

的图点，其中 $\rho_k\ge0$ 是内层求解的容许残差。将此关系与精确更新的图条件相减，应用 $A+\varepsilon_k(I-a)$ 的强单调性，对 $\Delta_k=x_{k+1}-\widehat x_{k+1}$ 得

$$
\langle r_{k+1},\Delta_k\rangle
\ge(\varepsilon_k+1/\tau)\|\Delta_k\|^2.
$$

如果 $\Delta_k\ne0$，用 Cauchy–Schwarz 并除以距离；零位移情形直接成立。因此

$$
\boxed{\|\Delta_k\|\le \frac{\tau\rho_k}{1+\tau\varepsilon_k}.}
$$

该估计建立在实际图点及原方程的残差定义上；不能直接将未经证明等价的其他内层停止指标代替 $\rho_k$。系数 $\tau/(1+\tau\varepsilon_k)$ 亦为一般情况下的锐上界：取 $H=\mathbb R,A=0$，使实际点为 $x_{k+1}=\widehat x_{k+1}+\tau\rho_k/(1+\tau\varepsilon_k)$，并取图元素 $u_{k+1}=0$，则残差恰为 $\rho_k$，位置差达到上界。

## 180.2 等价 Hilbert 历史范数

对 $(e,d)\in H\times H$ 定义

$$
\mathcal N(e,d)^2
=(1-\alpha)\|e\|^2+2\alpha\langle e,d\rangle+\alpha\|d\|^2.
$$

该二次型可写为 $\mathcal N(e,d)^2=(1-2\alpha)\|e\|^2+\alpha\|e+d\|^2$。因 $0<\alpha<1/3$（实际上此正定性只需要 $0<\alpha<1/2$），它是线性双射 $(e,d)\mapsto(\sqrt{1-2\alpha}\,e,\sqrt\alpha(e+d))$ 下的乘积 Hilbert 范数，故满足范数公理、与原乘积范数等价且完备。其相应内积也可由极化得到。注意这里只说明范数正定，动态收缩常数仍使用第179章在 $\alpha<1/3$ 下证明的严格能量下降，不能因此将动态参数范围直接扩大。记

$$
F_k(z)=\mathcal N(x_k-z,x_k-x_{k-1}).
$$

该量等于上章 $E_k(z)$ 的平方根。固定历史，只改变目标 $z$ 到 $z'$，由范数的逆三角不等式，

$$
|F_k(z)-F_k(z')|\le\mathcal N(z-z',0)
=\sqrt{1-\alpha}\|z-z'\|.
$$

固定上一位置 $x_k$，将精确更新点替换为实际候选点，两个分量均增加 $\Delta_k$，所以误差对历史距离的影响不超过

$$
\mathcal N(\Delta_k,\Delta_k)=\sqrt{1+2\alpha}\|\Delta_k\|.
$$

这两个常数分别由目标漂移和新位置误差在历史二次型中的准确系数，无须引入对未知位置大小的额外假设。

## 180.3 动态跟踪递推与强收敛选择

记 $F_k=F_k(z_{\varepsilon_k})$。应用第179章正则化固定目标的一步收缩，

$$
q_k=(1+\gamma_k)^{-1/2},\qquad
\gamma_k=\min\left\{\frac{2\tau\varepsilon_k}{1+\alpha},
\frac{2(1-3\alpha)}{3\alpha}\right\}.
$$

对当步目标 $z_k=z_{\varepsilon_k}$，令精确候选的历史距离为 $\mathcal N(\widehat x_{k+1}-z_k,\widehat x_{k+1}-x_k)$，第179章下降式给其不超过 $q_kF_k$。将精确候选替换为实际更新点时，由范数三角不等式加至多 $\sqrt{1+2\alpha}\|\Delta_k\|$；再将目标换成 $z_{k+1}$，加至多 $\sqrt{1-\alpha}\|z_{k+1}-z_k\|$。代入第1节图残差估计及第173章参数比较，得

$$
\boxed{
F_{k+1}\le q_k F_k+
\sqrt{1+2\alpha}\frac{\tau\rho_k}{1+\tau\varepsilon_k}
+\sqrt{1-\alpha}\,D\frac{|\varepsilon_k-\varepsilon_{k+1}|}{\max(\varepsilon_k,\varepsilon_{k+1})}.
}
$$

对于 $\varepsilon_k\to0$，充分大的 $k$ 满足 $\gamma_k=2\tau\varepsilon_k/(1+\alpha)$，由恒等式 $1-(1+\gamma)^{-1/2}=\gamma/[\sqrt{1+\gamma}(1+\sqrt{1+\gamma})]$ 知 $\lim_k(1-q_k)/\varepsilon_k=\tau/(1+\alpha)>0$。因此 $\sum_k\varepsilon_k=\infty$ 与 $\sum_k(1-q_k)=\infty$ 等价，并且在所列条件下，位置残差项与收缩量之比趋零等价于 $\rho_k/\varepsilon_k\to0$。对于目标变化项，若 $D=0$，静态路径恒定，该项自动为零；下文仍给出便于统一应用的充分日程条件。

设递推右端的两项附加误差之和为 $b_k$。若累计收缩 $\sum_k(1-q_k)=\infty$ 且 $b_k/(1-q_k)\to0$，则 $F_k\to0$。证明为：给定任意 $\eta>0$，充分晚时 $b_k\le(1-q_k)\eta$；于是 $(F_{k+1}-\eta)_+\le q_k(F_k-\eta)_+$，累计乘积因 $\log q_k\le-(1-q_k)$ 趋0，故 $\limsup F_k\le\eta$。让 $\eta\downarrow0$ 即得结论。

结合静态路径的强收敛和 $\|x_k-z_{\varepsilon_k}\|\le F_k/\sqrt{1-3\alpha}$，可得 $x_k\to z_*$ 强收敛。由此得到以下充分的参数序列条件为

$$
\varepsilon_k\to0,\quad \sum_k\varepsilon_k=\infty,\quad
\rho_k=o(\varepsilon_k),\quad
\frac{|\varepsilon_k-\varepsilon_{k+1}|}{\max(\varepsilon_k,\varepsilon_{k+1})}
=o(\varepsilon_k).
$$

上述条件是充分条件，并非所有能选择最近零点的日程都必须满足这些相对变化率条件。

## 180.4 幂型正则化序列、跟踪率与原图残差

取 $\varepsilon_k=c(k+1)^{-p}$，$c>0,0<p<1$，则相对参数变化为

$$
1-\left(1+\frac1{k+1}\right)^{-p}\le\frac{p}{k+1}.
$$

上述不等式由凸函数 $(1+s)^{-p}$ 的切线下界得到。因此相对变化为 $o(\varepsilon_k)$，而正则化强度之和发散。若 $\rho_k=o(\varepsilon_k)$，上一节的充分条件成立。进一步，若 $\rho_k=O((k+1)^{-1})$，则存在常数 $C,b>0$ 及充分大的 $k$ 使

$$
F_{k+1}\le(1-C(k+1)^{-p})F_k+b(k+1)^{-1}.
$$

令 $s=1-p>0$，归纳上界 $G_k=M(k+1)^{-s}$。由凸函数切线估计 $G_{k+1}\ge G_k-Ms(k+1)^{-s-1}$，而

$$
(1-C(k+1)^{-p})G_k+b(k+1)^{-1}
=G_k-(CM-b)(k+1)^{-1}.
$$

当指标充分大时 $s(k+1)^{-s}\le C/2$，取 $M\ge2b/C$ 并使起始指标处的归纳假设成立，则右侧不超过 $G_{k+1}$。归纳得 $F_k=O((k+1)^{-(1-p)})$。

若已知静态路径局部误差界 $\|z_\varepsilon-z_*\|=O(\varepsilon^\beta)$（$\beta>0$），则绝对位置误差为

$$
\|x_k-z_*\|
=O((k+1)^{-(1-p)}+(k+1)^{-p\beta}).
$$

取 $p=1/(1+\beta)$ 使两个正指数相等，这时它们的较小值取得最大值 $\beta/(1+\beta)$，对应误差上界 $O((k+1)^{-\beta/(1+\beta)})$。在第173章原图的局部误差界成立时可取 $\beta=1/2$，故 $p=2/3$；若结构分析给 $O(\varepsilon)$ 的静态偏差，可取 $\beta=1,p=1/2$。此外，若同时关心后述原图残差范数上界，其随 $p$ 的衰减指数为 $\min(1-p,p)$，单独优化该原图残差上界时 $p=1/2$ 为最佳平衡。这与优化位置误差上界时所取的 $p$ 未必相同。上述均仅是对已证明上界的指数优化，并非证明算法的最优复杂度。

原图可用残差为

$$
u_{k+1}=r_{k+1}+\frac{\alpha d_k-d_{k+1}}{\tau}
-\varepsilon_k(x_{k+1}-a)\in A x_{k+1}.
$$

在第3节所列充分条件下，动态跟踪使 $x_k$ 有界，且 $d_k\to0$（由历史范数下界），同时 $\varepsilon_k\to0$、$\|r_{k+1}\|\le\rho_k=o(\varepsilon_k)$，所以 $u_{k+1}\to0$；在上述定量日程下，$\|u_{k+1}\|=O((k+1)^{-(1-p)}+(k+1)^{-p})$。这是原算子的图残差，不包含未知真解，只用可计算的内层图元素与位置历史。

## 180.5 秩一正半定算子的动态零点选择

取 $H=\mathbb R^2$、$A(x_1,x_2)=(\lambda x_1,0)$，$\lambda>0$，锚点 $a=(a_1,a_2)$。零点集为 $\{0\}\times\mathbb R$，最近零点 $z_*=(0,a_2)$。静态解为

$$
z_\varepsilon=\left(\frac{\varepsilon a_1}{\lambda+\varepsilon},a_2\right),
\qquad
\|z_\varepsilon-z_*\|=\frac{\varepsilon |a_1|}{\lambda+\varepsilon}.
$$

由此得 $\beta=1$，无须预设局部误差界的常数。精确动态迭代的两坐标为

$$
\begin{aligned}
x_{k+1,1}&=\frac{(1+\alpha)x_{k,1}-\alpha x_{k-1,1}+\tau\varepsilon_k a_1}
{1+\tau(\lambda+\varepsilon_k)},\\
x_{k+1,2}&=\frac{(1+\alpha)x_{k,2}-\alpha x_{k-1,2}+\tau\varepsilon_k a_2}
{1+\tau\varepsilon_k}.
\end{aligned}
$$

第二坐标对应原算子完全平坦的零方向；收敛至 $a_2$ 来自正则项而非原算子的强单调性。取 $p=1/2$、精确或 $\rho_k=O((k+1)^{-1})$ 的求解，由上节可得任意初始历史下到 $z_*$ 的 $O((k+1)^{-1/2})$ 保证。

## 习题

<div data-mb-exercise="ch180-ex01">

从正则化预解和不精确图关系证明位置误差界 $\tau\rho_k/(1+\tau\varepsilon_k)$，明确内层残差的定义为何重要。

</div>

<div data-mb-exercise="ch180-ex02">

证明历史二次型为等价 Hilbert 范数，并推导目标改变与新点改变的两个 Lipschitz 常数。

</div>

<div data-mb-exercise="ch180-ex03">

合成动态目标跟踪递推；在所列参数序列的充分条件下证明最近零点的强选择。

</div>

<div data-mb-exercise="ch180-ex04">

证明幂型正则化序列与 $O(k^{-1})$ 内层误差给 $O(k^{-(1-p)})$ 跟踪率，推导静态阶平衡与原图残差率。

</div>

<div data-mb-exercise="ch180-ex05">

对第5节的秩一正半定算子求静态路径与两坐标递推。说明选择到锚点第二坐标的原因，并给出 $p=1/2$ 时绝对误差和原图残差界。

</div>

[本章习题解答](SOLUTIONS.md#第一百八十章)
