# 第十七章　把曲边拉平以后，为什么一个凹角仍会漏掉二阶正则性

一块平滑弯曲的零边界，可以在小邻域里拉成平面，于是切向差商仍有用。但若区域有一个向里凹的尖角，即使系数就是单位矩阵，解也能在角尖附近长出 $r^{2/3}$ 这种慢慢消失的尖脊。它的一阶导数仍平方可积，二阶导数却不是。本章先检查拉平过程对系数的要求，再亲手构造这个反例。

## 17.1　拉平几何，代价会转到系数上

设在边界点附近，转动和平移坐标后，区域位于图像 $x_d=\gamma(x')$ 的上方，且 $\gamma$ 为 $C^{1,1}$，即一阶导连续并具有 Lipschitz 上界。取足够小的局部盒，使用
$$
\Phi(y',y_d)=(y',y_d+\gamma(y')),\qquad J=D\Phi,\qquad \det J=1.
$$
它把平底 $y_d=0$ 送到实际边界。设 $v=u\circ\Phi$，试验函数同样拉回成 $\psi$。由链式法则 $\nabla_x u\circ\Phi=J^{-T}\nabla_y v$，故原方程 $-\operatorname{div}(A\nabla u)=f$ 在平坐标中变成
$$
-\operatorname{div}_y(\widetilde A\nabla_y v)=f\circ\Phi,\qquad
\widetilde A=J^{-1}(A\circ\Phi)J^{-T}.
\tag{17.1}
$$
这是在弱式中换元后得到的公式；若只对方程中的坐标求形式导数，容易漏掉 $J$ 的两次作用。$J,J^{-1}$ 都有界、Lipschitz，故 $\widetilde A$ 同样有界、Lipschitz，且对任意 $\xi$ 有
$$
\xi\cdot\widetilde A\xi
\ge\lambda|J^{-T}\xi|^2
\ge\frac{\lambda}{\|J\|_{\mathrm{op}}^2}|\xi|^2.
$$

**定理 17.1（$C^{1,1}$ 边界上的全局 $H^2$）。** 设 $\Omega$ 是有界 $C^{1,1}$ 区域，$A$ 在 $\overline\Omega$ 上有界、Lipschitz 且一致椭圆，$f\in L^2(\Omega)$。若 $u\in H_0^1(\Omega)$ 是 $-\operatorname{div}(A\nabla u)=f$ 的弱解，则
$$
\|u\|_{H^2(\Omega)}
\le C_\Omega\bigl(\|f\|_{L^2(\Omega)}+\|u\|_{H^1(\Omega)}\bigr)
\le C_\Omega'\|f\|_{L^2(\Omega)} ,
\tag{17.2}
$$
常数还依赖于椭圆性及系数界。

**证明。** 每个边缘图形片上用上述 $\Phi$。其拉回将原解的 $H^1$ 范数控制在常数倍内，因为 $J$ 和逆有界，且 $\det J=1$；同样控制试验函数的范数，并由弱式得到 (17.1)。这些 $H^1$ 链式法则可在小片内部对光滑近似先证，再用换元与导数界通过极限；系数的界不随离边界的距离变坏。底面是零迹：把 $u$ 用 $C_c^\infty(\Omega)$ 中的函数在 $H^1$ 内逼近，每个近似拉回后在底面附近为零，再用立方体的迹连续性。对合法的平底测试函数，可先用半盒内的紧支撑光滑函数逼近，再推回原区域；推回后仍紧支撑在原域内部，可用磨光逼近验证其属于 $H^1_0(\Omega)$。

由[上一章](16_flat_dirichlet_boundary_tangential_differences.md)的平底估计，$v$ 在较小的半盒内属于 $H^2$ 并有统一估计。换回原坐标时，$\nabla_x u\circ\Phi=J^{-T}\nabla_y v$ 的右侧属于 $H^1$，因为 $\nabla_y v\in H^1$、$J^{-T}$ 为有界 Lipschitz 矩阵。再用一次 $H^1$ 链式法则，就得到 $u$ 在实际边界邻近的二阶界。常数都由该图形片的系数和坐标界控制。

紧边界可由有限个较小图形片覆盖；剩下的紧内区用有限个内球和[第十五章](15_interior_elliptic_h2_and_poisson_bootstrapping.md)估计。对有限覆盖的各局部平方界求和，得到 (17.2) 第一式。对弱式取 $\phi=u$，再用有界区域上的零边界 Poincaré 不等式，
$$
\lambda\|\nabla u\|_2^2\le\int_\Omega fu
\le \|f\|_2\|u\|_2
\le C\|f\|_2\|\nabla u\|_2 ,
$$
可将 $\|u\|_{H^1}$ 吸收到 $C_\Omega'\|f\|_2$ 的界中。Poincaré 不等式可把 $u\in H_0^1(\Omega)$ 通过零延拓放进一个大立方体，再使用[第九章](09_sobolev_and_poincare_inequalities.md)的零边界形式，所以这里不需要在凹角讨论中偷偷使用光滑度。相关正则问题与角点理论可对读 [Grisvard 的专著](https://epubs.siam.org/doi/10.1137/1.9781611972030)。

## 17.2　内凹角的模态：一阶还在，二阶已经不够

令 $\pi<\omega<2\pi$，取扇形区域
$$
\Omega_\omega=\{(r\cos\theta,r\sin\theta):0<r<1,\ 0<\theta<\omega\},
\qquad \alpha=\pi/\omega\in(1/2,1).
$$
函数 $w=r^\alpha\sin(\alpha\theta)$ 在两条边都为零，且在 $r>0$ 调和，因为极坐标 Laplace 算子的径向部分给 $\alpha^2r^{\alpha-2}\sin(\alpha\theta)$，角向部分恰好抵消。取光滑径向截止 $\chi$，在 $r\le1/4$ 为一、在 $r\ge1/2$ 为零，令 $u=\chi w$。

**命题 17.2（光滑右端仍可能有角尖）。** 上述 $u$ 属于 $H_0^1(\Omega_\omega)$，弱解 $-\Delta u=f$，其中 $f$ 有界且仅在 $1/4<r<1/2$ 的过渡区域可能非零；但 $u\notin H^2(\Omega_\omega)$。在靠近角尖的区域，二阶导数属于 $L^p$ 的充要条件是 $1\le p<2/(2-\alpha)$。

**证明。** 角尖附近 $|u|\le r^\alpha$、$|\nabla u|\le C r^{\alpha-1}$，所以平方梯度的径向积分由 $\int_0^{1/4}r^{2\alpha-1}dr$ 控制，有限。要证明零边值确是 $H_0^1$ 的闭包条件，先乘一个在 $r\le\varepsilon$ 为零、$r\ge2\varepsilon$ 为一的平滑截止。在过渡环的额外梯度平方至多积分 $C\varepsilon^{-2}\int_\varepsilon^{2\varepsilon}r^{2\alpha+1}dr=O(\varepsilon^{2\alpha})$；其余被去掉的梯度也在缩小区域上趋零。再沿两条直边作角度截止，过渡宽度为 $\delta$、导数界 $C/\delta$。在那里 $|\sin(\alpha\theta)|\le C\delta$，故额外梯度被 $Cr^{\alpha-1}$ 控制，只出现在角宽 $O(\delta)$ 的条带中，平方积分趋零。这样得到支撑在区域内部的光滑近似，故 $u\in H_0^1$。

在区域内 $-\Delta u=f$ 的经典公式为
$$
f=-\bigl(\chi''(r)r^\alpha+(2\alpha+1)\chi'(r)r^{\alpha-1}\bigr)
\sin(\alpha\theta).
\tag{17.3}
$$
它在角尖邻域为零，在过渡带上光滑有界。对紧支撑光滑试验函数可经典分部积分；再用 $H_0^1$ 稠密性即为弱式。

最后，$r<1/4$ 时 $\partial_{rr}u=\alpha(\alpha-1)r^{\alpha-2}\sin(\alpha\theta)$。这里 $\partial_{rr}u$ 是 Hessian 在单位径向上的二次型，故其模不超过 Hessian 范数。在一段避开两边的正角宽内，$|\sin(\alpha\theta)|$ 有正下界，所以 $p$ 次积分至少含一个常数倍的 $\int_0^{1/4}r^{p(\alpha-2)+1}dr$。反向估计用 Hessian 各分量至多 $Cr^{\alpha-2}$（由极坐标求导两次或齐次性），得到同一可积判据。于是当 $p(2-\alpha)\ge2$ 时发散，等号也发散；特别地 $p=2$ 不可行。这里坏的是内凹角的几何，不是右端爆炸，也不是系数不椭圆。

## 习题

<div data-mb-exercise="ch17-ex01">

**习题 17.1。** 在二维令 $\gamma(y_1)=\kappa y_1^2$、$A=I$。写出 (17.1) 的 $\widetilde A$，证明在固定有界横坐标区间内它 Lipschitz 且一致椭圆，并给出一个显式椭圆下界。

</div>

<div data-mb-exercise="ch17-ex02">

**习题 17.2。** 若只知有界区域内存在零 Dirichlet 弱解 $u\in H_0^1$，证明 $\|u\|_{H^1}\le C\|f\|_2$ 不需要 $C^{1,1}$ 边界。指出定理 17.1 的证明究竟在哪一步必须用到边界的额外光滑性。

</div>

<div data-mb-exercise="ch17-ex03">

**习题 17.3。** 取 $\omega=3\pi/2$ 的凹角，在 $\chi=1$ 的部分计算 $\int_{\Omega_\omega\cap\{r<\varepsilon\}}|\nabla u|^2$（$0<\varepsilon<1/4$）。再给出该例二阶导数的精确 $L^p$ 阈值。

</div>

<div data-mb-exercise="ch17-ex04">

**习题 17.4。** 对凸角 $\omega=\pi/3$，将相同方式得到的首个零边值角模态 $r^{\pi/\omega}\sin(\pi\theta/\omega)$ 写成直角坐标多项式，检查它在角尖附近的二阶平方可积性。再考察 $\omega=\pi$ 的情形。

</div>

<div data-mb-exercise="ch17-ex05">

**习题 17.5。** 将二维域 $\{x_2>-|x_1|\}$ 的折线边界拉平。取原系数 $A=I$，求变换后的系数，并指出定理 16.1 的哪条系数条件失效。证明它仍一致椭圆，说明仅靠椭圆性为什么不够。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
