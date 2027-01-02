# 第十六章　测地极坐标的体积密度与小球展开

测地线的角向变分由 Jacobi 场描述。将一组正交单位初始角方向对应的 Jacobi 场排列为矩阵，便可用行列式确定测地极坐标的体积密度。其对数导数满足由 Jacobi 方程导出的矩阵 Riccati 等式。局部体积密度的二次相对修正由径向 Ricci 曲率确定，而小测地球体积的首个曲率修正由方向平均所得的标量曲率确定。

## 16.1 角向 Jacobi 场与体积密度

设 $(M,g)$ 为光滑 $n$ 维黎曼流形，$n\ge2$；固定点 $p$ 与单位向量 $u\in S_pM$。令 $\gamma_u(t)=\exp_p(tu)$ 为单位速率测地线，参数取在其定义域的正向部分及起点。在 $u^\perp$ 取正交单位基并沿测地线作平行移动，得到 $E_1(t),\ldots,E_{n-1}(t)$；由度量相容及 $D_t\dot\gamma_u=0$，它们始终构成径向正交补的正交单位基。第 $j$ 条初始角向的 Jacobi 场 $J_j$ 满足
$$
J_j(0)=0,\qquad D_tJ_j(0)=E_j(0).
$$
其径向分量是零（第十一章的仿射径向分量判据）。把 $J_j(t)$ 的正交基分量排成列，得到 $(n-1)\times(n-1)$ 矩阵 $A_u(t)$。沿用第十章的曲率符号，记 $\mathcal R_u(t)$ 为 $w\mapsto R(w,\dot\gamma_u)\dot\gamma_u$ 在此平行标架下的矩阵。它对称，且
$$
A_u''+\mathcal R_u A_u=0,\qquad A_u(0)=0,\quad A_u'(0)=I ,
\qquad \operatorname{tr}\mathcal R_u(t)=\operatorname{Ric}_{\gamma_u(t)}(\dot\gamma_u,\dot\gamma_u).
\tag{16.1}
$$
Ricci 收缩取曲率算子在正交标架中的迹；径向自身的项为零。

映射 $(t,u)\mapsto\exp_p(tu)$ 的径向导数长度为一；其对单位球面切向量 $w\in u^\perp$ 的导数为 $(d\exp_p)_{tu}(tw)$，即由初值 $J(0)=0,D_tJ(0)=w$ 确定的角向 Jacobi 场 $J(t)$。这里 $d\exp_p$ 作用于 $tw$ 的尺度已包含在 $J(t)$ 中，计算角向雅可比时不能再乘一次 $t$。径向和角向正交，所以雅可比的绝对值是 $|\det A_u(t)|$。一开始 $A_u(t)/t\to I$，故第一次共轭之前行列式为正。在指数映射单射且未遇共轭点的极坐标区域，记正密度为
$$
J_p(t,u)=\det A_u(t),\qquad
d\operatorname{vol}_g=J_p(t,u)\,dt\,d\omega(u),
\tag{16.2}
$$
其中 $d\omega$ 是 $T_pM$ 中单位球面的面积元。若只知道微分非奇异却不知道极坐标单射，不能把 (16.2) 无条件积分到所有方向直到任意半径。

## 16.2 形算子、行列式与 Ricci

**命题 16.1（矩阵 Riccati 等式）。** 在第一次共轭之前令 $S_u=A_u'A_u^{-1}$，$m_u=\operatorname{tr}S_u$。则 $S_u$ 对称，并有
$$
S_u'+S_u^2+\mathcal R_u=0,\qquad
(\log J_p)'=m_u,\qquad
m_u'+\operatorname{tr}(S_u^2)+\operatorname{Ric}(\dot\gamma_u,\dot\gamma_u)=0 .
\tag{16.3}
$$

**证明。** 列向量方程 (16.1) 与 $\mathcal R_u$ 对称性给
$(A_u^\top A_u'-(A_u')^\top A_u)'=0$，且初值为零，故 $A_u^\top A_u'$ 对称。将两边分别乘 $A_u^{-\top}$ 与 $A_u^{-1}$，知 $S_u$ 对称。对 $A_u'A_u^{-1}$ 求导并用 (16.1)，得到第一式；对非零行列式用 Jacobi 导数公式，得第二式；再对第一式取迹即得最后一式。证毕。

在正常测地极坐标域内，$S_u$ 表示距离球面关于外法向 $\dot\gamma_u$ 的形算子，约定为 $w\mapsto\nabla_w\dot\gamma_u$。由无挠性，角向参数的变分场 $J_j$ 与径向速度满足 $\nabla_{J_j}\dot\gamma_u=D_tJ_j$；其在角向平行标架中的矩阵为 $A_u'A_u^{-1}$。迹 $m_u$ 等于距离函数的 Laplace 算子值（采用 $\Delta=\operatorname{div}\nabla$）；径向 Ricci 曲率则出现在该迹的演化方程中。

## 16.3 小测地球体积的渐近展开

**定理 16.2（小球展开）。** 记欧氏单位 $n$ 维球体积为 $\omega_n$，标量曲率为 $\operatorname{Scal}=\operatorname{tr}_g\operatorname{Ric}$。当 $\rho\downarrow0$，
$$
\operatorname{vol}_g B(p,\rho)=
\omega_n\rho^n\left(1-\frac{\operatorname{Scal}(p)}{6(n+2)}\rho^2
+O(\rho^3)\right).
\tag{16.4}
$$

**证明。** (16.1) 在 $0$ 给 $A_u''(0)=0$，再求导给 $A_u'''(0)=-\mathcal R_u(0)$，故
$$
A_u(t)=tI-\frac{t^3}{6}\mathcal R_u(0)+O(t^4),
\qquad
J_p(t,u)=t^{n-1}\left(1-\frac{t^2}{6}\operatorname{Ric}_p(u,u)+O(t^3)\right).
\tag{16.5}
$$
第二式利用 $\det(I+Q)=1+\operatorname{tr}Q+O(\|Q\|^2)$。余项对全部单位初方向一致：沿单位球面分块选取局部平行标架，方程对初值光滑依赖，利用有限覆盖获得一致的 Taylor 余量。半径充分小时，第十二章的法坐标保证 (16.2) 可在所有方向积分。单位球面的面积测度在坐标变号和置换下不变，故 $\int u_i u_j=0$ 若 $i\ne j$，且 $\int u_i^2=n\omega_n/n=\omega_n$。因此 $\int_{S_pM}\operatorname{Ric}(u,u)\,d\omega=\omega_n\operatorname{Scal}(p)$。将 (16.5) 先对单位方向、再对 $0<t<\rho$ 的径向参数积分，得到 (16.4)。证毕。

**例题 16.3（常曲率的尺度）。** 对截面曲率恒为 $\kappa$ 的模型，设 $s_\kappa$ 解 $s''+\kappa s=0,\ s(0)=0,s'(0)=1$。于是 $A_u(t)=s_\kappa(t)I$，在其第一次正零点之前（若无正零点，则对全部已定义的正参数），径向 Jacobi 行列式为 $s_\kappa(t)^{n-1}$；它在单射极坐标域中给出体积密度。其中三个符号的公式依次为
$$
s_\kappa(t)=
\begin{cases}
\sin(\sqrt{\kappa}t)/\sqrt{\kappa},&\kappa>0,\\
t,&\kappa=0,\\
\sinh(\sqrt{-\kappa}t)/\sqrt{-\kappa},&\kappa<0.
\end{cases}
$$
这给下一章的统一比较尺度。也可对照 [ETH Zürich 微分几何讲义中的小球计算](https://metaphor.ethz.ch/x/2023/fs/401-3532-08L/ex/ex_7.pdf)。

![三种二维常曲率模型的相对球面积](figures/16_constant_curvature_ball_area_ratio.svg)

图中采用二维单连通常曲率模型，绘制球面积与同半径欧氏圆盘面积的比值。对 $\kappa=1,0,-1$，相应比值为 $2(1-\cos\rho)/\rho^2$、$1$、$2(\cosh\rho-1)/\rho^2$；正曲率模型图示范围 $0<\rho\le3<\pi$ 位于对跖点切割半径之前。三条曲线在零半径处均按连续极限取 $1$。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 在欧氏 $\mathbb R^n$ 中直接求 $A_u,S_u,J_p,m_u$，逐项核对 (16.3)。距离球面的外法向形算子为什么取正符号？

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 在二维常曲率 $\kappa=1,0,-1$ 模型上，求单位曲率尺度下的半径 $\rho$ 的球体积（面积），正曲率只取 $0<\rho<\pi$。展开并核对 (16.4) 的二阶相对修正。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 若知道固定点全部单位方向的 $J_p(t,u)/t^{n-1}$ 的二阶项，如何重建 Ricci 双线性形式？如果只知道测地球体积的第一个曲率修正，为什么在维数至少三时这通常不够？

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 在乘积 $S^2(1)\times\mathbb R$ 中，用乘积距离将小球的体积写成对高度坐标积分，再独立展开到 $\rho^5$，与标量曲率给出的修正比较。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 由 (16.5) 的矩阵式推导 $S_u(t)$ 的前两个非零项及 $m_u$ 的一阶修正。核对正截面曲率常模型的符号。

</div>
