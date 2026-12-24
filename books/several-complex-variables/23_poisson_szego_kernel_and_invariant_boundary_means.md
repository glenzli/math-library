# 第二十三章　把球心的均匀平均搬到任意一点

球心没有偏好的方向，所以取均匀球面平均。若把一个非中心点用球的全纯自同构移到球心，原来均匀的边界测量会被拉伸。拉伸量既可以从球面 Jacobian 计算，也等于归一化 Szegő 核的模平方。这是一个能给任意连续边界数据取加权平均的正核，但在复维数高于一时，它不是实 Laplace 方程的 Poisson 核。

## 23.1　从重现核得到概率权重

设 $d\sigma_S$ 是复球边界的面积概率测度。由 [第 17 章](17_spherical_monomials_and_ball_szego_kernel.md)，Szegő 核为 $S(\zeta,z)=(1-\langle\zeta,z\rangle)^{-d}$。定义 **Poisson–Szegő 核**
$$
P_S(z,\zeta)=\frac{|S(\zeta,z)|^2}{S(z,z)}
=\frac{(1-|z|^2)^d}{|1-\langle z,\zeta\rangle|^{2d}},
\qquad
\mathcal P_S g(z)=\int_{\partial\mathbb B^d}P_S(z,\zeta)g(\zeta)\,d\sigma_S(\zeta).
\tag{23.1}
$$

**命题 23.1（正性、重现与边界恢复）。** $P_S(z,\cdot)>0$ 且积分为一。若 $f$ 在球内全纯且连续到闭球，$\mathcal P_S f=f$，也有 $\mathcal P_S\bar f=\bar f$。对每个连续的边界数据 $g$，$\mathcal P_S g$ 在整个闭球上连续地接到 $g$。

**证明。** 正性由公式直接得出。球面上的 $S(\cdot,z)$ 的 Hardy 范数平方是 $S(z,z)$，故密度积分为一。对固定 $z$，$f S(\cdot,z)$ 也是球上的 Hardy 函数（两个因子都连续到闭球）。将它与 $S(\cdot,z)$ 作 Hardy 内积，用重现公式得
$$
\int f(\zeta)|S(\zeta,z)|^2\,d\sigma_S(\zeta)=f(z)S(z,z).
$$
归一化后得全纯重现，取共轭利用实权重得反全纯重现。

对连续的 $g$，球内积分关于 $z$ 连续，因为在每个紧内球上分母一致远离零。若 $z\to\eta\in\partial\mathbb B^d$，且 $|\zeta-\eta|\ge\epsilon$，则
$$
|1-\langle\eta,\zeta\rangle|\ge 1-\operatorname{Re}\langle\eta,\zeta\rangle
=|\zeta-\eta|^2/2\ge\epsilon^2/2 .
$$
因而在这一片区域上密度一致趋零。在 $|\zeta-\eta|<\epsilon$ 的区域，$g(\zeta)-g(\eta)$ 可由一致连续性取得任意小。把这两处估计用于 $\mathcal P_Sg(z)-g(\eta)$，再用密度的总质量一，得所需边界极限，不要求沿半径靠近。

## 23.2　真正的球面 Jacobian 来自一个接触形式

用 [第 18 章](18_caratheodory_kobayashi_ball_distances_and_discs.md) 的球自同构 $\Phi_a$ 交换 $0$ 和 $a$（$a=0$ 时可取 $\Phi_0(z)=-z$）。它自身为逆，在闭球邻域全纯，并满足
$$
1-|\Phi_a(z)|^2
=\lambda_a(z)(1-|z|^2),\qquad
\lambda_a(z)=\frac{1-|a|^2}{|1-\langle z,a\rangle|^2}.
\tag{23.2}
$$

**定理 23.2（自同构的边界面积公式）。** 在球面上，
$$
\Phi_a^*(d\sigma_S)(\zeta)=\lambda_a(\zeta)^d\,d\sigma_S(\zeta),\qquad
\mathcal P_S g(a)=\int_{\partial\mathbb B^d}g(\Phi_a(\zeta))\,d\sigma_S(\zeta).
\tag{23.3}
$$

**证明。** 令 $\rho(z)=|z|^2-1$，对实函数 $u$ 定义一形式 $d^c u(v)=-du(Jv)$。球面上一形式 $\vartheta=\frac12 d^c\rho|_{\partial\mathbb B^d}$ 等于 $\operatorname{Im}\sum_j\bar\zeta_j\,d\zeta_j$。在点 $(1,0,\ldots,0)$，$\vartheta$ 在球面切空间中等于 $dy_1$，而 $d\vartheta$ 在其核上为 $2\sum_{j=2}^d dx_j\wedge dy_j$。所以 $\vartheta\wedge(d\vartheta)^{d-1}$ 处处不为零：酉群在球面上传递且保持这个形式。它与球面积形式的比例是常数，同样因为酉不变性和传递性。归一化之后可用它计算面积的相对 Jacobian。

全纯性保证 $D\Phi_a$ 与 $J$ 交换，因而 $\Phi_a^* d^c\rho=d^c(\rho\circ\Phi_a)$。由式（23.2）有 $\rho\circ\Phi_a=\lambda_a\rho$；限制到球面时 $\rho=0$，故 $\Phi_a^*\vartheta=\lambda_a\vartheta$。在
$$
(\lambda_a\vartheta)\wedge\bigl(d\lambda_a\wedge\vartheta+\lambda_a\,d\vartheta\bigr)^{d-1}
$$
中，含第二个 $\vartheta$ 的项都为零，只余 $\lambda_a^d\vartheta\wedge(d\vartheta)^{d-1}$。这给出第一个等式。再在右侧的球面平均中令 $\eta=\Phi_a(\zeta)$，用 $\Phi_a^{-1}=\Phi_a$ 和刚求得的 Jacobian，便知 $\eta$ 的权重是 $\lambda_a(\eta)^d=P_S(a,\eta)$，得到第二式。

这也给出协变性。若 $\Psi$ 是球的任一全纯自同构，$\Phi_{\Psi(a)}\circ\Psi\circ\Phi_a$ 固定原点，按 [第 19 章](19_polydisk_metrics_and_origin_fixing_automorphisms.md) 必为酉变换。用式（23.3）及球面的酉不变性，得 $\mathcal P_S(g\circ\Psi)(a)=(\mathcal P_S g)(\Psi(a))$。因此同一个边界平均规则在改变复球坐标后仍成立。

## 23.3　与实 Poisson 核比较：一个可以量出来的差别

在 $d=1$，$|1-z\bar\zeta|=|\zeta-z|$，式（23.1）就是圆盘的实 Poisson 核。高维时取 $g(\zeta)=|\zeta_1|^2$，实调和延拓为
$$
V(z)=|z_1|^2+\frac{1-|z|^2}{d},
$$
因为实 Laplace 算子分别给 $\Delta |z_1|^2=4$、$\Delta |z|^2=4d$，且 $V=g$ 于边界。沿 $a=r e_1$、$0<r<1$，用 $\Phi_a$ 的第一坐标 $(r-\zeta_1)/(1-r\zeta_1)$，由定理 23.2 得
$$
\mathcal P_S g(r e_1)
=1-(1-r^2)\int\frac{1-|\zeta_1|^2}{|1-r\zeta_1|^2}\,d\sigma_S(\zeta).
\tag{23.4}
$$
对分母作两个几何级数的乘积，球面的相位不变性只保留同次项。由式（17.1），$|\zeta_1|^2$ 和 $|\zeta_1|^4$ 的均值分别是 $1/d$ 和 $2/(d(d+1))$，所以积分为 $(d-1)/d+r^2(d-1)/(d(d+1))+O(r^4)$。由此
$$
\mathcal P_S g(r e_1)
=\frac1d+\frac{d-1}{d+1}r^2+O(r^4),\qquad
V(r e_1)=\frac1d+\frac{d-1}{d}r^2 .
$$
当 $d>1$，两个二次系数不一样。同样的正性、概率归一化及边界恢复，并不足以使两个核求解同一个内部方程。

## 习题

[本章习题解答](SOLUTIONS.md#第二十三章)

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 在复维数一，化简式（23.1）为实 Poisson 核。对边界函数 $\zeta^m$、$\bar\zeta^m$（$m\ge0$）分别得到什么延拓？

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 设 $d\ge2$。在 $a=r e_1$，计算 $\mathcal P_S(|\zeta_2|^2)(a)$ 关于 $r$ 的常数与二次项；可以利用球面对坐标 $2,\ldots,d$ 的对称性以及第 23.3 节的计算。与实调和延拓在同一点的值比较。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 把 $P_S(z,\zeta)d\sigma_S(\zeta)$ 当作球面的概率测量。求 $\mathbb E\,\zeta$、$\mathbb E|\zeta-z|^2$，再给出测量落在 $\{|\zeta-z|\ge t\}$ 的概率上界。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 取 $a=r e_1$、$0<r<1$，求边界自同构在 $e_1$ 与 $-e_1$ 的面积 Jacobian。作为自身为逆的映射，这两个值应当满足什么关系？

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 对任意球自同构 $\Psi$，证明以下密度的换元关系：在 $\zeta$ 处 $P_S(\Psi(a),\Psi(\zeta))$ 乘 $\Psi$ 的球面面积 Jacobian，恰等于 $P_S(a,\zeta)$。允许从式（23.3）的协变性出发。

</div>
