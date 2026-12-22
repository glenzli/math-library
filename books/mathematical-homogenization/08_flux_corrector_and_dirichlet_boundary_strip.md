# 第八章　通量势与 Dirichlet 边界条带

把一阶胞正确子加到宏观温度上，就能恢复每层冷热变化的方向和大小。可是正确子即使乘了很小的系数，到了容器壁也不会自动消失。怎样既保持温度的边界值，又估计改动对整块介质的影响？本章把误差拆开：在内部，零均值的振荡通量经一次分部积分就带上小尺度；在边界，仅在薄条内撤去正确子，用条带的平方积分控制代价。这两项的大小和支撑都要保留，下一章才能进一步改善温度误差。

## 8.1 不能直接略去的振荡通量

设 $\Omega\subset\mathbb R^d$ 为有界 $C^2$ 区域，$Y=[0,1)^d$。取光滑的实对称周期矩阵 $A$，满足 $\lambda|\xi|^2\le\xi\cdot A(y)\xi\le\Lambda|\xi|^2$。第四章给出标准方向 $e_j$ 的零均值胞正确子 $\chi_j$，满足
$$
\operatorname{div}_y[A(e_j+\nabla_y\chi_j)]=0,\qquad
A_{\rm hom}e_j=\int_Y A(e_j+\nabla_y\chi_j)\,\mathrm dy.
$$
以下使用光滑周期正确子，可把它视为本章的附加假设；对于这里的光滑系数，这也是周期椭圆正则性的经典结论。第四章已证明 $A_{\rm hom}$ 对称且一致椭圆。记周期函数 $h^\varepsilon(x)=h(x/\varepsilon)$，只考虑 $0<\varepsilon\le 1$，不要求整数个小胞填满区域。两个双线性型约定为
$$
a_\varepsilon(u,v)=\int_\Omega A^\varepsilon\nabla u\cdot\nabla v,\qquad
a_0(u,v)=\int_\Omega A_{\rm hom}\nabla u\cdot\nabla v.
$$
微观及均匀化的零 Dirichlet 方程分别是 $a_\varepsilon(u_\varepsilon,v)=\int_\Omega fv$ 和 $a_0(u_0,v)=\int_\Omega fv$，其中 $v\in H^1_0(\Omega)$、$f\in L^2(\Omega)$。存在唯一性来自一致椭圆和 Poincaré 不等式。

**引理 8.1（反对称通量势）。** 定义 $B_{ij}=[A(e_j+\nabla_y\chi_j)-A_{\rm hom}e_j]_i$。存在光滑周期数组 $\Phi_{kij}$，满足
$$
\Phi_{kij}=-\Phi_{ikj},\qquad
B_{ij}=\sum_{k=1}^d\partial_{y_k}\Phi_{kij}.
\tag{8.1}
$$

**证明。** 对每个分量解周期 Poisson 方程 $\Delta_y F_{ij}=B_{ij}$，规范为胞均值零。确切地说，令零 Fourier 系数为零，非零频率 $\ell\in\mathbb Z^d$ 的系数取为 $-\widehat B_{ij}(\ell)/(4\pi^2|\ell|^2)$。$B_{ij}$ 的零频率为零，且光滑性给任意次数的频率衰减，故此构造可逐项求导并给出光滑周期解。按胞方程，$\sum_i\partial_{y_i}B_{ij}=0$，所以 $\sum_i\partial_{y_i}F_{ij}$ 是零均值的周期调和函数，按 Fourier 系数必为零。令 $\Phi_{kij}=\partial_{y_k}F_{ij}-\partial_{y_i}F_{kj}$，取关于 $k$ 的散度便得到 (8.1)。

**例 8.2。** 二维分层介质 $A(y)=\operatorname{diag}(2+\sin(2\pi y_2),1)$ 的两个胞正确子均为零：$Ae_1$ 沿第一方向的导数为零，$Ae_2$ 为常向量。故 $A_{\rm hom}=\operatorname{diag}(2,1)$，唯一非零的振荡通量分量是 $B_{11}=\sin(2\pi y_2)$。它的平方胞积分为 $1/2$，不会因把尺度缩小就变成小量；对应的势是 $\Phi_{211}=-\cos(2\pi y_2)/(2\pi)$、$\Phi_{121}=-\Phi_{211}$，其余分量为零。

## 8.2 内部残差为何有一个完整的 $\varepsilon$

给定 $u\in H^2(\Omega)\cap H^1_0(\Omega)$，无截断的一阶近似是
$$
\Psi_\varepsilon(u)=u+\varepsilon\sum_j\chi_j^\varepsilon\partial_{x_j}u .
$$
它属于 $H^1$，未必属于 $H^1_0$。链式法则给主通量 $A^\varepsilon\sum_j(e_j+(\nabla_y\chi_j)^\varepsilon)\partial_{x_j}u$；另外还有 $\varepsilon A^\varepsilon\sum_j\chi_j^\varepsilon\nabla_x\partial_{x_j}u$。主通量和宏观通量之差正是 $B^\varepsilon\nabla u$。

**命题 8.3（内部残差）。** 存在 $F_{\varepsilon,u}\in L^2(\Omega;\mathbb R^d)$，使
$$
a_\varepsilon(\Psi_\varepsilon(u),v)-a_0(u,v)
=\varepsilon\int_\Omega F_{\varepsilon,u}\cdot\nabla v,\qquad
\|F_{\varepsilon,u}\|_2\le C\|D^2u\|_2
\quad(v\in H^1_0(\Omega)).
\tag{8.2}
$$

**证明。** 因为 $B_{ij}^\varepsilon=\varepsilon\sum_k\partial_{x_k}\Phi_{kij}^\varepsilon$，先对紧支撑光滑测试 $v$ 分部积分：
$$
\begin{aligned}
\sum_{i,j}\int_\Omega B_{ij}^\varepsilon\,\partial_{x_j}u\,\partial_{x_i}v
={}&-\varepsilon\sum_{k,i,j}\int_\Omega
\Phi_{kij}^\varepsilon\big(
\partial_{x_kx_j}u\,\partial_{x_i}v+
\partial_{x_j}u\,\partial_{x_kx_i}v\big).
\end{aligned}
$$
第二项对 $k,i$ 对称的二阶导数与反对称势成对抵消。剩下第一项和梯度展开的附加项，它们之和可以写成右端 (8.2)，其中第 $i$ 个分量为
$$
[F_{\varepsilon,u}]_i=
\left[A^\varepsilon\sum_j\chi_j^\varepsilon\nabla_x\partial_{x_j}u\right]_i
-\sum_{k,j}\Phi_{kij}^\varepsilon\,\partial_{x_kx_j}u .
$$
全部周期因子有界，给出范数估计。两边对 $H^1_0$ 测试连续，故由密度推广。注意并不曾估计二阶测试导数；如果先将那一项取绝对值，就得不到 (8.2)。

## 8.3 边界条带估计和可测试的误差

令 $\Omega_t=\{x\in\Omega:\operatorname{dist}(x,\partial\Omega)<t\}$。以下常数可依赖域、系数和维数，不依赖 $\varepsilon,u,f$。

**引理 8.4（条带）。** 当 $t$ 小于只依赖于域的正数时，
$$
\|w\|_{L^2(\Omega_t)}\le C\sqrt t\,\|w\|_{H^1(\Omega)}\qquad(w\in H^1(\Omega)).
\tag{8.3}
$$

**证明。** 在一个固定宽度 $a>0$ 的内侧管状邻域，写 $x=z-s\,n(z)$，其中 $z\in\partial\Omega$，$n(z)$ 为外法向、$0<s<a$；$C^2$ 边界使这个变换的 Jacobian 在零与无穷之间一致有界。对光滑 $w$，固定 $z$，记沿线的函数为 $g$。任意 $r,s\in(0,a)$ 满足
$$
|g(r)|^2\le 2|g(s)|^2+2a\int_0^a|g'(\sigma)|^2\,\mathrm d\sigma .
$$
先平均 $s$，再积分 $0<r<t$ 与 $z$，使用 Jacobian 界以及 $|g'|\le|\nabla w|$，得到平方形式的 (8.3)。光滑函数在 $H^1(\Omega)$ 中稠密，取极限得结论。$d=1$ 时这些法向线就是端点附近的区间。

取 Lipschitz 截断 $\eta_\varepsilon$，在 $\operatorname{dist}(x,\partial\Omega)\le\varepsilon$ 为零，在距离至少 $2\varepsilon$ 时为一，且 $0\le\eta_\varepsilon\le1$、$|\nabla\eta_\varepsilon|\le C/\varepsilon$。例如用距离除以 $\varepsilon$ 后对区间 $[1,2]$ 分段线性插值。令
$$
W_\varepsilon(u)=u+\varepsilon\eta_\varepsilon\sum_j\chi_j^\varepsilon\partial_{x_j}u,\qquad
G_{\varepsilon,u}=\Psi_\varepsilon(u)-W_\varepsilon(u).
$$
$W_\varepsilon(u)\in H^1_0$，因为新项有 $H^1$ 正则性且离边界正距离。计算 $\nabla G_{\varepsilon,u}$ 时，碰到 $\nabla\eta_\varepsilon$ 或快速因子导数会消去 $\varepsilon$，但这些项仍留在 $\Omega_{2\varepsilon}$ 且只含 $\nabla u$；剩余项含 $\varepsilon D^2u$。由引理 8.4， 对充分小的 $\varepsilon$ 有
$$
\|\nabla G_{\varepsilon,u}\|_2
\le C\big(\|\nabla u\|_{L^2(\Omega_{2\varepsilon})}+\varepsilon\|D^2u\|_2\big)
\le C\sqrt\varepsilon\,\|u\|_{H^2}.
\tag{8.4}
$$
将 $a_\varepsilon(G_{\varepsilon,u},v)$ 从 (8.2) 扣掉，得到本章要保留的两个误差来源：
$$
\begin{aligned}
R_\varepsilon(u;v)&:=a_\varepsilon(W_\varepsilon(u),v)-a_0(u,v)\\
&=\varepsilon\int_\Omega F_{\varepsilon,u}\cdot\nabla v+
\int_{\Omega_{2\varepsilon}} J_{\varepsilon,u}\cdot\nabla v,\\
\|F_{\varepsilon,u}\|_2&\le C\|u\|_{H^2},\qquad
\|J_{\varepsilon,u}\|_2\le C\sqrt\varepsilon\,\|u\|_{H^2}.
\end{aligned}
\tag{8.5}
$$
这里 $J_{\varepsilon,u}=-A^\varepsilon\nabla G_{\varepsilon,u}$，在条带以外为零，范数记在 $\Omega$ 上。还有三个后面会用到的界：
$$
\|W_\varepsilon(u)-u\|_2\le C\varepsilon\|u\|_{H^2},\qquad
\|\nabla W_\varepsilon(u)\|_2\le C\|u\|_{H^2},\qquad
\|\nabla W_\varepsilon(u)\|_{L^2(\Omega_{2\varepsilon})}
\le C\sqrt\varepsilon\,\|u\|_{H^2}.
\tag{8.6}
$$
第一个直接由系数的有界性得到；后两个来自展开 $\nabla W_\varepsilon$，其逐点大小上界是 $C(|\nabla u|+\varepsilon|D^2u|)$，在条带内再用 (8.3)。

**定理 8.5（能量误差率）。** 若 $u_0\in H^2(\Omega)$，则
$$
\|\nabla(u_\varepsilon-W_\varepsilon(u_0))\|_2
+\|\nabla(u_\varepsilon-\Psi_\varepsilon(u_0))\|_2
\le C\sqrt\varepsilon\,\|u_0\|_{H^2}.
\tag{8.7}
$$

**证明。** 写 $E_\varepsilon=u_\varepsilon-W_\varepsilon(u_0)\in H^1_0$。两个由同一 $f$ 驱动的方程给 $a_\varepsilon(E_\varepsilon,v)=-R_\varepsilon(u_0;v)$。取 $v=E_\varepsilon$，用椭圆下界和 (8.5)，上界为 $C\sqrt\varepsilon\|u_0\|_{H^2}\|\nabla E_\varepsilon\|_2$，除去非零因子便得到第一项；因子为零时结论直接成立。再由 $u_\varepsilon-\Psi_\varepsilon(u_0)=E_\varepsilon-G_{\varepsilon,u_0}$ 和 (8.4) 得到第二项。没有直接用未截断的误差测试方程。

由 Poincaré 也可将 $W_\varepsilon$ 的误差写成 $H^1$ 界。这里的 $\sqrt\varepsilon$ 来自条带，既不宣称该阶在每个例子都达到，也不适用于完全没有减去正确子的梯度。带更弱系数或不光滑边界的估计需要别的工具；可对读 [Zhongwei Shen 关于周期椭圆系统的讲义](https://arxiv.org/abs/1710.11257)。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 在二维胞取 $B_{\cdot 1}=(\sin(2\pi(y_1+y_2)),-\sin(2\pi(y_1+y_2)))$，其他列为零。构造反对称的周期势，直接计算两个非零散度分量；为何不能仅靠一个非零数组元给出反对称势？

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 在例 8.2 的介质中，取 $u=x_1^2/2$ 作局部计算、$v\in C_c^\infty(\Omega)$。用直接分部积分和通量势公式分别算出 $\int_\Omega x_1\sin(2\pi x_2/\varepsilon)\partial_{x_1}v$。说明明明 $B_{21}=0$，为什么不能在势的推导中丢掉 $\Phi_{121}$。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 在单位球中，取 $w\equiv1$，算出 $\|w\|_{L^2(\Omega_t)}/\|w\|_{H^1(\Omega)}$。据此说明 (8.3) 中 $\sqrt t$ 的指数不能仅在右端维持 $H^1$ 范数的前提下普遍增大；这是否同时证明 (8.7) 必然达到其上界？

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 将截断中的距离尺度 $\varepsilon$ 改成 $\delta$，保留胞振荡尺度及近似函数前面的系数 $\varepsilon$。导出该方法给出的能量上界 $C(\varepsilon+\sqrt\delta+\varepsilon/\sqrt\delta)\|u_0\|_{H^2}$。将 $\delta$ 视为可任取的小正数，说明为何选择 $\delta=\varepsilon$。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 将物理区域换为单位环面，右端 $f$ 均值零，$u_\varepsilon,u_0$ 都规定均值零，并令 $\varepsilon=1/n$、$n$ 为正整数。假设 $u_0\in H^2$。证明先从 $\Psi_\varepsilon(u_0)$ 减去其均值，便可得到 $O(\varepsilon)$ 的 $H^1$ 误差。整数条件在论证哪一步有作用？

</div>
