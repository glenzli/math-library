# 第二十八章　把源放在球面上，函数值与法向导数各跳哪一个

点源有一个可以直接积分的基本解。若不把源放在整个体积里，而把它铺在分隔内外的球面上，就能构造两种不同的层势。一种让函数值连续、把源记在法向通量差里；另一种使法向导数对齐，却让函数值在表面换一层。球面的好处是这些符号和系数都能对每个球谐模态算清楚。

## 28.1 两种层势共用一个基本解，区别在源点求不求导

设 $n\ge3$、$B$ 为单位球、$\mathbb S^{n-1}=\partial B$，记 $\omega_{n-1}=|\mathbb S^{n-1}|$。取[第二十章](20_laplace_fundamental_solution_and_newton_potential.md)的归一化 $\Phi(x)=|x|^{2-n}/((n-2)\omega_{n-1})$，于是 $-\Delta\Phi=\delta_0$。对球面密度 $\mu$，定义
$$
 \begin{aligned}
 (\mathcal S\mu)(x)&=\int_{\mathbb S^{n-1}}\Phi(x-y)\mu(y)\,\mathrm d\sigma(y),\\
 (\mathcal D\mu)(x)&=\int_{\mathbb S^{n-1}}\partial_{\nu_y}\Phi(x-y)
                        \mu(y)\,\mathrm d\sigma(y),\qquad \nu_y=y.
 \end{aligned}
 \tag{28.1}
$$
导数 $\partial_{\nu_y}$ 是对源点 $y$ 的导数，不是对观测点 $x$。两势在球面外都是经典调和函数，特别在各开侧可对积分求导。我们用 $\gamma^-$、$\gamma^+$ 表示从内、外侧的边界值；两侧的 $\partial_r$ 都沿半径增加的方向（球外区域在内壁的外法线恰好是反方向）。

若 $\mu$ 有界，$\mathcal S\mu$ 在球面上也绝对可积且连续。原因是球面与半径 $\rho$ 小球的交面面积至多 $C\rho^{n-1}$；当小球中心不在球面，多扩大一倍半径并移到一个交点即可用同一估计。对近部按距离分成二进环带，核的 $|x-y|^{2-n}$ 奇性贡献总计至多 $C'\rho\|\mu\|_\infty$，远部普通连续。对双层势，我们这里只从内外逼近，不把球面上的奇异积分直接当成其中一侧。

## 28.2 单层势用一段向上和一段向下的幂接成

令 $Y_\ell$ 是 $\ell$ 次球谐，即 $\ell$ 次齐次调和多项式限制到单位球面的函数。极坐标公式给 $-\Delta_{\mathbb S^{n-1}}Y_\ell=\ell(\ell+n-2)Y_\ell$；对应的调和径向幂是 $r^\ell$ 与 $r^{-(\ell+n-2)}$。这是将 $r^\alpha Y_\ell$ 代入极坐标 Laplace 算子后，解 $\alpha(\alpha+n-2)=\ell(\ell+n-2)$ 得到的。

**定理 28.1（球谐单层势）。** 令 $M_\ell=\ell+n-2$、$N_\ell=2\ell+n-2=\ell+M_\ell$。对 $x=r\theta$，
$$
 (\mathcal S Y_\ell)(r\theta)=\frac{Y_\ell(\theta)}{N_\ell}
 \begin{cases}
 r^\ell,&0\le r<1,\\
 r^{-M_\ell},&r>1.
 \end{cases}
 \tag{28.2}
$$
两侧的迹相同，而外侧减内侧的径向导数等于 $-Y_\ell$。

**证明。** 把右边记为 $u$，其迹连续，因而分布梯度就是两侧普通梯度，不额外含函数值跳跃。分别在里面和外面用分部积分，$-\Delta u$ 的球面密度为 $\partial_r^-u-\partial_r^+u$。代入两个幂，该差是 $(\ell+M_\ell)Y_\ell/N_\ell=Y_\ell$。另一方面，对 (28.1) 的单层势用 Fubini 与基本解分布等式，也得到 $-\Delta\mathcal SY_\ell=Y_\ell\,\mathrm d\sigma$。两者的差是全空间的调和分布，由 Weyl 引理有光滑调和代表；两项在无穷远都趋于零，故由 Liouville 原理，差恒为零。导数的断言已经在计算源时得到。$\square$

这个证明没有通过积分把球谐的角度依赖直接算掉，而是让球面的源密度决定两支解如何接合。即使在 $\ell=0$ 的常数模态上，外侧的衰减幂仍不可省掉。

## 28.3 把源球沿半径移动，双层势自己从导数里出来

令 $\mathcal S_R\mu$ 在半径 $R$ 的球面上积分、密度用 $\mu(y/R)$。利用基本解的齐次性及面积缩放，
$$
 (\mathcal S_R\mu)(x)=R(\mathcal S\mu)(x/R).
$$
对固定 $x$ 不在单位球面，求 $R=1$ 处的导数。右端给 $\mathcal S\mu-x\cdot\nabla_x\mathcal S\mu$；左端换成单位球面积分后，面积导数给 $(n-1)\mathcal S\mu$，源位置导数给 $\mathcal D\mu$。因此
$$
 \mathcal D\mu=(2-n)\mathcal S\mu-x\cdot\nabla_x\mathcal S\mu .
 \tag{28.3}
$$
用定理 28.1 的两段幂，得到
$$
 (\mathcal D Y_\ell)(r\theta)=\frac{Y_\ell(\theta)}{N_\ell}
 \begin{cases}
 -M_\ell r^\ell,&0\le r<1,\\
 \ell r^{-M_\ell},&r>1.
 \end{cases}
 \tag{28.4}
$$
故双层的外侧减内侧迹是 $Y_\ell$，两侧的径向导数同为 $-\ell M_\ell Y_\ell/N_\ell$。和单层比较，双层恰好把跳跃从导数换到了函数本身。这个结论先对单个球谐及有限线性组合成立；[下一章](29_boundary_integral_solvers_and_spherical_trace_energy.md)再用它们的谱系数建立边界方程与适用的迹空间。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1　整个球面密度为一。** 分别求 $\mathcal S1$ 和 $\mathcal D1$ 在球内与球外的表达式；说明双层势为何在球外恒为零。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2　给三维的一阶角模态算具体场。** 令 $n=3$、$\mu(\theta)=\theta_1$。把两层势写为 $x_1,r$ 的函数，并分别核对函数值、径向导数的跳跃。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3　球放大以后，源密度会不会也要乘尺度。** 对半径 $R$ 球面，密度保持 $\mu(y/R)$。写出单层势关于 $R$ 的缩放，并证明在 $|x|=R$ 上它的外减内径向导数仍是 $-\mu$。双层势的缩放因子是多少？

</div>

<div data-mb-exercise="ch28-ex04">

**28.4　没有常数角模态时，远处少掉哪一项。** 对球谐有限和密度，证明若其平均为零，则单层势在无穷远为 $O(r^{1-n})$。为何双层势不论平均是否为零，都没有 $r^{2-n}$ 那一项？

</div>

<div data-mb-exercise="ch28-ex05">

**28.5　双层到底是什么分布源。** 对球谐有限和 $\mu$，用两侧分部积分及 (28.4) 证明，对任意测试函数 $\psi$，
$$
 \langle-\Delta\mathcal D\mu,\psi\rangle
          =\int_{\mathbb S^{n-1}}\mu\,\partial_r\psi\,\mathrm d\sigma.
$$
解释为什么这并不是单层的球面质量源。

</div>
