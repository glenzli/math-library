# 第四十三章　系数不连续时，梯度还能比能量要求的多可积多少

前面用 Harnack 不等式得到了弱解自身的 Hölder 连续代表，但这并不告诉我们，解在小尺度上变化得有多快。对梯度来说，自然起点是能量给出的平方可积。即使矩阵系数只有可测性，方程仍保证梯度比平方多一点可积性；原因并不是可以对系数求导，而是局部能量能由一个较低阶的梯度平均控制。我们先把这条逆向比较接到上一章，再算一个在原点呈尖峰的解，读出这个提升为什么不能随便变大。

## 43.1 把弱方程的能量降到更低的指数

设 $n\ge2$，实矩阵场 $A(x)$ 可测，且几乎处处满足
$$
 \xi\cdot A(x)\xi\ge\lambda |\xi|^2,\qquad
 |A(x)\xi|\le \Lambda|\xi|
 \qquad(\xi\in\mathbb R^n),\qquad 0<\lambda\le\Lambda .
 \tag{43.1}
$$
不要求 $A$ 对称。设 $u\in W^{1,2}_{\mathrm{loc}}(\Omega)$ 实值，满足 $\int A\nabla u\cdot\nabla\varphi=0$ 对每个紧支撑光滑测试函数成立。只要测试函数支撑固定在内点区域，由连续性和稠密性也允许 $W^{1,2}_0$ 测试。

**命题 43.1（Caccioppoli–Sobolev 反向估计）。** 对 $2B\Subset\Omega$，
$$
 (A_B|\nabla u|^2)^{1/2}
       \le C (A_{2B}|\nabla u|^a)^{1/a},
 \qquad
 a=\begin{cases}
       2n/(n+2),& n\ge3,\\
       4/3,& n=2,
    \end{cases}
 \tag{43.2}
$$
其中 $A_B$ 为平均算子，常数只依赖于 $n$ 和 $\Lambda/\lambda$。

**证明。** 取 $B$ 的半径为 $r$，$\zeta$ 为在 $B$ 上等于一、支撑于 $2B$ 的光滑截断，$|\nabla\zeta|\le c_n/r$。对任意实常数 $c$，$\varphi=\zeta^2(u-c)$ 是可用的测试。展开并利用 (43.1) 与 Cauchy–Schwarz 得
$$
 \lambda\int \zeta^2|\nabla u|^2
 \le 2\Lambda
       \left(\int\zeta^2|\nabla u|^2\right)^{1/2}
       \left(\int |u-c|^2|\nabla\zeta|^2\right)^{1/2}.
$$
如第一个积分非零，两边除以其平方根再平方；为零时估计显然也成立。因此
$$
       (A_B|\nabla u|^2)^{1/2}
       \le \frac{C_1}{r}\,(A_{2B}|u-c|^2)^{1/2}.
 \tag{43.3}
$$
在 $2B$ 上取 $c=A_{2B}u$，使用球上的 Sobolev–Poincaré 不等式。$n\ge3$ 时，$a^*=na/(n-a)=2$；$n=2$ 取 $a=4/3$ 时 $a^*=4$，对平均值再用 Hölder 降到 $2$。由单位球缩放，所得都是 $(A_{2B}|u-c|^2)^{1/2}\le C_2 r (A_{2B}|\nabla u|^a)^{1/a}$，与 (43.3) 中的 $r^{-1}$ 对消，得到 (43.2)。$\square$

## 43.2 Meyers 的内点高阶可积

**定理 43.2（齐次方程的内点 Meyers 估计）。** 对上述 $A,u$，存在 $p_0>2$ 和有限 $C$，只依赖于 $n,\Lambda/\lambda$，满足对每个 $B_{2R}\Subset\Omega$，
$$
 (A_{B_R}|\nabla u|^{p_0})^{1/p_0}
         \le C (A_{B_{2R}}|\nabla u|^2)^{1/2}.
 \tag{43.4}
$$

**证明。** 令 $g=|\nabla u|^a$，$q=2/a>1$。$(A_B g^q)^{1/q}$ 正是 $(A_B|\nabla u|^2)^{a/2}$。将 (43.2) 取 $a$ 次幂，得到上章的反向 Hölder 假设 (42.1)，而 $g^q=|\nabla u|^2$ 的可积性已知。由 (42.2)，$(A_{B_R}g^{q+\epsilon})^{1/(q+\epsilon)}\le C (A_{B_{2R}}g^q)^{1/q}$。再取 $1/a$ 次幂，$p_0=a(q+\epsilon)=2+a\epsilon$，即 (43.4)。$\square$

只要 $2\le p\le p_0$，在 $B_R$ 上再用 Hölder 就得到相同形式的 $L^p$ 估计。本章只证明齐次方程和内点球的结论，未声称在任意边界附近或任意右端下可直接套用。(43.4) 给的是梯度的一阶积分提升，既没有对 $A$ 取导数，也不推出梯度连续。

## 43.3 算出一个确实会卡在有限指数的解

在平面单位圆盘中用极坐标，在 $r>0$ 取径向单位向量 $e_r$、角向单位向量 $e_\theta$。固定 $0<\beta<1$，令
$$
 A=e_r\otimes e_r+\beta^2 e_\theta\otimes e_\theta,\qquad
 u(r,\theta)=r^\beta\cos\theta,\quad u(0)=0.
 \tag{43.5}
$$
这里 $v\otimes v$ 表示 $w\mapsto(v\cdot w)v$。在原点任意补入一个满足 (43.1) 的值，不影响积分。系数沿径向和切向的特征值分别为 $1,\beta^2$，正好满足 $\Lambda=1,\lambda=\beta^2$。其在穿孔圆盘上光滑，却没有与方向无关的原点极限。

**命题 43.3（尖点的指数上限）。** (43.5) 给出全圆盘上的 $W^{1,2}$ 弱解。任取 $0<\rho<1$、$1\le p<\infty$，其梯度在 $B_\rho$ 中属于 $L^p$ 当且仅当 $p<2/(1-\beta)$。

**证明。** 直接求得
$$
 \nabla u=r^{\beta-1}(\beta\cos\theta\,e_r-\sin\theta\,e_\theta),
 \qquad
 A\nabla u=r^{\beta-1}(\beta\cos\theta\,e_r-\beta^2\sin\theta\,e_\theta).
$$
代入极坐标散度 $r^{-1}\partial_r(rF_r)+r^{-1}\partial_\theta F_\theta$，两项分别为 $\beta^2 r^{\beta-2}\cos\theta$ 与其相反数。原点附近渐近梯度确是弱梯度：在挖去半径 $\delta$ 的小圆盘上分部积分，用 $|u|\le\delta^\beta$ 和圆周长 $2\pi\delta$，边界项随 $\delta\to0$ 消失；候选梯度显然平方可积，因为 $\beta>0$。再将 $A\nabla u$ 对测试函数分部积分，被挖去圆周上的法向分量绝对值至多 $\beta\delta^{\beta-1}$，累积边界项至多 $2\pi\beta\|\varphi\|_\infty\delta^\beta$，仍趋零。因此这里没有残留的原点点源。

另一方面，$\beta r^{\beta-1}\le|\nabla u|\le r^{\beta-1}$。故 $L^p$ 可积性等价于 $\int_0^\rho r^{1-p(1-\beta)}\,dr<\infty$；这正是 $p<2/(1-\beta)$。达到端点时按对数发散。$\square$

用对比度 $\kappa=\Lambda/\lambda$ 表示，(43.5) 的上端点等于 $2/(1-\kappa^{-1/2})$，可随 $\kappa\to\infty$ 任意靠近 $2$。这个例子说明不能在所有对比度下共用一个固定的指数增量；它并没有证明这个上端点对任意固定对比度的所有方程都是最优下界。例如在更高维，可将尖点沿另外的变量延伸，仍读到同一个二维横截面临界积分。

历史来源可参看 [Meyers 的原始论文](https://www.numdam.org/item/ASNSP_1963_3_17_3_189_0/)；其范围比本章的齐次内点情形更广。

## 习题

<div data-mb-exercise="ch43-ex01">

**43.1** 把齐次弱式改成 $\int A\nabla u\cdot\nabla\varphi=\int F\cdot\nabla\varphi$，$F$ 局部平方可积。用相同的测试函数证明
$$
 \int\zeta^2|\nabla u|^2\le C_{\lambda,\Lambda}
     \left(\int |u-c|^2|\nabla\zeta|^2+\int\zeta^2|F|^2\right).
$$
指出只凭这条式子，为什么还不能将齐次的高阶可积结论直接用于只平方可积的任意 $F$。

</div>

<div data-mb-exercise="ch43-ex02">

**43.2** 在一维连通区间中，设 $\lambda\le a(x)\le\Lambda$，弱解满足 $(a u')'=0$。证明梯度局部本质有界，且若 $I\subset 2I\Subset\Omega$，
$$
       \|u'\|_{L^\infty(I)}
            \le(\Lambda/\lambda)(A_{2I}|u'|^2)^{1/2}.
$$
解释这里为什么不需要有更低指数的 Sobolev–Poincaré 步骤。

</div>

<div data-mb-exercise="ch43-ex03">

**43.3** 对 (43.5) 求出精确积分 $\int_{B_\rho}|\nabla u|^2$。再计算圆周 $r=\rho$ 上的有符号总法向通量，并与证明弱方程时所用的测试边界项区分开。

</div>

<div data-mb-exercise="ch43-ex04">

**43.4** 保持 (43.5) 的矩阵 $A$，在穿孔圆盘上寻找形如 $v=r^\gamma\cos(m\theta)$ 的非零解，其中 $m\ge1$ 是整数。求所有允许的 $\gamma$，哪一支可作为全圆盘的 $W^{1,2}$ 弱解；再判断该支梯度何时本质有界。

</div>

<div data-mb-exercise="ch43-ex05">

**43.5** 在 $\mathbb R^n$ 中取变量 $(x',y)$，其中 $x'\in\mathbb R^2$。局部令 $u(x',y)=u_0(x')$，矩阵为 $\operatorname{diag}(A_0(x'),I_{n-2})$，$u_0,A_0$ 来自 (43.5)。证明它仍是弱解，且在包含 $x'=0$ 的小球上梯度的临界指数没有换成 $n/(1-\beta)$。

</div>

[本章习题解答](SOLUTIONS.md#第四十三章)
