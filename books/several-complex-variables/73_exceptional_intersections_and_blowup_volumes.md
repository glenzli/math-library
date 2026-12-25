# 第七十三章　例外除子的自交、典范数和爆破体积

爆破后的例外曲线有正的 Kähler 面积，却有负的自交数。这两个符号并不冲突：前者测量一份正二形式在曲线上的积分，后者把例外曲线自己的除子类限制回自己，读出的是负的法丛。把这个限制算准以后，许多原理不同的量——严格变换的交数、典范丛的最高次积分和 Kähler 体积——都变成同一个积分公式的应用。

## 73.1　一个例外因子，可将积分降到例外除子上

设 $X$ 是紧致无边界复 $n$ 维流形，$n\ge2$，$\pi:\widetilde X\to X$ 是在一个点的爆破，$E\simeq\mathbb P^{n-1}$ 为例外除子，$\iota:E\hookrightarrow\widetilde X$ 为包含。由投影适当性，$\widetilde X$ 也紧致。记 $e=c_1(\mathcal O(E))\in H^2_{\mathrm{dR}}(\widetilde X,\mathbb R)$。对任一光滑闭的实次数 $2n-2$ 形式 $\alpha$，有
$$
                         \int_{\widetilde X} e\,[\alpha]
                               =\int_E\iota^*\alpha .
\tag{73.1}
$$
事实上取 $\mathcal O(E)$ 的简单零点截面和任一度量，[第六十三章](63_hypersurface_chern_numbers_and_poincare_lelong.md)的光滑 Poincaré–Lelong 式给 $[E]-c_1(\mathcal O(E),h)$ 是外微分的流，和闭的 $\alpha$ 配对为零；即使 $\alpha$ 不是纯型，流也只测试它的恰当类型分量，分部积分仍可直接用 $d\alpha=0$。这里和下文类的乘积都在实 de Rham 上同调环中，积分用光滑代表计算且与代表无关。

根据[第七十一章](71_strict_transforms_and_canonical_discrepancy.md)，$\iota^*\mathcal O(E)\simeq\mathcal O_{\mathbb P^{n-1}}(-1)$。又因 $\pi\circ\iota$ 是常值映射，任何正次数类从 $X$ 拉到 $E$ 后为零。所以得到两种不同的积分规则：
$$
       \int_{\widetilde X} e^{\,n}
                     =\int_E(-[\omega_{\mathrm{FS}}])^{n-1}=(-1)^{n-1},
       \qquad
       \int_{\widetilde X} e^{\,j}\,\pi^*\beta=0
           \quad(1\le j\le n-1,\ \deg\beta=2n-2j).
\tag{73.2}
$$
后式用 (73.1) 拿掉一个 $e$ 后，就遇到 $\iota^*\pi^*\beta=0$。此外若 $\beta$ 为 $X$ 上最高次数类，则 $\int_{\widetilde X}\pi^*\beta=\int_X\beta$，因为去掉 $p$ 和 $E$ 后投影是保复定向的微分同胚，删去的点和正余维子流形对光滑顶形式的积分为零。

## 73.2　体积减少一项，典范数改变一项

若 $X$ 有 Kähler 形式 $\omega$，则[第七十二章](72_kahler_metrics_on_point_blowups.md)的形式 $\widetilde\omega_\epsilon$ 对充分小的正 $\epsilon$ 给 Kähler 类 $\pi^*[\omega]-\epsilon e$。各混合项的积分由 (73.2) 为零，唯一额外的项是
$(-\epsilon)^n\int e^n=-\epsilon^n$，所以
$$
                   \int_{\widetilde X}\widetilde\omega_\epsilon^n
                                =\int_X\omega^n-\epsilon^n .
\tag{73.3}
$$
实际 Riemann 体积应再除以 $n!$。这里只为实际可取为正的形式解释体积；不能将任意的 $\epsilon$ 代进 (73.3) 之后宣称仍有 Kähler 形式。

将 (71.2) 的典范丛等式取第一 Chern 类，则
$c_1(K_{\widetilde X})=\pi^*c_1(K_X)+(n-1)e$。
同样按 (73.2) 展开，
$$
            \int_{\widetilde X}c_1(K_{\widetilde X})^n
                        =\int_X c_1(K_X)^n+(-1)^{n-1}(n-1)^n .
\tag{73.4}
$$
在复曲面上这就是 $K_{\widetilde X}^{\,2}=K_X^2-1$，其中 $K_X^2$ 是 $c_1(K_X)^2$ 的积分。例外曲线的自交为 $-1$ 恰是 (73.2) 在 $n=2$ 的取值。

## 73.3　曲面的严格变换为何交得更少

设 $X$ 现在是复曲面，$C,D$ 分别为某全纯线丛 $L_C,L_D$ 的非零全纯截面给出的有效除子。允许局部方程有重数；定义 $C\cdot D=\int_X c_1(L_C)c_1(L_D)$。在爆破点的局部方程消失重数分别为 $m_C,m_D$（不经过该点时设对应重数为零）。根据 (71.3)，沿 $E$ 将拉回截面除以 $\mathcal O(E)$ 的规范截面的 $m_C$ 次幂，可得到
$\pi^*L_C\otimes\mathcal O(-m_C E)$ 的全纯截面：在 $E$ 的补集是普通除法，局部 (71.3) 使商在 $E$ 附近全纯，且不再含共有例外因子。其除子是严格变换，保留除开 $E$ 后各分支原先的重数。对 $D$ 同理。故
$$
                         \widetilde C\cdot\widetilde D
                                     = C\cdot D-m_Cm_D .
\tag{73.5}
$$
两次混合项均为零，末项正是 $m_Cm_D\int e^2=-m_Cm_D$。例如两条不同射影直线在爆破前交数为 $1$；若爆破其交点，两条严格变换的交数降到零，几何上它们取各自方向落到例外曲线的不同点，不再相交。公式 (73.5) 的积分定义还适用于自交，不需要实际找两条不同的曲线。

## 习题

<div data-mb-exercise="ch73-ex01">

**练习 73.1。** 在 $\mathbb P^2$ 爆破一点，记 $h=\pi^*[\omega_{\mathrm{FS}}]$、$e=c_1(\mathcal O(E))$。求 $\int h^2,\int he,\int e^2$；再用这些数计算爆破后的 $K^2$。

</div>

<div data-mb-exercise="ch73-ex02">

**练习 73.2。** 在 $\mathbb P^2$ 中取两条不同直线 $C,D$。分别爆破它们的交点、只在 $C$ 上的一点，以及不在两条线上的一点，求三种严格变换的交数，并解释哪一种情形几何上失去原交点。

</div>

<div data-mb-exercise="ch73-ex03">

**练习 73.3。** 在 $\mathbb P^3$ 爆破一点，求 $\int c_1(K_{\widetilde X})^3$ 和 $\int c_1(T\widetilde X)^3$。同时写出标准 Fubini–Study 类按 (72.4) 修正后的三次积分。

</div>

<div data-mb-exercise="ch73-ex04">

**练习 73.4。** 在紧致复曲面上爆破 $r\ge1$ 个互异的点，记例外类 $e_i$。证明 $\int e_i e_j=0$ 对 $i\ne j$，并导出 $K^2$ 的总改变量及 $\widetilde C\cdot\widetilde D$ 的相应公式。

</div>

<div data-mb-exercise="ch73-ex05">

**练习 73.5。** 在 $\mathbb P^2$ 爆破 $p=[1:0:0]$，证明 $h-\epsilon e$ 是 Kähler 类的充要条件为 $0<\epsilon<1$。证明必要性时限制到例外曲线和一条过 $p$ 的直线的严格变换；证明充分性时用图像模型
$\{([Z],[u:v]):Z_1v=Z_2u\}\subset\mathbb P^2\times\mathbb P^1$
及两投影，先证明第二投影拉回的射影直线类是 $h-e$。

</div>

[本章习题解答](SOLUTIONS.md#第七十三章)
