# 第四十二章　有了边界，平方估计还剩下哪一项

在全空间里，带权分部积分只留下体积分中的权重曲率。把同一个计算搬到一个有界域，如果不管表面项，结论甚至会违背已经看到的 Hartogs 现象。正确的伴随边界条件会消掉第一次分部积分的表面项，但第二次还有一项。它既不测量法向方向，也不是可以任意丢掉的误差，读出的正是边界的复切 Levi 型。

## 42.1　先从 Green 公式认出边界条件

令 $D\subset\mathbb C^n$ 为有界开集，允许不连通。假定有一个定义在 $\overline D$ 的开邻域上的实值光滑函数 $\rho$，在内部为负，在边界为零且 $\nabla\rho\ne0$，并在边界附近以负侧给出 $D$。设 $\phi$ 是定义于 $\overline D$ 的开邻域的实值 $C^2$ 权重。沿用[第二十四章](24_weighted_dbar_basic_identity_and_hormander_solvability.md)的 $\langle a,b\rangle_\phi=\int_D a\bar b e^{-\phi}\,\mathrm dV$（对第一变量线性），形式上用正交的递增楔积基。记
$$
 D_j=\partial_{\bar z_j},\qquad
 D_j^\sharp=-\partial_{z_j}+\phi_{z_j}.
$$
$D_j^\sharp$ 暂只表示形式伴随表达式。由实变量 Green 公式分别处理 $x_j,y_j$，得到
$$
 \langle D_j a,b\rangle_\phi
 =\langle a,D_j^\sharp b\rangle_\phi+
   \int_{\partial D}a\bar b\,\frac{\rho_{\bar z_j}}{|\nabla\rho|}
                    e^{-\phi}\,\mathrm dS .
\tag{42.1}
$$
这里 $\mathrm dS$ 是实欧氏表面测度，外法向为 $\nabla\rho/|\nabla\rho|$；系数中的 $1/2$ 已包含在 $\rho_{\bar z_j}$ 中。

令 $T$、$S$ 分别为 $L^2_\phi$ 中从函数到 $(0,1)$ 形式、从 $(0,1)$ 到 $(0,2)$ 形式的最大弱 $\bar\partial$ 算子。对 $v=\sum_j v_j\,\mathrm d\bar z_j$，将 (42.1) 求和发现：要让 $v$ 成为一个可不留下表面项的伴随测试，必须要求
$$
 b(v):=\sum_j\rho_{z_j}v_j=0 \quad \text{于 }\partial D.
\tag{42.2}
$$
这恰好说系数向量 $(v_1,\ldots,v_n)$ 在边界复切。为把形式计算送到实际的弱算子，下面调用一个明确的逼近结果。

**外部输入定理（Hörmander 的边界图范数稠密性）。** 若 $D$ 有 $C^2$ 边界，$\phi$ 在闭域上为 $C^1$，则闭域上的 $C^1$ 函数在 $\operatorname{Dom}T$ 中按 $\|u\|_\phi+\|Tu\|_\phi$ 稠密；闭域上 $C^1$ 且属于 $\operatorname{Dom}T^*$ 的 $(0,1)$ 形式在 $\operatorname{Dom}T^*\cap\operatorname{Dom}S$ 中按 $\|v\|_\phi+\|T^*v\|_\phi+\|Sv\|_\phi$ 稠密。这里闭域上的 $C^1$ 取其邻域函数的限制。使用的是 [Hörmander，Acta Mathematica 113 (1965)，Proposition 2.1.1，第 100 页](https://doi.org/10.1007/BF02391775) 在 $(0,1)$ 次数的版本；本章不重证边界正则化的图范数逼近。

有了第一条稠密性，对闭域上的 $C^1$ 形式，(42.2) 足以使 (42.1) 从闭域上 $C^1$ 的测试函数延伸到 $\operatorname{Dom} T$，故 $T^*v=\sum_jD_j^\sharp v_j$。反过来，若这种形式已在 $\operatorname{Dom}T^*$，内部测试读出的分布表达式也是 $\sum_jD_j^\sharp v_j$；因此 (42.1) 的表面项对所有闭域上 $C^1$ 测试函数均为零。用 $u=b(v)$ 作为测试，就得到 $\int_{\partial D}|b(v)|^2 e^{-\phi}/|\nabla\rho|\,\mathrm dS=0$，故 (42.2) 必须成立。

## 42.2　第二个表面项就是切向 Levi 型

**命题 42.1（带边界的 Morrey–Kohn–Hörmander 恒等式）。** 在上面的假设下，对满足 (42.2) 的 $C^1$ 形式，
$$
\begin{aligned}
 \|T^*v\|_\phi^2+\|Sv\|_\phi^2
  &=\sum_{j,k}\|D_kv_j\|_\phi^2\\
  &\quad+\int_D\sum_{j,k}\phi_{j\bar k}\,v_j\overline{v_k}\,e^{-\phi}\,\mathrm dV
    +\int_{\partial D}\sum_{j,k}\rho_{j\bar k}\,v_j\overline{v_k}
                      \frac{e^{-\phi}}{|\nabla\rho|}\,\mathrm dS .
\end{aligned}
\tag{42.3}
$$

**证明。** 先对任意闭域上 $C^2$ 的形式，用 (42.1) 展开 $\|\sum_jD_j^\sharp v_j\|_\phi^2$。把右因子的 $D_k^\sharp$ 移到左边，交换 $D_kD_j^\sharp$（交换子是 $\phi_{j\bar k}$），再把 $D_j^\sharp$ 移回右边。所得体积分正是第二十四章的计算，和 $\|Sv\|_\phi^2$ 相加后，混合一阶项互相抵消，给出 (42.3) 的两项体积分。两次移导数的表面项依次为
$$
 -\int_{\partial D}
 \left(\sum_jD_j^\sharp v_j\right)\overline{b(v)}
                  \frac{e^{-\phi}}{|\nabla\rho|}\,\mathrm dS,\qquad
 -\int_{\partial D}\sum_{j,k}\rho_{z_j}\overline{v_k}D_kv_j
                  \frac{e^{-\phi}}{|\nabla\rho|}\,\mathrm dS .
\tag{42.4}
$$
上面尚未化简的恒等式只用到 $v$ 的一阶导数，可用邻域上的光滑逼近在 $C^1(\overline D)$ 中取极限，因此也对闭域上 $C^1$ 的形式成立。

现在施加 (42.2)。第一个表面项消失。在边界上 $V=\sum_k\overline{v_k}D_k$ 是复值切向微分算子，因为 $V\rho=\overline{b(v)}=0$，即它的实部和虚部均为实切向。又 $b(v)=0$ 于边界，所以 $Vb(v)=0$。展开得到
$$
 \sum_{j,k}\rho_{z_j}\overline{v_k}D_kv_j
      =-\sum_{j,k}\rho_{j\bar k}v_j\overline{v_k}.
$$
代入 (42.4) 的第二项，便得到边界 Levi 型前的正号与准确系数。$\square$

## 42.3　从边界读数得到实际的弱解

**推论 42.2。** 若 $\rho$ 的 Levi 型在边界的复切空间半正定，并且 $\mathcal L_\phi(z;\xi)\ge c\|\xi\|_2^2$ 于 $D$，其中 $c>0$ 为常数，则
$$
 c\|v\|_\phi^2\le\|T^*v\|_\phi^2+\|Sv\|_\phi^2
    \qquad(v\in\operatorname{Dom}T^*\cap\operatorname{Dom}S).
\tag{42.5}
$$
对每个 $L^2_\phi$ 的弱闭 $(0,1)$ 形式 $f$，存在弱解 $\bar\partial u=f$ 且 $\|u\|_\phi^2\le c^{-1}\|f\|_\phi^2$。

**证明。** 先在 $C^1$ 伴随核心上用 (42.3)。因为 (42.2)，边界项非负；又体积的权重 Levi 项至少为 $c\|v\|_\phi^2$。按上述共同图范数稠密性将所得不等式送到弱定义域，不需要把边界迹本身延伸给任意弱形式。

解的构造同第二十四章定理 24.3 的 Hilbert 空间论证。$T,S$ 由分布导数定义，闭且稠密定义，且 $\operatorname{Ran}T\subset\ker S$。对 $v\in\operatorname{Dom}T^*$，取它在闭子空间 $\ker S$ 上的正交投影 $v_0$。余项与 $\operatorname{Ran}T$ 正交，故属于 $\ker T^*$。因此 $v_0$ 同时在两个定义域，$Sv_0=0$、$T^*v_0=T^*v$。若 $Sf=0$，则
$$
 |\langle v,f\rangle_\phi|
   =|\langle v_0,f\rangle_\phi|
   \le c^{-1/2}\|T^*v\|_\phi\|f\|_\phi.
$$
在线性空间 $\operatorname{Ran}T^*$ 上延拓线性泛函 $T^*v\mapsto\langle v,f\rangle_\phi$，再由 Riesz 表示得到 $u$，满足 $\langle T^*v,u\rangle_\phi=\langle v,f\rangle_\phi$，且范数不超过 $c^{-1/2}\|f\|_\phi$。以紧支撑形式测试并取共轭，就是所求的分布方程。$\square$

以 $\rho=\|z\|_2^2-1$ 的单位球为例，边界 Levi 项是 $\tfrac12\int_{\partial D}\|v\|_2^2 e^{-\phi}\,\mathrm dS$，$\tfrac12$ 来自 $|\nabla\rho|=2$，不是另一个权重选择。这正说明在有边界的恒等式里，即使体积权重取常数，几何项也可以严格为正。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 在单位球上证明 (42.2) 等价于 $\sum_j\overline z_jv_j=0$，并算出 (42.3) 的边界项。若权重 $\phi=a\|z\|_2^2$，$a>0$，(42.5) 可以取哪个常数？

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 在 $\mathbb C^2$ 的单位球中取未加权的 $v=\bar z_2\,\mathrm d\bar z_1-\bar z_1\,\mathrm d\bar z_2$。检查边界条件，并直接计算 (42.3) 两边。可用单位球的表面积等于四倍体积。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 设 $\widetilde\rho=h\rho$，其中 $h$ 光滑且在边界为正。证明更换为 $\widetilde\rho$ 后，(42.2) 给相同边界条件，且在满足该条件时 (42.3) 的边界项不变。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 对一维有光滑边界的有界开集，说明 (42.2) 迫使 $v$ 的系数在边界消失，所以无论定义函数在法向上的 Levi 值为何，(42.3) 的表面项都是零。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 对有界 Levi 拟凸域，假设 $D\subset\{\|z\|_2<R\}$。取 $\phi(z)=a\|z\|_2^2$，推出对未加权平方可积的弱闭形式 $f$，有一个弱解满足 $\|u\|_{L^2(D)}^2\le e^{aR^2}a^{-1}\|f\|_{L^2(D)}^2$，并选择使这一上界最小的 $a>0$。

</div>

[本章习题解答](SOLUTIONS.md#第四十二章)
