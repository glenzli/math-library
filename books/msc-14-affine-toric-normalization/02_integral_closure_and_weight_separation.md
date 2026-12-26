# 第二章　正规化如何补齐单项式

上一章中，点 $(1,1)$ 位于锥的内部却没有出现在原指数半群中。它对应单项式 $xy$，虽然环内没有 $xy$，但它的平方可以由原来的单项式相乘得到。正规化会补入这样的分式。还要排除另一种可能：是否存在含锥外指数的和式，能靠不同项抵消而满足首一方程？要处理这类和式，需要在同一个分式域里比较各项的最小权重。

## 2.1　半群环与公共分式域

沿用上一章的 $S,M,C,\overline S$，令 $k$ 为任意域。**半群环** $k[S]$ 以形式单项式 $\chi^s$（$s\in S$）为一组 $k$-基，乘法为 $\chi^s\chi^{s'}=\chi^{s+s'}$。对整个加法群 $M$ 用相同公式定义群环 $k[M]$。选定 $M$ 的一组格基 $e_1,\ldots,e_r$，则 $k[M]$ 是 Laurent 多项式环 $k[z_1^{\pm1},\ldots,z_r^{\pm1}]$，其中 $z_i=\chi^{e_i}$。所以 $k[S]\subseteq k[\overline S]\subseteq k[M]$ 都是整域。

**命题 2.1（同一个环面与分式域）。** 这三个环的分式域相同。将 $\chi^{a_1+\cdots+a_n}$ 变成可逆元后，$k[S]$ 和 $k[\overline S]$ 都变成 $k[M]$。

**证明。** 每个 $m\in M=\mathbb ZS$ 都能写成 $s-s'$，其中 $s,s'\in S$，因此 $\chi^m=\chi^s/\chi^{s'}$ 属于 $k[S]$ 的分式域。任一 $k[M]$ 元素由有限多个这样的单项式相加，故三个环给出同一个分式域。记 $u=\chi^{a_1+\cdots+a_n}$。在局部化中，$\chi^{a_i}$ 的逆为 $\chi^{\sum_{j\ne i}a_j}/u$，所以能表示所有 $M$ 中的指数。另一方面，$u$ 在 $k[M]$ 已经可逆，两种局部化都包含于该环，故等式成立。$\square$

在几何上，$X_S=\operatorname{Spec}k[S]$ 的开集 $D(u)$ 是环面 $\operatorname{Spec} k[M]$。它是整概形上的非空主开集，因而稠密。饱和后的仿射概形在同一个主开集上给出相同的环面。

## 2.2　分离锥外指数的线性权重

**引理 2.2（分离一个锥外点）。** 对任意 $m\in M_{\mathbb R}\setminus C$，存在实线性函数 $\ell:M_{\mathbb R}\to\mathbb R$，使 $\ell(x)\geq0$ 对所有 $x\in C$ 成立，但 $\ell(m)<0$。

**证明。** 选一个欧氏内积。由引理 1.1，$C$ 是闭集，并且含 $0$，所以在 $C$ 中可找离 $m$ 最近的点 $p$。为说明存在性，只需在 $C$ 与以 $m$ 为中心、半径 $\lVert m\rVert$ 的闭球的非空紧交集上取最小值。对任意 $x\in C$，线段 $p+t(x-p)$（$0\leq t\leq1$）仍在 $C$。比较这条线段起点处的距离平方，得

$$
0\leq\lim_{t\downarrow0}
\frac{\lVert p+t(x-p)-m\rVert^2-\lVert p-m\rVert^2}{2t}
=\langle p-m,x-p\rangle.
$$

把 $x=0$ 与 $x=2p$ 分别代入，得 $\langle p-m,p\rangle=0$。故取 $\ell(x)=\langle p-m,x\rangle$，可得 $\ell(x)\geq0$ 对所有 $x\in C$ 成立，而 $\ell(m)=-\lVert p-m\rVert^2<0$。$\square$

对这样的权重，任一非零 $f=\sum_m c_m\chi^m\in k[M]$ 的**最小权重**为

$$
v_\ell(f)=\min_{c_m\ne0}\ell(m).
$$

取所有达到最小值的项之和，记为 $f_{\min}$。若 $f,g$ 非零，则 $fg$ 在权重 $v_\ell(f)+v_\ell(g)$ 上的部分恰为 $f_{\min}g_{\min}$。来自其他项的乘积权重严格更大，而 $k[M]$ 是整域，所以 $f_{\min}g_{\min}\ne0$。因此

$$
v_\ell(fg)=v_\ell(f)+v_\ell(g).
$$

例如以第一坐标作权重，$x^{-1}+y$ 与 $x^{-1}-y$ 的最小权重均为 $-1$。即使中间项抵消，其乘积的 $x^{-2}$ 项仍在，最小权重为 $-2$。

## 2.3　整闭包恰是饱和半群环

一个分式对环 $A$ **整**，是指它满足系数在 $A$ 中的首一多项式。整域 $A$ 在自身分式域中所有整元素组成的环称为**整闭包**。若整闭包等于 $A$，就说 $A$ 整闭。

**定理 2.3（仿射单项式环的正规化）。** 在公共分式域中，$k[S]$ 的整闭包为 $k[\overline S]=k[C\cap M]$。它作为 $k[S]$-模有限生成。因此 $k[S]$ 整闭当且仅当 $S$ 饱和。

**证明。** 写 $A=k[S]$、$B=k[\overline S]$。命题 1.3 的平移覆盖说明每个 $B$ 的基单项式可写成 $\chi^b\chi^s$，其中 $b\in D$、$s\in S$。因此有限组 $\chi^b$ 生成整个 $A$-模 $B$。有限环扩张是整扩张，故 $B$ 包含于整闭包。对于其中的单个基单项式，若 $dm\in S$，也可直接用首一式 $T^d-\chi^{dm}$ 验证 $\chi^m$ 对 $A$ 整。 [Stacks Project，引理 10.36.3](https://stacks.math.columbia.edu/tag/00GK)

反过来，设非零分式 $f$ 对 $A$ 整。因为 $A\subseteq k[M]$，同一个首一式也表明 $f$ 对 $k[M]$ 整。多项式环在域上是唯一分解整域。将变量变为单位时，只会从素因子分解中删去所倒置变量的因子，其余素因子的指数不变，所以 $k[M]$ 也是唯一分解整域，从而整闭。于是 $f\in k[M]$，已经是一组有限的 Laurent 单项式之和。 [Stacks Project，引理 10.120.10](https://stacks.math.columbia.edu/tag/0BC1) · [引理 10.120.11](https://stacks.math.columbia.edu/tag/0AFV)

若 $f$ 有一个非零系数项的指数 $m$ 位于 $C$ 外，用引理 2.2 选择 $\ell$，则 $v=v_\ell(f)\leq\ell(m)<0$。每个 $A$ 的非零元素的最小权重都非负。在首一关系

$$
f^d+\sum_{i=0}^{d-1}c_i f^i=0,\qquad c_i\in A,
$$

中，$f^d$ 的最低权重为 $dv$。若 $c_i$ 非零，$c_i f^i$ 的最低权重至少为 $iv>dv$。因此 $f^d$ 在最低权重上的非零部分没有其他项能抵消，矛盾。故 $f$ 所有非零系数项的指数均在 $C\cap M$ 中，即 $f\in B$。零元也在 $B$ 中，整闭包的等式得证。最后，两个单项式环相等当且仅当指数集相等，因为 Laurent 单项式线性无关。$\square$

仿射整概形的正规化由其坐标环在分式域中的整闭包给出，因此 $\operatorname{Spec}k[C\cap M]\to X_S$ 是有限正规化态射，并在公共环面上为恒等。复数域上的环面表述见 Cox–Little–Schenck，命题 1.3.8。这里的证明也适用于其他域，并且只在指数格中使用实线性权重。 [Stacks Project，引理 29.55.5](https://stacks.math.columbia.edu/tag/035Q) · [《Toric Varieties》，命题 1.3.8](https://pi.math.cornell.edu/~tsh/cornell-only/cox-little-schenck-toric.pdf#page=61)

## 2.4　从缺口读出正规化新增的项

**例题 2.4（尖点）。** 对 $A=k[t^2,t^3]$，$t=t^3/t^2$ 已在分式域中，且 $t$ 满足首一式 $T^2-t^2$。因为 $\mathbb N\{2,3\}$ 缺失的非负指数只有 $1$，整闭包为 $k[t]$，新增指数对应 $t$。更一般的曲线缺口与导理想可参见目录中《双有理几何》的相关章节。

**例题 2.5（两个二维缺口）。** 上一章例题 1.4 给出 $A=k[x,y^2,y^3,x^2y]$，其生成格为 $\mathbb Z^2$，生成锥为第一象限。由定理 2.3，整闭包为 $k[x,y]$。两个缺口对应 $y,xy$，它们都在原分式域中，因为 $y=y^3/y^2$。特别地，$(xy)^2=x^2y^2\in A$，与内点 $(1,1)$ 乘以二后进入 $S$ 相符。线性独立性说明 $k[x,y]/A$ 作为 $k$-向量空间恰由 $y,xy$ 的陪集张成。作为 $A$-模，整闭包只需 $1,y$ 两个生成元，因为 $xy$ 已由 $x$ 乘 $y$ 得到。

## 2.5　习题

<div data-mb-exercise="atn-integral-outside-field">

**习题 2.1。** 取 $A=k[x^2,y^2]\subset k[x,y]$。确定 $A$ 的正规化及自身分式域。验证 $xy$ 在较大的 $k(x,y)$ 中对 $A$ 整，却不属于 $A$ 的分式域。

</div>

<div data-mb-exercise="atn-weight-cancellation">

**习题 2.2。** 设 $A=k[x^2,y^2,xy,x^3]$。先验证 $x,y$ 都在其分式域，求 $x^{-1}+y$ 与 $x^{-1}-y$ 之积按第一指数坐标计算的最小权重。再用同一权重判断 $x^{-1}+y$ 是否对 $A$ 整，并判断 $x+y$ 是否对 $A$ 整。

</div>

<div data-mb-exercise="atn-residue-module">

**习题 2.3。** 令 $A=k[x^3,y^2,xy]$，求正规化。按习题 1.4 的六个格点余项，写出正规化作为 $k[x^3,y^2]$-模的一组基，并验证它们也是正规化作为 $A$-模的一组生成元。

</div>

<div data-mb-exercise="atn-tilted-weight">

**习题 2.4。** 取 $A=k[x,xy,xy^2,xy^3]$。先说明 $y\in\operatorname{Frac}(A)$，再利用习题 1.5 的两条锥边界给出的权重，分别判断 $1+xy^4$、$y^{-1}$ 与 $x^2y^5$ 是否对 $A$ 整。

</div>

<div data-mb-exercise="atn-finite-holes-conductor">

**习题 2.5。** 在例题 2.5 中，写 $A=k[x,y^2,y^3,x^2y]$、$B=k[x,y]$。定义导理想 $\mathfrak c=\{b\in B:bB\subseteq A\}$。证明只需用乘数 $1,y$ 测试导理想条件，并求 $\mathfrak c$ 在 $B$ 中的生成元。

</div>
