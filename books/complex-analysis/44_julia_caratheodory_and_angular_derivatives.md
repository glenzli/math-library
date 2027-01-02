# 第四十四章　Julia 切圆盘不等式与 Carathéodory 角导数

Schwarz–Pick 不等式给出圆盘自映射对两点之间伪双曲距离的控制。将其中一个点趋于圆周，并在取极限前除去趋于零的边界距离因子，可在相应的边界亏损比具有有限下极限时建立切圆盘不等式。进一步利用 Herglotz 表示，可确定非切向边界值及一阶角导数。这也是下一章研究无内点固定点的全纯映射迭代的重要工具。

## 44.1 Julia 边界切圆盘不等式

写 $\mathbb D=\{z:|z|<1\}$。对 $\zeta\in\partial\mathbb D$ 定义
$$
 H_\zeta(z)=\frac{|\zeta-z|^2}{1-|z|^2}.
 \tag{44.1}
$$
该函数并不是点到圆周的欧氏距离，而是同时反映了相对于 $\zeta$ 的趋近方向。当 $c>0$ 时，区域 $H_\zeta(z)<c$ 是在 $\zeta$ 处与单位圆周内切的圆盘，称为关于 $\zeta$ 的切圆盘。

**定理 44.1（Julia 不等式）。** 设 $f:\mathbb D\to\mathbb D$ 全纯，$\zeta\in\partial\mathbb D$，且
$$
 \alpha=\liminf_{z\to\zeta}\frac{1-|f(z)|}{1-|z|}<\infty .
$$
则 $\alpha>0$，存在唯一 $\eta\in\partial\mathbb D$，使
$$
                 H_\eta(f(z))\le \alpha H_\zeta(z)
                 \quad(z\in\mathbb D).
 \tag{44.2}
$$
沿任意固定非切向区域 $|z-\zeta|\le K(1-|z|)$（$K>1$），$f(z)$ 趋于 $\eta$。

**证明。** 用 $1-|(z-w)/(1-\bar w z)|^2=(1-|z|^2)(1-|w|^2)/|1-\bar w z|^2$ 将 Schwarz–Pick 不等式改写为
$$
 \frac{|1-\overline{f(w)}f(z)|^2}{1-|f(z)|^2}
 \le \frac{1-|f(w)|^2}{1-|w|^2}\,
                  \frac{|1-\bar w z|^2}{1-|z|^2}.
$$
选取 $w_j\to\zeta$，使定义 $\alpha$ 的比值趋于 $\alpha$。由该比值有界可知 $|f(w_j)|\to1$；取子列使 $f(w_j)\to\eta$，其中极限点属于单位圆周。平方模亏损之比同样趋于 $\alpha$，因为 $(1+|f(w_j)|)/(1+|w_j|)\to1$。令 $j\to\infty$，即得 (44.2)。在 $z=0$ 处，左端严格为正，因而 $\alpha>0$。

若 $z$ 在给定的非切向区域内趋于 $\zeta$，则 $H_\zeta(z)\le K^2(1-|z|)$ 趋于零。又由 $1-|v|^2\le2|\eta-v|$ 可知 $H_\eta(v)\ge|\eta-v|/2$，因而 $f(z)\to\eta$。由于径向趋近也给出同一极限值，故 $\eta$ 唯一。$\square$

## 44.2 Herglotz 表示与 Julia–Carathéodory 定理

**定理 44.2（Julia–Carathéodory 角导数）。** 在定理 44.1 的条件下，对任一固定非切向区域都有
$$
 \lim_{z\to\zeta}\frac{f(z)-\eta}{z-\zeta}
 =\lim_{z\to\zeta}f'(z)
 =\eta\bar\zeta\,\alpha,\qquad
 \lim_{z\to\zeta}\frac{1-|f(z)|}{1-|z|}=\alpha.
 \tag{44.3}
$$
因此 (44.2) 中的 $\alpha$ 不能再减小。

**证明。** 先将输入、输出分别旋转，使 $\zeta=\eta=1$。令 $W(z)=(1+z)/(1-z)$，其值域为右半平面。直接计算
$$
                \Re W(z)=\frac{1-|z|^2}{|1-z|^2}
                         =\frac1{H_1(z)}.
$$
由 (44.2)，函数 $G=W\circ f-\alpha^{-1}W$ 的实部非负。应用第二十二章的 Herglotz 表示，并加上纯虚常数恢复原全纯函数，得到
$$
 G(z)=i\gamma+\int_{\partial\mathbb D}
                           \frac{\xi+z}{\xi-z}\,d\nu(\xi),
 \qquad \nu\ge0,\quad \gamma\in\mathbb R .
$$
设 $z$ 在固定的非切向区域内趋于 $1$。由于 $|\xi-z|\ge1-|z|$，将核乘以 $1-z$ 后所得函数在整个圆周上一致有界；若 $\xi\ne1$，其极限为零，而当 $\xi=1$ 时极限为 $2$。由支配收敛定理可知 $(1-z)G(z)\to 2\nu(\{1\})$，因此
$$
 \frac{1-f(z)}{1-z}=\frac{2}{(1-z)(W(f(z))+1)}
       \longrightarrow b:=\frac1{\alpha^{-1}+\nu(\{1\})}.
$$
$b$ 为正实数且 $b\le\alpha$。沿径向取 $z=r$，得 $f(r)=1-b(1-r)+o(1-r)$，从而相应的模亏损比也趋于 $b$。按照全方向下极限的定义，$\alpha\le b$，故 $b=\alpha$，同时得到 $\nu$ 在 $1$ 处无原子。最后，若 (44.2) 中的常数能够进一步减小，则沿相同径向令 $r\to1$，由这一阶展开知两侧相应 $H$ 函数之比趋于 $\alpha$，矛盾。

令 $Q(z)=(1-f(z))/(1-z)$，则 $f'(z)=Q(z)-(1-z)Q'(z)$。以 $z$ 为中心、半径为 $(1-|z|)/2$ 的圆仍包含于稍宽的一个固定非切向区域。事实上，若 $\xi$ 在该圆上，则 $1-|\xi|\ge(1-|z|)/2$，且 $|1-\xi|\le(K+1/2)(1-|z|)$。对 $Q-\alpha$ 应用 Cauchy 导数估计，得到 $(1-z)Q'(z)\to0$。为估计模亏损比，展开 $1-|f(z)|^2=2\Re(1-f(z))-|1-f(z)|^2$，再与 $1-|z|^2=2\Re(1-z)-|1-z|^2$ 比较。由于 $\Re(1-z)\ge1-|z|\ge |1-z|/K$，误差 $o(|1-z|)$ 除以相应的模亏损后仍趋于零。因此平方模亏损之比趋于 $\alpha$；再乘以 $(1+|z|)/(1+|f(z)|)\to1$，得到通常模亏损之比的同一极限。最后撤去输入和输出的旋转，即得 (44.3)。$\square$

## 44.3 Julia 不等式的等号条件

**推论 44.3（刚性）。** 在 (44.2) 中，若某个盘内点取等号，则 $f$ 是圆盘自同构。更具体地，输入、输出各自旋到边界点 $1$ 后，半平面表示为 $w\mapsto\alpha^{-1}w+i\gamma$，$\gamma$ 为实数，因而每一点都取等号。

**证明。** 在不等式取等号的点，上文构造的 $\Re G$ 达到零。因其为非负调和函数，由最小值原理知其实部恒为零。于是全纯函数 $G$ 为纯虚常数，得所列半平面自同构；反之，直接比较实部可知不等式处处取等号。$\square$

例如 $f(z)=(1+z)/2$ 在 $1$ 处的角导数为 $1/2$，关于 $1$ 的任意切圆盘均被映入参数为原来一半的切圆盘。由于 $f$ 不是圆盘自同构，故每个盘内点的 Julia 不等式均为严格不等式。角导数给出的最优常数由边界极限确定，不要求在盘内的某点取得等号。

切圆盘形式的历史来源见 [Julia 的原始论文](https://doi.org/10.1007/BF02404416)。

## 习题

<div data-mb-exercise="ch44-ex01">

**44.1** 对 $c>0$ 求 $H_\zeta(z)<c$ 的欧氏圆心与半径。证明若 $\zeta=\eta$ 且 $0<\alpha\le1$，(44.2) 使每个关于 $\zeta$ 的切圆盘正向不变。

</div>

<div data-mb-exercise="ch44-ex02">

**44.2** 若 $f(0)=0$，且 $f$ 在 $\zeta$ 的有限下极限条件成立，证明 $\alpha\ge1$。刻画 $\alpha=1$ 的所有情形。

</div>

<div data-mb-exercise="ch44-ex03">

**44.3** 令 $W(z)=(1+z)/(1-z)$，$a>0$、$\Re b\ge0$，$f=W^{-1}\circ(w\mapsto aw+b)\circ W$。求在 $1$ 的角导数，并求切圆盘不等式何时会在某盘内点取等号。

</div>

<div data-mb-exercise="ch44-ex04">

**44.4** 在右半平面取实部为正的平方根分支。令 $f(z)=W^{-1}(\sqrt{W(z)})$。证明 $f$ 在 $1$ 有非切向值 $1$，但其模亏损比的全方向下极限为 $+\infty$。

</div>

<div data-mb-exercise="ch44-ex05">

**44.5** 若 $f$ 在 $\zeta$ 具有非切向值 $\eta$ 和有限角倍率 $\alpha$，另一圆盘自映射 $g$ 在 $\eta$ 具有非切向值 $\theta$ 和有限角倍率 $\beta$，证明 $g\circ f$ 在 $\zeta$ 的非切向值为 $\theta$，角倍率为 $\alpha\beta$。先证明由 $f$ 映射得到的路径在充分接近该边界点时包含于某个固定的非切向区域。

</div>

[本章习题解答](SOLUTIONS.md#第四十四章)
