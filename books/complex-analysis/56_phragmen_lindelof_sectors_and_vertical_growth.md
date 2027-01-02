# 第五十六章　扇形最大模、三线界与指数型竖直增长

最大模原理直接适用于有界区域。在无界扇形或条带上，仅凭有限位置的边界模界不能排除函数沿无穷远方向增长，因此需对全纯函数附加增长条件。Phragmén–Lindelöf 原理通过引入解析衰减因子，将最大模原理应用于截断的有界区域，再取极限消去该因子。本章建立扇形形式及 Hadamard 三线定理，并证明实轴有界的指数型整函数在复平面上具有精确的竖直增长估计。

## 56.1 Phragmén–Lindelöf 扇形原理

给定 $0<\alpha<2\pi$ 和中心方向 $\theta_0$，记开扇形
$$
 S=\{re^{i(\theta_0+\theta)}: r>0,\ |\theta|<\alpha/2\}.
$$
边界包括两条射线与顶点。

**定理 56.1（Phragmén–Lindelöf 扇形原理）。** 设 $f$ 在 $S$ 上全纯且在闭扇形上连续。若两条边界射线上的模都不超过 $M\ge0$，并且有常数 $C,B>0$ 与 $0\le\rho<\pi/\alpha$ 使
$$
 |f(z)|\le C \exp(B|z|^\rho)\qquad(z\in S),
$$
则整个闭扇形上 $|f|\le M$。若 $\rho=0$，这一增长假设仅指整个扇形内有一个统一界。历史来源见 [Phragmén 与 Lindelöf 的原论文](https://projecteuclid.org/journals/acta-mathematica/volume-31/issue-none/Sur-une-extension-dun-principe-classique-de-lanalyse-et-sur/10.1007/BF02415450.full)。

**证明。** 先取 $M'>M$、$M'>0$。可选 $\rho<s<\pi/\alpha$。令 $w=e^{-i\theta_0}z$，并在扇形上选用 $|\arg w|\le\alpha/2$ 的幂函数分支，则
$$
 \operatorname{Re}(w^s)=|z|^s\cos(s\arg w)
             \ge |z|^s\cos(s\alpha/2)=c|z|^s,\qquad c>0.
$$
对任意 $\varepsilon>0$，定义 $f_\varepsilon(z)=f(z)e^{-\varepsilon w^s}$。在两条边界射线上，其模仍不超过 $M$；在半径为 $R$ 的外圆弧上，
$$
 |f_\varepsilon(z)|\le C \exp(BR^\rho-\varepsilon c R^s),
$$
当 $R\to\infty$ 时，上界趋于零，故对充分大的 $R$，其值小于 $M'$。又由 $f_\varepsilon$ 在顶点连续且趋于 $f(0)$，可取充分小的内圆弧半径，使弧上模亦小于 $M'$。对两条射线及内外圆弧围成的有界区域应用最大模原理，得到 $|f_\varepsilon(z)|\le M'$。任一内部点均可包含于此类区域。固定该点，依次令 $\varepsilon\downarrow0$、$M'\downarrow M$，即得结论。

条件 $\rho<\pi/\alpha$ 保证存在严格大于原增长指数、且相应幂函数在闭扇形内具有正实部的指数。一般不能将严格不等式替换为非严格不等式，参见习题 56.1 的反例。

## 56.2 条带中的几何平均界

**定理 56.2（Hadamard 三线定理，有界条带形式）。** 设 $F$ 在 $0<\operatorname{Re}z<1$ 中全纯，在闭条带上连续且有界。若
$$
 |F(iy)|\le M_0,\qquad |F(1+iy)|\le M_1
 \qquad (y\in\mathbb R),
$$
则对 $0<x<1$，
$$
 |F(x+iy)|\le M_0^{1-x}M_1^x .
$$

**证明。** 先把 $M_0,M_1$ 取为正值；若有零，用两者各加正数再取极限。定义
$$
 G(z)=F(z)\exp\bigl(-(1-z)\log M_0-z\log M_1\bigr).
$$
由于指数的模只依赖实部，且实部处于固定区间，$G$ 在闭条带上有界；其在两条竖直边界上的模不超过一。对 $\varepsilon>0$，将其乘以 $\exp(\varepsilon(z^2-1))$。由 $\operatorname{Re}(z^2-1)=x^2-y^2-1$，所得函数在两条竖直边界上的模仍不超过一；在 $y=\pm T$ 的水平边界上，原来的有界估计再乘以 $e^{-\varepsilon T^2}$。取充分大的 $T$，应用矩形上的最大模原理，知乘积的模不超过一。固定内部点并令 $\varepsilon\downarrow0$，得到 $|G|\le1$；还原归一化因子即证。

三线定理在两条边界具有不同模界时仍成立。给定实部位置，内部模界为两边界模界的加权几何平均。

## 56.3 指数型整函数的竖直增长

称整函数 $f$ 具有指数型至多 $A$，其中 $A\ge0$，若对每个 $\eta>0$，存在常数 $C_\eta>0$ 使
$$
 |f(z)|\le C_\eta e^{(A+\eta)|z|}\qquad(z\in\mathbb C).
$$
指数型比第五十四章中的增长阶至多一给出更精细的增长信息：它还规定线性指数的系数上界。

**定理 56.3（指数型与实轴界）。** 若 $f$ 的指数型至多 $A$，且 $M=\sup_{x\in\mathbb R}|f(x)|<\infty$，则
$$
 |f(x+iy)|\le M e^{A|y|}\qquad(x,y\in\mathbb R).
$$

**证明。** 若 $M=0$，由恒等定理知 $f\equiv0$。否则固定 $\eta>0$，在上半平面考虑
$$
 H_\eta(z)=e^{i(A+\eta)z} f(z).
$$
它在实轴上模不超过 $M$，在正虚轴上由指数型取更小的余量 $\eta/2$ 得
$$
 |H_\eta(iy)|\le C_{\eta/2} e^{-\eta y/2},\qquad y\ge0.
$$
同时该函数在整个复平面满足某个 $\exp(C|z|)$ 型增长界。分别对上半平面的左右两个象限应用定理 56.1：各象限的开角为 $\pi/2$，线性指数满足 $\rho=1<2$，因而在整个上半平面得到有限模界 $\max(M,C_{\eta/2})$。此时 $H_\eta$ 已在上半平面有界。将上半平面视为开角为 $\pi$ 的扇形，并取 $\rho=0$ 再次应用定理 56.1，即可将模界改进为实轴模界 $M$。于是
$$
 |f(x+iy)|\le M e^{(A+\eta)y}\quad(y\ge0).
$$
令 $\eta\downarrow0$，得到上半平面的结论。对整函数 $\overline{f(\bar z)}$ 使用已证的上半平面结果，即得下半平面版本。

上述证明先对两个象限应用扇形原理以获得全局有限界，再对半平面应用该原理以取得精确常数。若直接将线性增长估计用于开角为 $\pi$ 的半平面，则增长指数达到临界值，不能直接应用定理 56.1。下一章利用竖直增长估计控制水平积分路径的平移。

## 习题

<div data-mb-exercise="ch56-ex01">

**56.1　扇形原理的临界指数反例。** 给定整数 $k\ge1$，在中心方向为正实轴、开角为 $\pi/k$ 的扇形内考察 $f(z)=e^{z^k}$。验证边界模界、内部增长及定理 56.1 的临界条件。

</div>

<div data-mb-exercise="ch56-ex02">

**56.2　指数型与竖直增长估计的最优性。** 对实数 $b$，求 $f(z)=e^{ibz}$ 的指数型及实轴最大模，并说明定理 56.3 的指数系数一般不能减小。

</div>

<div data-mb-exercise="ch56-ex03">

**56.3　三线界的等号。** 对正数 $M_0,M_1$，构造一个整个条带上有界的全纯函数，使定理 56.2 的边界模及内部界处处精确取等。

</div>

<div data-mb-exercise="ch56-ex04">

**56.4　Hadamard 三圆定理。** 若 $f$ 在 $r_0<|z|<r_1$ 中全纯且在闭圆环上连续（$0<r_0<r_1$），记 $M(r)=\max_{|z|=r}|f(z)|$。由三线定理证明 $\log M(r)$ 是关于 $\log r$ 的凸函数（恒为零的情形另行说明）。

</div>

<div data-mb-exercise="ch56-ex05">

**56.5　实轴导数的统一估计。** 沿用定理 56.3 的假设，若 $A>0$，对整数 $n\ge1$ 证明 $\sup_x|f^{(n)}(x)|\le n! M(eA/n)^n$；若 $A=0$，则 $f$ 必为常数。不要求所得导数界最优。

</div>

[本章习题解答](SOLUTIONS.md#第五十六章)
