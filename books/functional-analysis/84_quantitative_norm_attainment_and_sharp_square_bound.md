# 第八十四章　定量范数达到与平方根界

Bishop–Phelps–Bollobás 定理对范数达到性质给出定量刻画：给定近似达到范数的点与泛函，可以同时逼近两者，使新泛函在新点准确达到范数。本章证明平方根型统一估计，并通过二维方形单位球证明该估计一般不可改进，随后讨论复空间及 Hilbert 空间的相应结论。

## 84.1 把两个距离放在同一尺度

设 $X$ 为实 Banach 空间，$x\in B_X$，$f\in S_{X^*}$，$0<\varepsilon<2$，且 $f(x)>1-\varepsilon$。则有 $y\in S_X$、$g\in S_{X^*}$ 满足

$$
g(y)=1,\qquad
\|x-y\|<\sqrt{2\varepsilon},\qquad
\|f-g\|<\sqrt{2\varepsilon}.
$$

这是 Bishop–Phelps–Bollobás 定理的闭单位球与对偶单位球面的表述。证明。选取 $1-f(x)<\eta<\varepsilon$，并令 $\delta=\sqrt{\eta/2}\in(0,1)$。用 [上一章的支撑泛函结论](83_ekeland_variation_and_support_functionals.md) 对 $C=B_X$ 得到相应的 $y,\tilde g$，使

$$
\|\tilde g-f\|\le\delta,\qquad
\tilde g(y)=\|\tilde g\|,\qquad
\|y-x\|\le (1-f(x))/\delta.
$$

因 $\delta<1$，$\tilde g\ne0$。置 $g=\tilde g/\|\tilde g\|$，有 $g(y)=1$、$\|y\|=1$，且

$$
\|g-f\|
\le \|g-\tilde g\|+\|\tilde g-f\|
= |1-\|\tilde g\||+\|\tilde g-f\|
\le 2\delta.
$$

由上述估计，点的距离小于 $\eta/\delta$，泛函的距离不超过 $2\delta$，两种距离均小于或等于 $\sqrt{2\eta}<\sqrt{2\varepsilon}$。采用中间参数 $\eta<\varepsilon$ 可保证所需的严格不等式。

若要求泛函的范数差较小，可以在前一步取较小的 $\delta$，则相应的点距离估计可能增大。当两类距离具有不同的权重时，保留两参数的不对称估计通常更合适。

## 84.2 方形单位球给出精确的最坏尺度

在 $X=(\mathbb R^2,\|\cdot\|_\infty)$ 中取 $0<\eta<2$，设 $a=\sqrt{\eta/2}$，并令

$$
x=(1-2a,1),\qquad f=(a,1-a).
$$

$x$ 的上确界范数与 $f$ 的对偶 $\ell^1$ 范数都为一，且 $f(x)=1-2a^2=1-\eta$。考虑任意满足 $y\in S_X$、$g\in S_{X^*}$、$g(y)=1$ 的对 $(y,g)$。

如果 $g_1>0$，因为 $g_1y_1+g_2y_2\le |g_1|+|g_2|=1$，等号成立必有 $y_1=1$，所以 $\|y-x\|_\infty\ge2a$。如果 $g_1\le0$，记 $b=|g_1|$，则 $|g_2|=1-b$，由反三角不等式

$$
\|g-f\|_1
\ge a+b+|(1-b)-(1-a)|
=a+b+|a-b|
\ge 2a.
$$

取 $y=(1,1),\,g=f$，即可使两种距离的最大值恰为 $2a=\sqrt{2\eta}$。因此对固定缺口 $\eta$，该方形情形的精确最小最大距离为 $\sqrt{2\eta}$。对 84.1 的严格假设 $f(x)>1-\varepsilon$，令 $\eta$ 由下方趋于 $\varepsilon$，即得不能改进的统一上界。注意 $\eta=\varepsilon$ 并不满足原严格假设。

该例的下界来自两种可能性：若保留第一个对偶系数的正性，则点必须位于相应顶点方向；若使该系数非正，则泛函距离具有相同下界。两种距离的下界为 $2a$，而初始缺口仅为二者中相应权重与位移的乘积 $2a^2$。

## 84.3 复空间先调整相位

如果 $X$ 是复 Banach 空间，对复线性 $f$ 可从 $\operatorname{Re}f(x)>1-\varepsilon$ 得到同一个结论（仍令 $g(y)=1$）。做法是把 $X$ 当实空间，对 $f_{\mathbb R}=\operatorname{Re}f$ 用 84.1 的实结论，然后对实线性 $H$ 定义

$$
H_{\mathbb C}(z)=H(z)-iH(iz).
$$

它复线性，且 $\operatorname{Re}H_{\mathbb C}=H$。对任意 $z$，$\sup_\theta H(e^{i\theta}z)=|H_{\mathbb C}(z)|$，所以 $\|H_{\mathbb C}\|=\|H\|$；因此该对应为等距实线性同构。若 $\operatorname{Re}g(y)=1$、$\|g\|=\|y\|=1$，则 $|g(y)|\le1$ 即得 $g(y)=1$。若仅假设 $|f(x)|>1-\varepsilon$，可先将 $f$ 乘以适当单位复数，使 $f(x)$ 变为非负实数，再将所得泛函乘以相反的相位因子，可以保证 $|g(y)|=1$ 并保留两个距离；此时不保证变换回原相位后仍有 $g(y)=1$。

## 84.4 圆形单位球与方形不同

在实 Hilbert 空间写 $f(\cdot)=\langle\cdot,v\rangle$，$\|v\|=1$。若保持泛函不变，取 $x$ 的替代点为 $v$ 即可达到范数，并且

$$
\|x-v\|^2=\|x\|^2+1-2f(x)\le2(1-f(x)).
$$

当 $\|x\|=1$、$x\ne -v$ 时，若允许同时改变点与泛函，可取单位球面短弧的中点 $u=(x+v)/\|x+v\|$。取 $y=u$、$g=\langle\cdot,u\rangle$，两个距离都等于 $\sqrt{2-2\sqrt{(1+f(x))/2}}$，当初始缺口趋零时，该距离渐近于仅改变点所需距离的一半。方形单位球给出的常数是对全体 Banach 空间成立的统一最优常数，而非任一特殊空间的最优常数。

## 84.5 习题

<div data-mb-exercise="ch84-ex01">

给 $f\in S_{X^*}$、$x\in B_X$，令 $s=1-f(x)$。在给定 $0<r<2$ 时，证明可以让 $\|g-f\|\le r$、$\|y-x\|\le 2s/r$，其中 $g(y)=\|g\|=\|y\|=1$。若把两种距离分别乘正权重 $A$（点）与 $B$（泛函），写出直接平衡这两个上界的 $\delta$，并注明适用范围。

</div>

<div data-mb-exercise="ch84-ex02">

在实 Hilbert 空间取单位向量 $x,v$ 且 $x\ne-v$。证明弧中点 $u=(x+v)/\|x+v\|$ 最小化所有单位 $y$ 上的 $\max(\|y-x\|,\|y-v\|)$，算出最小值。

</div>

<div data-mb-exercise="ch84-ex03">

在方形例子中附加 $0<a<1/2$。如果 $\|y-x\|_\infty$ 和 $\|g-f\|_1$ 都不超过 $2a$，且 $g(y)=1$，证明要么 $y_1=1$，要么 $g=(0,1)$ 与 $y_2=1$。

</div>

<div data-mb-exercise="ch84-ex04">

对复线性 $f$ 与实线性 $H=\operatorname{Re}f$，直接验证 $H_{\mathbb C}=f$。然后说明为什么仅知 $|f(x)|=1$ 时，即使缺口为零，也不能在不改变相位的同时要求 $g(y)=1$ 且两个距离为零。

</div>

<div data-mb-exercise="ch84-ex05">

在实空间 $L^1([0,1])$ 上取 $f(w)=\int_0^1(1-t)w(t)\,dt$。证明 $\|f\|=1$ 且 $f$ 不达到范数。对 $w_n=n\mathbf1_{[0,1/n]}$ 计算范数达到缺口，再构造在 $w_n$ 达到范数且与 $f$ 恰为 $1/n$ 的单位泛函。

</div>

[本章习题解答](SOLUTIONS.md#第八十四章)
