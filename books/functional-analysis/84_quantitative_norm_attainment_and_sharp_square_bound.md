# 第八十四章　Bishop–Phelps–Bollobás 定理与最优平方根界

Bishop–Phelps–Bollobás 定理对范数达到性质给出定量刻画：给定近似达到范数的点与泛函，可以同时逼近两者，使新泛函在新点准确达到范数。本章证明平方根型统一估计，并通过二维方形单位球证明该估计一般不可改进，随后讨论复空间及 Hilbert 空间的相应结论。

## 84.1 Bishop–Phelps–Bollobás 定理的实空间情形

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

由 $1-f(x)<\eta$ 知 $\|y-x\|<\eta/\delta=\sqrt{2\eta}$，且 $\|g-f\|\le2\delta=\sqrt{2\eta}$。因为 $\eta<\varepsilon$，两者均严格小于 $\sqrt{2\varepsilon}$，即得所述结论。若初始缺口等于零，同一证明仍有效（可取任意 $0<\eta<\varepsilon$）；此时原来的 $x,f$ 实际已满足 $f(x)=\|f\|=\|x\|=1$。

若要求泛函的范数差较小，可以在前一步取较小的 $\delta$，则相应的点距离估计可能增大。当两类距离具有不同的权重时，保留两参数的不对称估计通常更合适。

## 84.2 方形单位球上的最优性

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

该例的下界来自两类可能性：若 $g_1>0$，则取得等号的点必位于右边 $y_1=1$；若 $g_1\le0$，则必须改变第一个对偶系数的符号或将其置零，并增大其余系数绝对值以保持单位对偶范数。两种距离至少有一个不小于 $2a$，而初始范数缺口仅为 $2a^2$。这正给出不可改进的平方根尺度。

## 84.3 复空间的范数达到与相位

如果 $X$ 是复 Banach 空间，$x\in B_X$、$f\in S_{X^*}$ 且 $0<\varepsilon<2$，对复线性 $f$ 可从 $\operatorname{Re}f(x)>1-\varepsilon$ 得到同一个结论（仍令 $g(y)=1$）。做法是把 $X$ 当实空间，对 $f_{\mathbb R}=\operatorname{Re}f$ 用 84.1 的实结论，然后对实线性 $H$ 定义

$$
H_{\mathbb C}(z)=H(z)-iH(iz).
$$

直接由实线性知 $H_{\mathbb C}$ 为复线性且 $\operatorname{Re}H_{\mathbb C}=H$（先验证对 $iz$ 的关系，再分解任意复标量）。对任意 $z$，由复线性有 $\sup_{\theta\in\mathbb R}H(e^{i\theta}z)=|H_{\mathbb C}(z)|$，而单位复数乘法保持范数，故 $\|H_{\mathbb C}\|=\|H\|$。反过来，若 $H=\operatorname{Re}f$，则 $H_{\mathbb C}=f$，所以该对应及其逆均为等距实线性映射，保持泛函差的范数。应用实情形得 $y$ 及单位实泛函 $H$ 后，置 $g=H_{\mathbb C}$，有 $\operatorname{Re}g(y)=1$、$\|g\|=\|y\|=1$，由 $|g(y)|\le1$ 知 $g(y)=1$。若原假设仅为 $|f(x)|>1-\varepsilon$，取单位复数 $\omega$ 使 $\omega f(x)=|f(x)|$（$f(x)=0$ 时可取 $\omega=1$）。先将实部版本用于 $\omega f$，再将新泛函乘以 $\overline\omega$，则保持两种距离且 $|g(y)|=1$，但一般不能要求乘回后仍有 $g(y)=1$。

## 84.4 Hilbert 空间中的联合逼近估计

在实 Hilbert 空间写 $f(\cdot)=\langle\cdot,v\rangle$，$\|v\|=1$。若保持泛函不变，取 $x$ 的替代点为 $v$ 即可达到范数，并且

$$
\|x-v\|^2=\|x\|^2+1-2f(x)\le2(1-f(x)).
$$

当 $\|x\|=1$、$x\ne-v$ 时，置 $u=(x+v)/\|x+v\|$，取 $y=u$、$g=\langle\cdot,u\rangle$。由 Riesz 等距性，两种距离为 $\|u-x\|$ 与 $\|u-v\|$。又 $\langle u,x\rangle=\langle u,v\rangle=(1+f(x))/\sqrt{2+2f(x)}=\sqrt{(1+f(x))/2}$，即两距离均为 $\sqrt{2-2\sqrt{(1+f(x))/2}}$。令缺口 $s=1-f(x)$，则其平方为 $s/(1+\sqrt{1-s/2})$，而仅改变点为 $v$ 的距离平方为 $2s$，所以当 $s\downarrow0$ 时，二者距离之比趋于 $1/2$。方形单位球给出的常数是全体 Banach 空间中的统一最优保证，不能视为每个特殊空间的最优常数。

## 84.5 习题

<div data-mb-exercise="ch84-ex01">

设 $X$ 为实 Banach 空间，给 $f\in S_{X^*}$、$x\in B_X$，令 $s=1-f(x)$。在给定 $0<r<2$ 时，证明可以让 $\|g-f\|\le r$、$\|y-x\|\le 2s/r$，其中 $g(y)=\|g\|=\|y\|=1$。若把两种距离分别乘正权重 $A$（点）与 $B$（泛函），写出直接平衡这两个上界的 $\delta$，并注明适用范围。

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
