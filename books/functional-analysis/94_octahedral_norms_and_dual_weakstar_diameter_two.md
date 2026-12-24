# 第九十四章　八面体范数与对偶球的弱星强直径二

八面体范数描述原空间中一个新方向与所有有限维旧方向之间的关系，而对偶球上的切片却是由这些旧方向定义的。二者之间存在严格的对偶关系：原空间的范数是八面体的，当且仅当对偶球的任意有限个弱星切片凸组合都具有直径二。这个定理的证明只需要有限维紧性、支持泛函和精确的权重估计。下面同时讨论正向和反向，因为反向不能仅从每一个单独切片很大就推出来。

## 94.1 弱星切片与命题

令 $X$ 为非零实或复 Banach 空间，$X^*$ 为其连续对偶。对于 $x\in S_X$、$0<\delta<1$，定义对偶单位球的弱星切片

$$
S^*(x,\delta)=\{\varphi\in B_{X^*}:\operatorname{Re}\varphi(x)>1-\delta\}.
$$

称 $X^*$ 的单位球具有弱星强直径二性质，若任何有限个这类切片的凸组合都具有（对偶范数下的）直径二。注意规范的切片由 $x\in X$ 给定，测试泛函为弱星连续的评价映射；并不使用任意 $X^{**}$ 元素定义的所有弱切片。

**定理。** $X$ 的范数为八面体，当且仅当 $B_{X^*}$ 具有弱星强直径二性质。

## 94.2 由原空间的八面体向量得到两个相远的对偶点

假设八面体范数成立。给定切片 $S_i^*=S^*(x_i,\delta_i)$、权重 $\beta_i>0$ 且 $\sum_i\beta_i=1$，令 $E=\operatorname{span}\{x_1,\ldots,x_m\}$。取充分小的 $0<\eta<\min_i\delta_i$，由八面体条件选 $y\in S_X$ 使

$$
\|x_i+y\|\ge2-\eta,\qquad\|x_i-y\|\ge2-\eta.
$$

这里只须令定义中的 $\varepsilon=\eta/2$。对每个 $i$，用 Hahn–Banach 定理选取单位泛函 $\varphi_i$ 支持 $x_i+y$，$\psi_i$ 支持 $x_i-y$。两项各自的实部至多一，所以

$$
\operatorname{Re}\varphi_i(x_i),\operatorname{Re}\psi_i(x_i)\ge1-\eta,\qquad
\operatorname{Re}\varphi_i(y)\ge1-\eta,\quad
\operatorname{Re}\psi_i(y)\le-1+\eta.
$$

故各 $\varphi_i,\psi_i$ 均位于 $S_i^*$。令 $\varphi=\sum_i\beta_i\varphi_i$、$\psi=\sum_i\beta_i\psi_i$，则

$$
\|\varphi-\psi\|\ge\operatorname{Re}(\varphi-\psi)(y)
\ge2(1-\eta).
$$

任意小的 $\eta$ 都可取，而两点同属 $B_{X^*}$，所以该凸组合的直径为二。

## 94.3 由对偶凸组合恢复共同方向

反设对偶球具有弱星强直径二性质。给定非零有限维 $E$ 与所需误差 $0<\varepsilon<1$，取 $S_E$ 中的有限 $\varepsilon/4$ 网 $x_1,\ldots,x_m$。令 $\delta=\varepsilon/4$，使用等权切片凸组合

$$
C=\frac1m\sum_{i=1}^m S^*(x_i,\delta).
$$

由直径二，对任意 $0<\tau<\varepsilon/(4m)$，存在 $\varphi,\psi\in C$，使 $\|\varphi-\psi\|>2-\tau$。选取它们的切片分解 $\varphi=m^{-1}\sum_i\varphi_i$、$\psi=m^{-1}\sum_i\psi_i$ 并选 $y\in S_X$ 使 $\operatorname{Re}(\varphi-\psi)(y)>2-\tau$，后一个选择由对偶范数的定义和相位调整保证。将它写作

$$
\sum_{i=1}^m\left(2-\operatorname{Re}(\varphi_i-\psi_i)(y)\right)<m\tau.
$$

所有被加项非负，因此每项都小于 $m\tau$；又因 $\operatorname{Re}\psi_i(y)\ge-1$，所以 $\operatorname{Re}\varphi_i(y)>1-m\tau$。同时 $\operatorname{Re}\varphi_i(x_i)>1-\delta$，故

$$
\|x_i+y\|\ge\operatorname{Re}\varphi_i(x_i+y)>2-\delta-m\tau.
$$

对 $u\in S_E$ 选网点，得 $\|u+y\|>2-\delta-m\tau-\varepsilon/4>2-\varepsilon$。由 93.2 的支持泛函与标量缩放论证，$\|x+\lambda y\|\ge(1-\varepsilon)(\|x\|+|\lambda|)$ 对任意 $x\in E$、$\lambda\in\mathbb K$ 成立。零子空间显然可行。这证明了八面体性质。等权凸组合确保每个方向都得到控制，而非仅一个方向。

## 94.4 两个序列空间的差异

无限维 $\ell^1$ 的标准范数是八面体的。设 $E$ 为有限维子空间，则

$$
\sup_{x\in S_E}|x_j|\longrightarrow0\qquad(j\to\infty).
$$

理由是每个 $x\in\ell^1$ 的坐标趋于零，且坐标评价泛函的范数均为一；利用紧集 $S_E$ 上的有限网便得到一致收敛。选 $j$ 使上述上确界不超过 $\varepsilon/2$。对任意 $x\in E$、$\lambda\in\mathbb K$，

$$
\|x+\lambda e_j\|_1
\ge\|x\|_1+|\lambda|-2|x_j|
\ge(1-\varepsilon)(\|x\|_1+|\lambda|).
$$

根据定理，$\ell^\infty=(\ell^1)^*$ 有弱星强直径二性质。但 $\ell^1$ 本身并不具有 Daugavet 性质：坐标投影 $P(x)=x_1 e_1$ 满足 $\|P\|=1$、$\|I-P\|=1<2$。故八面体性质不等价于 Daugavet 性质。

另一方面，$c_0$ 不具有八面体范数。若 $y\in S_{c_0}$，则

$$
\|e_1\pm y\|_\infty=\max\{|1\pm y_1|,\sup_{j\ne1}|y_j|\}.
$$

由 $|1+y_1|^2+|1-y_1|^2=2+2|y_1|^2\le4$，两者之一至多 $\sqrt2$，于是当选择 $2(1-\varepsilon)>\sqrt2$ 时，八面体条件对 $E=\operatorname{span}\{e_1\}$ 不可能成立。也可以从其对偶 $\ell^1$ 的小弱星切片看出失败：若 $\varphi\in B_{\ell^1}$ 满足 $\operatorname{Re}\varphi_1>1-\delta$，则

$$
\|\varphi-e_1\|_1\le\sqrt{2\delta}+\delta.
$$

因为 $|\varphi_1-1|^2\le2(1-\operatorname{Re}\varphi_1)$、$\sum_{j\ne1}|\varphi_j|\le1-|\varphi_1|<\delta$。相应弱星切片的直径至多 $2(\sqrt{2\delta}+\delta)$，可任意小。

## 94.5 习题

<div data-mb-exercise="ch94-ex01">

设 $X$ 具有八面体范数，用任意两个弱星切片及权重 $s,1-s$（$0<s<1$）独立写出支持泛函的构造，并证明其凸组合直径为二。

</div>

<div data-mb-exercise="ch94-ex02">

在 94.3 中允许任意正权重 $\beta_i$，不是等权。若两个组合点在某单位方向上的差的实部大于 $2-\tau$，证明每个对应切片分量的方向差都大于 $2-\tau/\beta_i$。

</div>

<div data-mb-exercise="ch94-ex03">

严格证明有限维 $E\subset\ell^1$ 上坐标趋零的一致性，进而验证标准 $\ell^1$ 范数的八面体条件。

</div>

<div data-mb-exercise="ch94-ex04">

取 $X=c_0$。在实数或复数情况下验证以 $e_1$ 为方向、厚度 $\delta=1/32$ 的对偶弱星切片直径不超过 $9/16$，据此再次解释八面体性质的失败。

</div>

<div data-mb-exercise="ch94-ex05">

证明非零 Hilbert 空间没有八面体范数，并用对偶定理说明其对偶球为何不能具有弱星强直径二性质。

</div>

[本章习题解答](SOLUTIONS.md#第九十四章)
