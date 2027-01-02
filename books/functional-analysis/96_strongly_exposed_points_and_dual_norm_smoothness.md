# 第九十六章　强暴露点、局部一致凸性与对偶范数的光滑性

单位球上泛函实部的最大值即使由唯一点达到，也不保证任意极大化序列按范数收敛至该点。强暴露性质要求极大化序列具有上述范数收敛性。它与上一章的近似支持切片判据给出以下对偶关系：对偶范数在泛函处 Fréchet 可微，当且仅当这个泛函在原单位球上强暴露某一点，无需预先假定该泛函达到范数。本章还讨论局部一致凸性如何给出强暴露，并说明强暴露与局部一致凸性的区别。

## 96.1 强暴露的定义

设 $X$ 为非零实或复 Banach 空间、$\varphi\in S_{X^*}$。称 $\varphi$ 强暴露 $B_X$ 的点 $x\in B_X$，若 $\operatorname{Re}\varphi(x)=1$，并且任意满足 $y_n\in B_X$、$\operatorname{Re}\varphi(y_n)\to1$ 的序列均满足 $\|y_n-x\|\to0$。由 $\|\varphi\|=1$ 知 $\|x\|=1$。若某点可由一个这样的泛函强暴露，则称其为强暴露点。此性质等价于下述切片

$$
S(\varphi,\delta)=\{y\in B_X:\operatorname{Re}\varphi(y)>1-\delta\}
$$

满足 $\operatorname{diam}S(\varphi,\delta)\to0$，并且存在取到最大值的点 $x$。具体地，若 $\varphi$ 强暴露 $x$ 而切片直径不趋零，则可在越来越薄的切片中选相距至少某个正数的两点序列；两列都必须按范数趋于 $x$，矛盾。反方向则由 $x$ 属于每个切片及直径趋零直接得到。若已知切片的直径趋零，事实上还可自动得到这个点：选 $y_n$ 在厚度 $1/n$ 的切片中，则任意足够靠后的两个点同属于一个很薄的切片，故 $(y_n)$ 为 Cauchy 序列。由完备性得到单位球中的极限 $x$，泛函连续便有 $\operatorname{Re}\varphi(x)=1$；其它近似取等序列与同一切片内的 $x$ 距离趋零。

一个强暴露点必是极点：若 $x=(y+z)/2$、$y,z\in B_X$，则 $\operatorname{Re}\varphi(y)=\operatorname{Re}\varphi(z)=1$，由强暴露性质对常值序列的应用可知 $y=z=x$。

## 96.2 对偶范数的逐点光滑性

**定理。** 对 $\varphi\in S_{X^*}$，对偶范数 $\|\cdot\|_{X^*}$ 在 $\varphi$ 处 Fréchet 可微当且仅当 $\varphi$ 强暴露 $B_X$ 的某个点 $x$。此时导数是 $h\mapsto\operatorname{Re}h(x)$，其中 $h\in X^*$。

先设对偶范数在 $\varphi$ Fréchet 可微。对 Banach 空间 $X^*$ 应用上一章 Šmulian 引理，得其对偶球 $B_{X^{**}}$ 的近似支持切片

$$
V_\delta(\varphi)=\{\Phi\in B_{X^{**}}:\operatorname{Re}\Phi(\varphi)>1-\delta\}
$$

的直径趋于零。标准等距嵌入 $J:X\to X^{**}$ 满足 $J(y)(\varphi)=\varphi(y)$，故 $J(S(\varphi,\delta))\subset V_\delta(\varphi)$，于是原球的切片也有直径趋零。由 96.1 的 Cauchy 序列论证，可得强暴露点 $x$。$J(x)$ 正是 $\varphi$ 在 $X^*$ 中的支持泛函；由 Fréchet 导数的唯一性，导数为相应支持泛函的实部。

反过来，设 $\varphi$ 强暴露 $x$。给定充分小 $h\in X^*$（$h\ne0$），选 $y_h\in B_X$ 使

$$
\operatorname{Re}(\varphi+h)(y_h)>\|\varphi+h\|-\|h\|^2.
$$

该向量的存在性由对偶范数的定义及相位调整保证，无需假设 $\varphi+h$ 达到范数。由于 $\|\varphi+h\|\ge1-\|h\|$ 及 $|\!h(y_h)\!|\le\|h\|$，可得 $\operatorname{Re}\varphi(y_h)>1-2\|h\|-\|h\|^2$。因此 $y_h,x\in S(\varphi,2\|h\|+\|h\|^2)$，由96.1的切片直径判据得 $\|y_h-x\|\to0$，且关于所有扰动方向一致。结合 $\|\varphi+h\|\ge\operatorname{Re}(\varphi+h)(x)=1+\operatorname{Re}h(x)$ 及 $\operatorname{Re}\varphi(y_h)\le1$，有

$$
0\le\|\varphi+h\|-1-\operatorname{Re}h(x)
\le\|h\|\|y_h-x\|+\|h\|^2.
$$

除以 $\|h\|$ 后趋零，得 Fréchet 可微。此证明不要求 $X$ 自反；原空间的强暴露性质已保证余项的一致估计。

## 96.3 局部一致凸性的充分条件

称范数在 $x\in S_X$ 具有局部一致凸性（locally uniformly rotund, LUR），若对任意 $y_n\in S_X$，

$$
\|x+y_n\|\to2\quad\Longrightarrow\quad\|x-y_n\|\to0.
$$

若在每个球面点均成立，称范数具有局部一致凸性。由一致凸性的定义，对任意 $\epsilon>0$，若 $\|x-y_n\|\ge\epsilon$，则中点范数至多 $1-\delta_X(\epsilon)<1$，与 $\|x+y_n\|\to2$ 矛盾（当 $0<\epsilon\le2$）。因此一致凸性蕴涵 LUR。若范数在 $x$ 具有 LUR，任取支持泛函 $\varphi\in J(x)$ 及 $z_n\in B_X$ 满足 $\operatorname{Re}\varphi(z_n)\to1$，则 $\|z_n\|\to1$，故充分大的 $n$ 可令 $y_n=z_n/\|z_n\|$。有 $\operatorname{Re}\varphi(y_n)\to1$，从而 $\|x+y_n\|\to2$（下界为相应泛函实部，上界为二）。由 LUR 得 $y_n\to x$，又 $\|z_n-y_n\|=|1-\|z_n\||\to0$，所以 $z_n\to x$。这证明每一个支持泛函均强暴露 $x$。

在有限维空间中，若范数严格凸，则所有单位球面点都具有 LUR：否则存在与 $x$ 的距离具有统一正下界的单位向量序列 $y_n$，且 $\|x+y_n\|\to2$。由有限维球面的紧性可取收敛至另一单位向量的子列，记极限为 $y\ne x$，连续性给 $\|(x+y)/2\|=1$，违反严格凸性。在无限维空间中，该紧性论证不再适用。

## 96.4 标准序列空间中的强暴露对照

在 $\ell^1$ 的单位球，若 $x=\lambda e_j$（$|\lambda|=1$），坐标泛函 $\varphi(y)=\overline\lambda\,y_j$ 强暴露它：对任意 $y\in B_{\ell^1}$ 满足 $\operatorname{Re}\varphi(y)>1-\delta$，有

$$
\|y-\lambda e_j\|_1
\le\sqrt{2\delta}+\delta.
$$

上述不等式由 $|y_j-\lambda|^2\le2(1-\operatorname{Re}(\overline\lambda y_j))$ 及 $\sum_{k\ne j}|y_k|\le1-|y_j|<\delta$ 得出，故各模为一的坐标向量均为强暴露点。反之，若单位向量 $x$ 有两个非零坐标 $x_j,x_k$，取 $0<a<\min(|x_j|,|x_k|)$，令 $d=a(x_j/|x_j|)e_j-a(x_k/|x_k|)e_k$。这时 $\|x\pm d\|_1=1$，$x=\tfrac12[(x+d)+(x-d)]$ 且两向量互异，故 $x$ 不是极点。由于强暴露点必在单位球面且为极点，所得坐标向量恰为全部强暴露点。另一方面，取固定序列 $y_n=e_2$，有 $\|e_1+y_n\|_1=\|e_1-y_n\|_1=2$，因此范数在强暴露点 $e_1$ 处不具有 LUR。

对 $c_0$，任意单位泛函 $\varphi\in(c_0)^*=\ell^1$ 的非空切片均有直径二。给定 $y\in S(\varphi,\delta)$，令 $h=\operatorname{Re}\varphi(y)-(1-\delta)>0$。因 $\varphi_j\to0$，选 $j$ 使 $2|\varphi_j|<h$。分别将 $y_j$ 替换为 $1$ 和 $-1$ 得 $y^+$、$y^-$；这两向量的其余坐标不变，仍属于 $B_{c_0}$，且 $\operatorname{Re}\varphi(y^\pm)\ge\operatorname{Re}\varphi(y)-2|\varphi_j|>1-\delta$。因此二者均属于原切片，且 $\|y^+-y^-\|_\infty=2$，从而该切片直径为二。故 $B_{c_0}$ 无强暴露点；由96.2及范数齐次性，$(c_0)^*=\ell^1$ 的标准范数在非零点均不 Fréchet 可微，原点同样不可微。

## 96.5 习题

<div data-mb-exercise="ch96-ex01">

假设单位泛函的切片直径趋零但未假设它达到范数。证明它必强暴露某一个单位向量，并证明该向量是极点。

</div>

<div data-mb-exercise="ch96-ex02">

由对偶范数在 $\varphi$ 处 Fréchet 可微推出 $\varphi$ 在原空间达到范数并强暴露一点，明确等距嵌入 $J$ 和完备性在论证中的作用。

</div>

<div data-mb-exercise="ch96-ex03">

从强暴露定义出发，利用近似达到 $\varphi+h$ 范数的向量证明对偶范数的 Fréchet 余项控制。

</div>

<div data-mb-exercise="ch96-ex04">

证明 Hilbert 空间在每个单位球面点都具有 LUR，再在 $\ell^1$ 中给出一个强暴露点却不满足 LUR 的例子。

</div>

<div data-mb-exercise="ch96-ex05">

对 $c_0$ 的具体泛函 $\varphi(y)=\sum_{j\ge1}2^{-j}y_j$，在任意厚度 $0<\delta<1$ 的切片中显式构造距离恰为二的两点，并判定对偶范数在该泛函处的 Gâteaux 可微性与 Fréchet 可微性。

</div>

[本章习题解答](SOLUTIONS.md#第九十六章)
