# 第九十三章　Daugavet 切片细化与八面体范数

前一章的切片判据给出单一方向与某个切片内向量之和的范数估计。对有限多个方向的同时估计，可逐次选取非空子切片，使其所有向量均满足相应的估计，再利用有限维单位球面的紧性得到有限维子空间上的统一估计。本章由此引入八面体范数，并证明 Daugavet 性质蕴涵强直径二性质。

## 93.1 切片细化引理

设 $X\ne\{0\}$ 是实或复 Banach 空间，具有 Daugavet 性质。对 $\|\varphi\|=1$、$0<\delta<1$，沿用

$$
S(\varphi,\delta)=\{y\in B_X:\operatorname{Re}\varphi(y)>1-\delta\}.
$$

给定上述非空切片、单位向量 $x$ 以及 $\varepsilon>0$，存在非空子切片 $S'\subset S(\varphi,\delta)$，满足

$$
\|x+y\|>2-\varepsilon\qquad(y\in S').
$$

**证明。** 取 $0<\gamma<\min\{\delta,\varepsilon/2,1/2\}$。由前一章的切片判据，在较薄的切片 $S(\varphi,\gamma/4)$ 中可选 $u$，使 $\|x+u\|>2-\gamma/4$。由 Hahn–Banach 定理，取支持泛函 $\psi$，$\|\psi\|=1$ 且 $\operatorname{Re}\psi(x+u)=\|x+u\|$。因为 $x,u\in B_X$，

$$
\operatorname{Re}\psi(x)>1-\gamma/4,\qquad
\operatorname{Re}\psi(u)>1-\gamma/4.
$$

取 $\theta=\varphi+\psi$。由于 $u\in S(\varphi,\gamma/4)$，有 $\operatorname{Re}\varphi(u)>1-\gamma/4$；结合上述对 $\psi(u)$ 的估计得 $2-\gamma/2<\operatorname{Re}\theta(u)\le\|\theta\|\le2$。定义

$$
S'=\{y\in B_X:\operatorname{Re}\theta(y)>2-\gamma\}.
$$

这是标准切片 $S(\theta/\|\theta\|,1-(2-\gamma)/\|\theta\|)$，其厚度严格介于零和一之间；上述 $u$ 属于其中，因此非空。对任意 $y\in S'$，由于两个泛函的实部都不超过一，必有 $\operatorname{Re}\varphi(y)>1-\gamma$ 和 $\operatorname{Re}\psi(y)>1-\gamma$。由前者知 $y\in S(\varphi,\delta)$，由后者得

$$
\|x+y\|\ge\operatorname{Re}\psi(x+y)>2-\frac54\gamma>2-\varepsilon.
$$

此估计对整个子切片一致成立，因而可用于有限多个方向的递归估计。

## 93.2 有限维子空间上的统一估计

给定任意切片 $S$、容许误差 $\eta>0$ 及单位向量 $x_1,\ldots,x_m$。由切片细化引理逐次取非空切片 $S_m\subset\cdots\subset S_1\subset S$，使 $S_j$ 的所有点满足方向 $x_j$ 的估计 $\|x_j+y\|>2-\eta$。由于各切片递次包含，$S_m$ 中的每个点同时满足全部 $m$ 个方向的估计。又因规范化的切片厚度小于一，任取 $v\in S_m$，其定义泛函值的实部为正，故 $v\ne0$；归一化 $v/\|v\|$ 后仍属于 $S_m$。

设 $E\subset X$ 是非零有限维子空间。给定 $0<\varepsilon<1$，取 $S_E$ 中的有限 $\varepsilon/4$ 网，以有限网中的向量作为 $x_j$，并令 $\eta=\varepsilon/4$。得到 $y\in S_X\cap S$ 使对所有 $u\in S_E$，

$$
\|u+y\|\ge\|x_j+y\|-\|u-x_j\|>2-\varepsilon/2.
$$

任给上述 $u$，选支持 $u+y$ 的单位泛函 $\xi$，得到 $\operatorname{Re}\xi(u)>1-\varepsilon/2$ 和 $\operatorname{Re}\xi(y)>1-\varepsilon/2$。故对 $t\ge0$，有

$$
\|tu+y\|\ge\operatorname{Re}\xi(tu+y)\ge(1-\varepsilon)(t+1).
$$

对任意 $x\in E$、$\lambda\in\mathbb K$，当 $x,\lambda$ 非零时，令 $t=\|x\|/|\lambda|>0$、$u=x/(\lambda t)\in S_E$，则 $x+\lambda y=\lambda(tu+y)$，由范数齐次性和上述不等式得

$$
\|x+\lambda y\|\ge(1-\varepsilon)(\|x\|+|\lambda|).
$$

当 $x=0$ 或 $\lambda=0$ 时，由 $\|y\|=1$ 知不等式成立。若 $E=\{0\}$，在原切片内任取单位向量即可。对于 $\varepsilon\ge1$，该下界非正，任取原切片内单位向量亦可。故对任意有限维 $E$、任意 $\varepsilon>0$，可在任意指定的非空标准切片内找到满足此估计的同一个单位向量。

## 93.3 八面体范数与强直径二性质

称空间 $X$ 的范数为八面体的（octahedral），若对任意有限维子空间 $E$ 和任意 $\varepsilon>0$，存在 $y\in S_X$ 使

$$
\|x+\lambda y\|\ge(1-\varepsilon)(\|x\|+|\lambda|)\quad
(x\in E,\ \lambda\in\mathbb K).
$$

八面体范数与 $\ell^1$ 型范数密切相关：所选单位向量与有限维子空间之和满足近似的一范数下界。93.2 说明每个非零 Daugavet 空间的范数都是八面体的。

定义单位球的强直径二性质：任何有限个非空切片的凸组合 $C=\sum_{i=1}^m\beta_i S_i$，其中 $\beta_i>0$、$\sum_i\beta_i=1$，都具有直径二。此处切片的凸组合定义为下述向量的集合：所有 $\sum_i\beta_i y_i$，其中 $y_i\in S_i$ 各自独立选取；该集合并非切片交集。

对 Daugavet 空间可以直接证明这个性质。按照切片的次序 $S_1,\ldots,S_m,S_1,\ldots,S_m$ 依次选取 $2m$ 个单位向量 $v_1,\ldots,v_{2m}$，并在第 $j$ 步将前面已选向量的线性张成作为 $E$，以 93.2 选取 $v_j$。对任意 $0<\eta<1$，可以使

$$
\left\|\sum_{j=1}^{2m}c_jv_j\right\|
\ge(1-\eta)^{2m-1}\sum_{j=1}^{2m}|c_j|.
$$

令 $q=1-\eta\in(0,1)$。对任意标量 $c_1,\ldots,c_{2m}$，从 $\|c_1v_1\|=|c_1|$ 出发归纳：若前 $j-1$ 项的和的范数至少为 $q^{j-2}\sum_{k<j}|c_k|$，则由第 $j$ 个向量的选取，前 $j$ 项的范数至少为 $q^{j-1}\sum_{k<j}|c_k|+q|c_j|\ge q^{j-1}\sum_{k\le j}|c_k|$。于是得到所述下界。选 $c_i=\beta_i$、$c_{m+i}=-\beta_i$，得到 $C$ 内两点的距离至少 $2(1-\eta)^{2m-1}$。令 $\eta\downarrow0$，由 $C\subset B_X$ 知其直径为二；无需上确界达到。

## 93.4 习题

<div data-mb-exercise="ch93-ex01">

在 93.1 中严格验证 $S'$ 是厚度介于零和一之间的切片，并推导对其中每一点的距离估计。

</div>

<div data-mb-exercise="ch93-ex02">

证明有限次切片细化后的切片与单位球面相交。说明分别选取向量的存在性结论不足以推出统一估计的原因。

</div>

<div data-mb-exercise="ch93-ex03">

假设有单位向量 $y$，对有限维 $E$ 的单位球面每个 $u$ 有 $\|u+y\|>2-\varepsilon$（$0<\varepsilon<1$）。证明对任意标量 $\lambda$ 与 $x\in E$，有八面体下界，注意复数 $\lambda$ 的情况。

</div>

<div data-mb-exercise="ch93-ex04">

写出 93.3 中依次选取三个单位向量的归纳估计，再证明一般 $N$ 个单位向量的 $\ell^1$ 型下界。

</div>

<div data-mb-exercise="ch93-ex05">

设三个切片的凸组合权重为 $1/2,1/3,1/6$，按照 93.3 的构造取 $\eta=1/100$。给出两点距离的显式下界，并证明令 $\eta$ 趋于零即可推出直径为二。

</div>

[本章习题解答](SOLUTIONS.md#第九十三章)
