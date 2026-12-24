# 第九十三章　Daugavet 切片细化与八面体范数

前一章的切片判据只保证对一个预先给定的单位向量，能够找到另一个同切片的向量，使二者相加时几乎没有范数抵消。如果希望同时控制有限多个方向，不能直接对每个方向分别选点，因为最后选出的向量可能彼此不同。一个有用的办法是把切片逐次缩小，每次使新切片里的所有点都满足新方向的要求，再利用有限维单位球的紧性将有限集合上的控制提升到整个有限维子空间。这是理解八面体范数和强直径二性质的关键几何机制。

## 93.1 切片细化引理

设 $X\ne\{0\}$ 是实或复 Banach 空间，具有 Daugavet 性质。对 $\|\varphi\|=1$、$0<\delta<1$，沿用

$$
S(\varphi,\delta)=\{y\in B_X:\operatorname{Re}\varphi(y)>1-\delta\}.
$$

给定这个非空切片、单位向量 $x$ 以及 $\varepsilon>0$，存在另一非空切片 $S'\subset S(\varphi,\delta)$，满足

$$
\|x+y\|>2-\varepsilon\qquad(y\in S').
$$

**证明。** 取 $0<\gamma<\min\{\delta,\varepsilon/2,1/2\}$。由前一章的切片判据，在较薄的切片 $S(\varphi,\gamma/4)$ 中可选 $u$，使 $\|x+u\|>2-\gamma/4$。由 Hahn–Banach 定理，取支持泛函 $\psi$，$\|\psi\|=1$ 且 $\operatorname{Re}\psi(x+u)=\|x+u\|$。因为 $x,u\in B_X$，

$$
\operatorname{Re}\psi(x)>1-\gamma/4,\qquad
\operatorname{Re}\psi(u)>1-\gamma/4.
$$

取 $\theta=\varphi+\psi$，则 $\|\theta\|\ge\operatorname{Re}\theta(u)>2-\gamma/2$，而 $\|\theta\|\le2$。定义

$$
S'=\{y\in B_X:\operatorname{Re}\theta(y)>2-\gamma\}.
$$

这是标准切片 $S(\theta/\|\theta\|,1-(2-\gamma)/\|\theta\|)$，其厚度严格介于零和一之间；已选的 $u$ 属于其中，因此非空。对任意 $y\in S'$，由于两个泛函的实部都不超过一，必有 $\operatorname{Re}\varphi(y)>1-\gamma$ 和 $\operatorname{Re}\psi(y)>1-\gamma$。前者确保 $y\in S(\varphi,\delta)$，后者给

$$
\|x+y\|\ge\operatorname{Re}\psi(x+y)>2-\frac54\gamma>2-\varepsilon.
$$

注意这里结论对新切片的每一点成立，是从一个存在性向量升级为一族向量的控制。

## 93.2 从有限方向到有限维子空间

依次对 $x_1,\ldots,x_m\in S_X$ 使用切片细化引理，从任意切片 $S$ 出发，得到非空切片 $S_m\subset\cdots\subset S_1\subset S$，使所有 $y\in S_m$ 同时满足 $\|x_j+y\|>2-\eta$。因为这些切片的厚度小于一，可在 $S_m$ 内取一个单位向量：任取 $v\in S_m$，其泛函实部为正，除以 $\|v\|\le1$ 后仍在 $S_m$。

设 $E\subset X$ 是非零有限维子空间。给定 $0<\varepsilon<1$，取 $S_E$ 中的有限 $\varepsilon/4$ 网，将网中各向量作为上述 $x_j$，并令 $\eta=\varepsilon/4$。得到 $y\in S_X\cap S$ 使对所有 $u\in S_E$，

$$
\|u+y\|\ge\|x_j+y\|-\|u-x_j\|>2-\varepsilon/2.
$$

给定这样的 $u$，选支持 $u+y$ 的单位泛函 $\xi$，得到 $\operatorname{Re}\xi(u)>1-\varepsilon/2$ 和 $\operatorname{Re}\xi(y)>1-\varepsilon/2$。对 $t\ge0$，所以

$$
\|tu+y\|\ge\operatorname{Re}\xi(tu+y)\ge(1-\varepsilon)(t+1).
$$

对任意 $x\in E$、标量 $\lambda$，当 $x,\lambda$ 均非零时，将 $x/\lambda$ 表示成 $tu$（$t\ge0$、$u\in S_E$），再乘 $|\lambda|$ 即得

$$
\|x+\lambda y\|\ge(1-\varepsilon)(\|x\|+|\lambda|).
$$

任一个为零时结论直接成立。$E=\{0\}$ 的情形任取原切片内单位向量即可。由于所有这些向量来自原切片，实际上我们已经证明了一个有附加位置约束的有限维几何性质。

## 93.3 八面体范数与强直径二

称空间 $X$ 的范数为八面体的（octahedral），若对任意有限维子空间 $E$ 和任意 $\varepsilon>0$，存在 $y\in S_X$ 使

$$
\|x+\lambda y\|\ge(1-\varepsilon)(\|x\|+|\lambda|)\quad
(x\in E,\ \lambda\in\mathbb K).
$$

名称来自与 $\ell^1$ 型范数的联系：新方向与有限维旧子空间之间几乎没有范数抵消。93.2 说明每个非零 Daugavet 空间的范数都是八面体的。

定义单位球的强直径二性质：任何有限个非空切片的凸组合 $C=\sum_{i=1}^m\beta_i S_i$，其中 $\beta_i>0$、$\sum_i\beta_i=1$，都具有直径二。这里凸组合表示所有 $\sum_i\beta_i y_i$，其中 $y_i\in S_i$ 独立选择，而不是各切片的交集。

对 Daugavet 空间可以直接证明这个性质。按照切片列表 $S_1,\ldots,S_m,S_1,\ldots,S_m$ 依次挑选 $2m$ 个单位向量 $v_1,\ldots,v_{2m}$，并在第 $j$ 步将前面已选向量的线性张成作为 $E$，以 93.2 选取 $v_j$。对任意 $0<\eta<1$，可以使

$$
\left\|\sum_{j=1}^{2m}c_jv_j\right\|
\ge(1-\eta)^{2m-1}\sum_{j=1}^{2m}|c_j|.
$$

证明由逐步对长为 $j$ 的和应用 93.2，并归纳系数：每步乘一个因子 $1-\eta$，新增的最后一个系数也可用总体更小的公因子控制。选 $c_i=\beta_i$、$c_{m+i}=-\beta_i$，得到 $C$ 内两点的距离至少 $2(1-\eta)^{2m-1}$。令 $\eta\downarrow0$，由 $C\subset B_X$ 知直径恰为二。我们只得到直径的上确界，不要求存在距离恰为二的点。

## 93.4 习题

<div data-mb-exercise="ch93-ex01">

在 93.1 中严格验证 $S'$ 是厚度介于零和一之间的切片，并推导对其中每一点的距离估计。

</div>

<div data-mb-exercise="ch93-ex02">

为什么多次细化后仍可在最终切片内选单位向量？若直接为各方向分别挑选向量，为什么不能证明同时估计？

</div>

<div data-mb-exercise="ch93-ex03">

假设有单位向量 $y$，对有限维 $E$ 的单位球面每个 $u$ 有 $\|u+y\|>2-\varepsilon$（$0<\varepsilon<1$）。证明对任意标量 $\lambda$ 与 $x\in E$，有八面体下界，注意复数 $\lambda$ 的情况。

</div>

<div data-mb-exercise="ch93-ex04">

写出 93.3 中依次选取三个单位向量的归纳估计，再证明一般 $N$ 个单位向量的 $\ell^1$ 型下界。

</div>

<div data-mb-exercise="ch93-ex05">

设三个切片的凸组合权重为 $1/2,1/3,1/6$，按照 93.3 的构造取 $\eta=1/100$。给出所构造两点距离的明确下界，并说明为什么让 $\eta$ 变小可以认证直径二。

</div>

[本章习题解答](SOLUTIONS.md#第九十三章)
