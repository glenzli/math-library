# 第七十九章　对应模的内张量积怎样承载完全正映射的复合

上一章把完全正映射记成一个带循环向量的模表示。若有两份完全正映射首尾相接，我们不仅想知道复合仍然完全正，还想保留两份扩张模的中间代数，为下一步组合多个映射提供一个表示空间。普通复线性空间的张量积不能直接消去这个中间代数的作用；为此需要使用平衡张量关系，并由后一份模的左表示来解释前一份内积中的代数元素。本章将核对这个内积的正性与结合律，说明张量模中确实可以恢复复合映射，但张量空间未必是复合映射的最小扩张。

## 79.1　保留左右行动的对应模

设 $\mathcal A,B,C$ 为非零含幺 $C^*$ 代数。一个从 $\mathcal A$ 到 $B$ 的对应模（correspondence）是 Hilbert 右 $B$ 模 $E$ 连同含幺星同态 $\rho:\mathcal A\to\mathcal L(E)$，作为左作用。它比一般左右双模多了可伴随性的要求，保证左作用和右内积相容，即
$$
\langle\rho(a)x,y\rangle_B=\langle x,\rho(a^*)y\rangle_B.
$$
不要求两侧都具有代数值内积，也不要求满性，故概念比第六十九章的相抵双模更广。

设 $E$ 为 Hilbert $B$ 模，$F$ 是从 $B$ 到 $C$ 的对应模，其左作用记作 $\sigma:B\to\mathcal L(F)$。定义代数平衡张量积 $E\odot_B F$：从复线性代数张量积商掉所有线性关系
$$
(xb)\otimes y=x\otimes \sigma(b)y.
$$
它是右 $C$ 模，作用为 $(x\otimes y)c=x\otimes(yc)$。拟定义代数值半内积为
$$
\left\langle\sum_i x_i\otimes y_i,\sum_j x'_j\otimes y'_j\right\rangle_C
=\sum_{i,j}\langle y_i,\sigma(\langle x_i,x'_j\rangle_B)y'_j\rangle_C.
$$
公式尊重平衡关系；例如把第一张量的 $x_i b$ 换成 $x_i$、同时将 $y_i$ 替换为 $\sigma(b)y_i$ 时，第一种写法内积里的代数元素含 $b^*\langle x_i,x'_j\rangle_B$，第二种写法将 $\sigma(b)$ 移到内积第二个变量，同样得到 $\sigma(b^*)\sigma(\langle x_i,x'_j\rangle_B)$。第二个张量关系由右内积线性以及对称性得到。它还满足半内积的右模性与伴随对称性。

## 79.2　张量半内积的正性

**定理 79.1（内张量积的良定义）。** 上述半内积为正，商掉零范数子模并完备化，得到 Hilbert $C$ 模 $E\otimes_B F$，称为内张量积。每个纯张量满足
$$
\|x\otimes y\|\le\|x\|\|y\|.
$$

**证明。** 对有限向量 $x_i\in E$，构造可伴随行 $T:B^n\to E$，$T(b_i)=\sum_i x_i b_i$，伴随为 $T^*x=(\langle x_i,x\rangle_B)_i$。由命题 68.4，$T^*T$ 即矩阵 $G=(\langle x_i,x_j\rangle_B)\in M_n(B)$，它为正元。逐块放大的表示 $\sigma^{(n)}:M_n(B)\to M_n(\mathcal L(F))$ 保持正性，其像在 $F^n$ 上作用（参照命题 78.1 的矩阵作用）。因此
$$
\left\langle\sum_i x_i\otimes y_i,\sum_j x_j\otimes y_j\right\rangle_C
=\langle(y_i),\sigma^{(n)}(G)(y_i)\rangle_{F^n}\ge0.
$$
由半内积 Cauchy–Schwarz 不等式，零范数子模正交于全部元素，可如上一章的构造商掉并完备化。对纯张量，
$$
\|x\otimes y\|^2=\|\langle y,\sigma(\langle x,x\rangle_B)y\rangle_C\|
\le\|\langle x,x\rangle_B\|\|y\|^2,
$$
因为星表示收缩且模内积满足范数不等式，即得所求界。

**命题 79.2（左模算子张量化）。** 每个 $S\in\mathcal L(E)$ 产生可伴随算子 $S\otimes1$ 于 $E\otimes_B F$，满足
$$
(S\otimes1)(x\otimes y)=Sx\otimes y,\qquad
\|S\otimes1\|\le\|S\|,\qquad
(S\otimes1)^*=S^*\otimes1.
$$
这个分配为含幺星同态。

**证明。** 平衡关系因 $S$ 的右模线性而保持。为证明范数界，沿用有限向量的行 $T$，则
$$
\bigl(\|S\|^2\langle x_i,x_j\rangle
-\langle Sx_i,Sx_j\rangle\bigr)_{i,j}
=T^*(\|S\|^2 1_E-S^*S)T\ge0.
$$
这是通过正平方根得到的正矩阵。应用 $\sigma^{(n)}$ 并测试于列 $(y_i)$，得到形式张量上算子满足正自内积的 $\|S\|^2$ 倍序不等式。故它在零范数商上良定义且有界，延拓到完备化。伴随式由纯张量内积公式直接得到，再由线性、稠密性延拓；乘法和单位在纯张量上也成立。若 $E\otimes_B F=0$，则像代数为零，按其零恒等处理。

尤其当 $E$ 自身是从 $\mathcal A$ 到 $B$ 的对应模，$E\otimes_B F$ 成为从 $\mathcal A$ 到 $C$ 的对应模，其左作用为 $\rho(a)\otimes1$。

## 79.3　结合律不能只靠形式重括号

再给从 $C$ 到 $D$ 的对应模 $G$（$D$ 为非零含幺 $C^*$ 代数），记其左作用为 $\tau:C\to\mathcal L(G)$。

**定理 79.3（结合酉同构）。** 有自然酉模同构
$$
(E\otimes_B F)\otimes_C G\cong E\otimes_B(F\otimes_C G),
$$
把 $(x\otimes y)\otimes z$ 送到 $x\otimes(y\otimes z)$。若 $E$ 有左 $\mathcal A$ 对应作用，这个同构交织其作用。

**证明。** 左边两个纯张量的内积是
$$
\langle z,\tau(\langle y,\sigma(\langle x,x'\rangle_B)y'\rangle_C)z'\rangle_D.
$$
右边计算内积时，$B$ 的左作用在 $F\otimes_C G$ 上为 $\sigma(b)\otimes1$，所以得到完全同一个表达式。任意有限和的交叉项因此一致；这说明把三重形式纯张量的有限和所表示的左向量送到相应右向量是良定义的，因为若左边对应向量为零，右边也有零自内积，便是零向量。这已经同时处理了平衡关系和零范数关系。

这些三重纯张量的有限和在两个已完备的迭代张量积中都稠密：对任意迭代纯张量先用内侧的纯张量有限和逼近内侧元素，再用定理 79.1 的纯张量范数界控制误差。于是内积保持映射延拓为满酉同构。左作用交织可先在三重纯张量上逐项检查，再由有界性延拓。

## 79.4　完全正复合的循环表示

设 $\Phi:\mathcal A\to B$、$\Psi:B\to C$ 均为完全正映射。取上一章最小循环对应模 $(E_\Phi,\pi,\xi)$、$(E_\Psi,\sigma,\eta)$。在 $E_\Phi\otimes_B E_\Psi$ 上取左作用 $\widetilde\pi(a)=\pi(a)\otimes1$，向量 $\zeta=\xi\otimes\eta$。

**命题 79.4（复合由张量循环向量表示）。** 对每个 $a\in\mathcal A$，
$$
\langle\zeta,\widetilde\pi(a)\zeta\rangle_C
=\Psi(\Phi(a)).
$$
因而复合映射的最小循环模与张量模中 $\{\widetilde\pi(a)\zeta c:a\in\mathcal A,c\in C\}$ 的闭线性张成酉同构。

**证明。** 直接代入内积公式，
$$
\langle\xi\otimes\eta,\pi(a)\xi\otimes\eta\rangle_C
=\langle\eta,\sigma(\langle\xi,\pi(a)\xi\rangle_B)\eta\rangle_C
=\Psi(\Phi(a)).
$$
上述闭子模在 $\widetilde\pi(a)$ 及其伴随 $\widetilde\pi(a^*)$ 作用下均保持不变，所以其上的左作用确系可伴随星表示；它包含循环向量 $\zeta$，并且按定义最小。由命题 78.3 的唯一性，得到所述酉同构。

复合本身完全正也可直接从逐级矩阵正性得出。张量构造另外保留了两级之间的对应空间。比如取 $\mathcal A=\mathbb C$、$B=M_2(\mathbb C)$、$C=\mathbb C$，令 $\Phi(\lambda)=\lambda1_B$，$\Psi$ 为归一化矩阵迹。则 $E_\Phi\cong B$，$E_\Psi$ 为具有迹内积的四维矩阵 Hilbert 空间。$B\otimes_B E_\Psi\cong E_\Psi$（乘法作用的映射保内积且满），但复合是标量恒等，循环向量只生成一维子空间。可见两份最小扩张张量之后未必仍最小。

## 习题

[查看本章题解](SOLUTIONS.md#第七十九章)

<div data-mb-exercise="ch79-ex01">

**练习 79.1（单位对应模）。** 对任意从 $B$ 到 $C$ 的对应模 $F$，证明 $B\otimes_B F\cong F$，酉同构由 $b\otimes y\mapsto\sigma(b)y$ 给出。

</div>

<div data-mb-exercise="ch79-ex02">

**练习 79.2（张量平衡关系的必要性）。** 取 $B=C=\mathcal A$，$E=F=\mathcal A$ 均为标准模，左作用为左乘。证明 $\mathcal A\otimes_{\mathcal A}\mathcal A\cong\mathcal A$，并说明 $a\otimes b$ 与 $1\otimes ab$ 如何成为同一向量。

</div>

<div data-mb-exercise="ch79-ex03">

**练习 79.3（有限列模的张量矩阵）。** 若 $E=B^n$，证明 $E\otimes_B F$ 与 $F^n$ 酉同构，并写出矩阵 $a=(a_{ij})\in M_n(B)$ 左乘在这个识别下的算子。

</div>

<div data-mb-exercise="ch79-ex04">

**练习 79.4（复合循环向量的范数）。** 若 $\Phi,\Psi$ 均含幺，证明 $\|\xi\otimes\eta\|=1$。如果不含幺，求 $\langle\xi\otimes\eta,\xi\otimes\eta\rangle_C$，并给出 $\Phi=0$ 时的结果。

</div>

<div data-mb-exercise="ch79-ex05">

**练习 79.5（最小模的张量不一定最小）。** 核对 79.4 节的 $\mathbb C\to M_2(\mathbb C)\to\mathbb C$ 例子，写出两个最小循环模和复合的最小循环模，说明张量后与最小模之间的维数差异。

</div>
