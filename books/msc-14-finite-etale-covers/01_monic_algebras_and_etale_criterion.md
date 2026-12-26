# 第一章　首一方程何时给出有限 étale 态射

考虑方程 $t^2=z$。取复数 $z=1$，有两个不同的根，而在 $z=0$ 两个根并到一起。单看方程次数，两个位置并没有差别。要在环上发现这项变化，一种方法是看几何纤维中的重根，另一种方法是检查小到平方为零的改动能否唯一提升。本章用首一方程说明这两种检验为何给出同一个判据。

## 1.1　首一性给出有限自由的代数

设 $A$ 为含幺交换环，$F\in A[T]$ 为次数 $d\ge1$ 的首一多项式。记 $B=A[T]/(F)$，以 $t$ 表示 $T$ 的像。对仿射概形，若环同态 $A\to B$ 使 $B$ 成为有限生成的 $A$-模，相应的 $\operatorname{Spec}B\to\operatorname{Spec}A$ 就称为有限态射。一般概形上的有限态射要求目标每个仿射开集的逆像是仿射，且对应环同态具有这一性质。

**命题 1.1（首一商的基与换底）。** $B$ 是秩 $d$ 的自由 $A$-模，基为 $1,t,\ldots,t^{d-1}$。若 $A\to R$ 是任意环同态，并记 $F_R$ 为将 $F$ 的系数映到 $R$ 后的多项式，则

$$
B\otimes_A R\simeq R[T]/(F_R).
$$

特别地，$\operatorname{Spec}B\to\operatorname{Spec}A$ 有限且满射。

**证明。** 由首一关系，任意次数至少为 $d$ 的项可减去 $F$ 的一个倍数，把最高次项消去。重复后，得到次数小于 $d$ 的代表元。若两个这样的代表元相差 $F G$，且 $G$ 非零，则首一性保证 $F G$ 的最高次项系数等于 $G$ 的最高次项系数，故次数至少为 $d$，矛盾。这给出所述自由基。换底时，可由 $T$ 的像定义从 $R[T]/(F_R)$ 到 $B\otimes_A R$ 的同态，送出同一组 $R$-模基，所以是同构。

对任意素点 $\mathfrak p\subset A$，取其剩余域 $\kappa(\mathfrak p)$，换底后仍有秩 $d\ge1$，因而纤维环是非零代数。它有极大理想，给出 $\operatorname{Spec}B$ 上方的一个点，所以态射满射。$\square$

因此只凭首一性，即使特殊纤维有重根，总空间的坐标环也仍然是同秩的自由模。例如 $A=\mathbb C[z]$、$F=T^2-z$ 时，在 $z=0$ 的纤维环是 $\mathbb C[T]/(T^2)$，其向量空间仍然是二维。

## 1.2　用平方零提升读出导数

为刻画 étale（也称平展），先考虑一个 $A$-代数 $C$ 及理想 $I\subseteq C$，其中 $I^2=0$。若对每一对这样的 $(C,I)$，约化映射

$$
\operatorname{Hom}_{A\text{-alg}}(B,C)
   \longrightarrow \operatorname{Hom}_{A\text{-alg}}(B,C/I)
$$

均为双射，就称 $A\to B$ 为**形式 étale**。这里引用一般定理，有限表示的环同态形式 étale 当且仅当它 étale。概形上的 étale 态射用仿射开邻域中的 étale 环同态定义，兼有有限性与 étale 性的态射称为有限 étale。下面直接证明首一方程如何满足这个判据。 [Stacks Project，定义 10.150.1 和引理 10.150.3](https://stacks.math.columbia.edu/tag/00UP) · [引理的精确定位](https://stacks.math.columbia.edu/tag/00UR)

**定理 1.2（导数判据）。** 在命题 1.1 的设定中，$A\to B$ 是 étale 当且仅当 $F'(t)$ 是 $B$ 的单位。

**证明。** 映射 $B\to C/I$ 对应一个根 $\bar c\in C/I$。任选一个提升 $c_0\in C$，则 $F(c_0)\in I$。对 $h\in I$，因 $h^2=0$，展开各幂得到

$$
F(c_0+h)=F(c_0)+F'(c_0)h.
$$

若 $F'(t)$ 在 $B$ 中可逆，$F'(\bar c)$ 在 $C/I$ 中也可逆。于是 $F'(c_0)$ 在 $C$ 中可逆。确切地说，取其模 $I$ 的逆的一个提升，两者乘积为 $1+i$，其中 $i\in I$，而 $(1+i)(1-i)=1$。因此唯一能使方程成立的改动为 $h=-F'(c_0)^{-1}F(c_0)\in I$。这给出唯一提升。

反过来，若 $F'(t)$ 不是单位，取含它的极大理想 $\mathfrak q\subset B$，令 $K=B/\mathfrak q$。设 $c$ 是 $t$ 在 $K$ 的像，则 $F_K(c)=F'_K(c)=0$。取 $C=K[\epsilon]/(\epsilon^2)$、$I=(\epsilon)$，并用 $A\to B\to K$ 定义其 $A$-代数结构。$c$ 与 $c+\epsilon$ 是 $C$ 中两个不同的根，因为 $F_C(c+\epsilon)=F_K(c)+F'_K(c)\epsilon=0$。它们给出同一个模 $I$ 的根的两份提升，故不形式 étale。最后，$B$ 由一个生成元和一个关系给出，确为有限表示，可以应用前述一般定理。$\square$

这个模型是标准 étale 代数取无需再局部化的情形。一般标准 étale 代数可另外倒置一个多项式，只在局部化后的环中要求导数可逆。 [Stacks Project，定义 10.144.1](https://stacks.math.columbia.edu/tag/00UB)

## 1.3　几何纤维检验同一件事

给定 $\mathfrak p\in\operatorname{Spec} A$，令 $\Omega$ 为 $\kappa(\mathfrak p)$ 的代数闭包。**几何纤维**在这里指将 $\operatorname{Spec}B$ 沿 $\operatorname{Spec}\Omega\to\operatorname{Spec}A$ 换底。由命题 1.1，其环为 $\Omega[T]/(F_\Omega)$。

**命题 1.3（无重根与几何纤维）。** $F'(t)$ 在 $B$ 中可逆，当且仅当对每个 $\mathfrak p$，$F_\Omega$ 没有重根。此时每个几何纤维由 $d$ 个互不相交的 $\Omega$ 点组成。任意环换底后，新首一代数仍有限 étale。

**证明。** 若 $F'(t)$ 可逆，在几何纤维环中取其像仍可逆。对每个根 $\alpha$ 作求值，便有 $F_\Omega'(\alpha)\ne0$，所以每个根都是单根。反过来，若 $F'(t)$ 不是单位，取极大理想 $\mathfrak q\subseteq B$ 含它，令 $\mathfrak p=\mathfrak q\cap A$。$B/\mathfrak q$ 是 $\kappa(\mathfrak p)$ 的有限扩张。确切地说，$A/\mathfrak p$ 嵌在域 $B/\mathfrak q$ 中，其非零元素在该域中可逆，所以从 $B\otimes_A\kappa(\mathfrak p)$ 得到一个到 $B/\mathfrak q$ 的满射。前者在 $\kappa(\mathfrak p)$ 上有限维。将这个有限扩张嵌入 $\Omega$，$t$ 的像给出 $F_\Omega$ 与 $F_\Omega'$ 的共同根，故为重根。

若每个根都是单根，$F_\Omega$ 在 $\Omega$ 上分解成 $d$ 个互异的一次因子。中国剩余定理把 $\Omega[T]/(F_\Omega)$ 识别为 $d$ 份 $\Omega$ 的直积。任意换底后，导数的像仍是单位，首一性亦保留，因而由命题 1.1 与定理 1.2 得到最后结论。$\square$

**例题 1.4（平方方程的开补）。** 若 $2$ 和 $u\in A$ 都是单位，对 $F=T^2-u$，$t$ 的逆为 $t/u$，故 $F'(t)=2t$ 可逆。特别地，在 $\mathbb C[z,z^{-1}]$ 上取 $u=z$，便得一个秩二的有限 étale 覆盖。若回到 $\mathbb C[z]$，$z=0$ 上有重根，故整条直线上的平方态射不是 étale。下一章将在去掉原点的底上计算这个覆盖的自重叠。

## 1.4　习题

<div data-mb-exercise="fec-cubic-branch">

**习题 1.1。** 设 $k$ 为特征不等于三的域，$B=k[z][T]/(T^3-z)$。写出模基，判断 $z=0$ 的几何纤维是否有重根，并证明倒置 $z$ 后所得态射有限 étale。

</div>

<div data-mb-exercise="fec-square-base-changes">

**习题 1.2。** 设 $A=\mathbb Z[1/2][u,u^{-1}]$、$B=A[T]/(T^2-u)$。写出导数在 $B$ 中的逆。分别沿 $u\mapsto2$ 换底到 $\mathbb Q$ 与 $\mathbb C$，描述结果及其点。

</div>

<div data-mb-exercise="fec-inseparable-lifts">

**习题 1.3。** 设 $k$ 为特征 $p>0$ 的域，取 $B=k[T]/(T^p-1)$。求它的模秩，并在 $k[\epsilon]/(\epsilon^2)$ 中找出模 $\epsilon$ 后同为 $1$ 的两个根，用来检验它是否形式 étale。

</div>

<div data-mb-exercise="fec-explicit-square-zero">

**习题 1.4。** 令 $A=\mathbb Q[z,z^{-1}]$、$B=A[T]/(T^2-z)$，令 $A\to C=\mathbb Q[\epsilon]/(\epsilon^2)$ 把 $z$ 送到 $4+\epsilon$。分别计算模 $\epsilon$ 后为 $2$ 与 $-2$ 的唯一提升根。

</div>

<div data-mb-exercise="fec-characteristic-fibers">

**习题 1.5。** 考虑 $\mathbb Z[T]/(T^3-T)$。分别描述换底到 $\mathbb F_2$ 与 $\mathbb F_3$ 后的环和 étale 性，再证明倒置 $2$ 后得到三个互不相交的恒等覆盖。

</div>
