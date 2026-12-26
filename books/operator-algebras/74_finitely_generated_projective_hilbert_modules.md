# 第七十四章　什么时候一个 Hilbert 模真的是有限投影切出的列模

可数生成的 Hilbert 模能够在标准无限列模中找到正交补，但这并不意味着它本身有限生成。若只需有限个向量，且它们的右倍数在代数意义下就能给出整个模，那么生成行实际上是满射，而不是只有稠密值域。我们将用满射的统一原像估计把前面的正则化论证升级为可逆性，从而构造有限个向量的 Parseval 框架。这也将把有限生成的模同构问题转化成矩形部分等距的投影等价条件。

## 74.1　有限生成强制生成行的正平方可逆

设 $\mathcal A$ 为非零含幺 $C^*$ 代数，$E$ 为 Hilbert $\mathcal A$ 模。所谓代数有限生成，是指存在有限个向量 $x_1,\ldots,x_n$，使每个 $y\in E$ 都有准确的有限表示 $y=\sum_{i=1}^n x_i a_i$，$a_i\in\mathcal A$。注意这比这些向量仅生成一个稠密子模更强。

**定理 74.1（有限生成的投影表示）。** 非零 Hilbert 模 $E$ 代数有限生成当且仅当存在 $n\ge1$ 和投影 $p\in M_n(\mathcal A)$，使 $E$ 与 $p\mathcal A^n$ 酉模同构。

**证明。** 先从有限生成向量构造 $T:\mathcal A^n\to E$，$Ta=\sum_i x_i a_i$。这是有界满射右模同态（有限和范数界即可），伴随由 $T^*y=(\langle x_i,y\rangle)_i$ 给出。令 $h=TT^*$，它是 $E$ 的正可伴随算子。由于两模作为复 Banach 空间完备，开映射定理给出常数 $C>0$，使每个 $y\in E$ 都存在 $a\in\mathcal A^n$，满足 $Ta=y$ 且 $\|a\|\le C\|y\|$。这里不要求按某个线性方式选择原像。

对 $\varepsilon>0$，令 $R_\varepsilon=\varepsilon(h+\varepsilon1_E)^{-1}$。正如定理 72.1 的估计，
$$
\|R_\varepsilon T\|^2
=\|R_\varepsilon hR_\varepsilon\|
\le\varepsilon/4.
$$
使用每个 $y$ 的原像估计便有 $\|R_\varepsilon y\|\le C\sqrt{\varepsilon}\|y\|/2$，从而 $\|R_\varepsilon\|\le C\sqrt{\varepsilon}/2$。若 $0\in\sigma(h)$，由连续函数演算则 $\|R_\varepsilon\|=1$ 对每个 $\varepsilon>0$ 成立，取足够小的 $\varepsilon$ 矛盾。这证明 $h$ 可逆。

定义 $V:E\to\mathcal A^n$ 为 $V=T^*h^{-1/2}$。有
$$
V^*V=h^{-1/2}TT^*h^{-1/2}=1_E,\qquad
p=VV^*=T^*h^{-1}T.
$$
$p$ 为 $\mathcal A^n$ 上的可伴随正交投影，按命题 68.4 等同于 $M_n(\mathcal A)$ 中的投影。$V$ 将 $E$ 酉同构到 $p\mathcal A^n$：其像正好是 $p$ 的像，逆为 $V^*$ 的限制。

反之，$p\mathcal A^n$ 的每个向量都可写成 $p(a_1,\ldots,a_n)=\sum_i(pe_i)a_i$，故代数有限生成。零模也可以取零投影表示，或者由空向量族生成。

$p\mathcal A^n$ 与 $(1-p)\mathcal A^n$ 的代数直和为自由模 $\mathcal A^n$，所以它也具有有限生成投射模的代数性质。“投射”在这里可用“某份自由模的直和分量”来刻画；无需把任意闭子模都当成自由模的正交分量。

## 74.2　有限框架和紧算子单位

**命题 74.2（有限框架的等价条件）。** 对非零 Hilbert $\mathcal A$ 模 $E$，以下条件等价：

1. $E$ 代数有限生成；
2. 存在有限族 $\eta_1,\ldots,\eta_n\in E$，满足 $\sum_i\theta_{\eta_i,\eta_i}=1_E$；
3. $1_E\in\mathcal K(E)$。

**证明。** 若 1 成立，沿用定理 74.1 构造，令 $\eta_i=h^{-1/2}x_i$。由于 $h=\sum_i\theta_{x_i,x_i}$，利用秩一算子的合成等式有
$$
\sum_i\theta_{\eta_i,\eta_i}
=h^{-1/2}hh^{-1/2}=1_E.
$$
故 2 成立。2 直接推出 3，也直接给出每个向量的精确有限表示 $y=\sum_i\eta_i\langle\eta_i,y\rangle$。

若 3 成立，由模紧算子的定义，可选有限秩一和 $S=\sum_{i=1}^n\theta_{u_i,v_i}$ 使 $\|1_E-S\|<1$。所以 $S$ 在含幺 $C^*$ 代数 $\mathcal L(E)$ 中可逆（由 Neumann 级数）。对任意 $y\in E$，
$$
y=S(S^{-1}y)=\sum_i u_i\langle v_i,S^{-1}y\rangle.
$$
这正是有限向量族的代数生成性，推出 1。

因此在无限列模中尽管有序列 Parseval 框架，但它不可能有有限框架，因为模恒等算子不紧。有限生成的区别可以由模紧代数有没有单位检测，参见练习 71.2。零模可理解为用空框架得到零恒等算子。

## 74.3　代数同构是否可以调整成酉同构

对两个由投影切出的模 $E_p=p\mathcal A^n$、$E_q=q\mathcal A^m$，考虑一个代数意义的右模线性同构 $J:E_p\to E_q$，暂不假设它有界或保持内积。

**命题 74.3（有限投射模的同构判据）。** $E_p$ 与 $E_q$ 代数同构当且仅当它们酉模同构，当且仅当存在矩形矩阵 $v\in M_{m,n}(\mathcal A)$，满足 $v^*v=p$ 和 $vv^*=q$。

**证明。** 非零模情形下，把 $J$ 扩展为全列模之间的右模线性映射 $\widetilde J(x)=J(px)$。有限基列 $e_i$ 的像决定一个 $m\times n$ 矩阵 $w$；由有限列模的坐标范数界，该矩阵作用有界，伴随为 $w^*$。由于值域在 $E_q$，有 $w=qwp$，所以 $w^*=pw^*q$ 也将 $E_q$ 映回 $E_p$。这说明原 $J$ 自动有界且可伴随。同理，逆 $J^{-1}$ 有界且可伴随，因此 $J^*J$ 正可逆，其逆为 $J^{-1}(J^{-1})^*$。

令 $U=J(J^*J)^{-1/2}$。则 $U^*U=1_{E_p}$；又 $U$ 是两个可逆映射的合成，所以满射，从而 $U^*=U^{-1}$。得到酉模同构。按练习 69.5，它等价于所述矩形部分等距。反过来这样的部分等距直接给出酉模同构，当然也给出代数同构。若其中一个模为零，代数同构只能发生在两模均为零的情况下，而这等价于两投影均为零；此时取 $v=0$。

例如在 $\mathcal A=\mathbb C$ 时，该判据就是有限维空间维数相等。但对于一般 $\mathcal A$，不能以代数元素个数定义维数；投影的稳定等价类才给出下一章所需要的可加记录。

## 习题

[查看本章题解](SOLUTIONS.md#第七十四章)

<div data-mb-exercise="ch74-ex01">

**练习 74.1（从冗余生成行得到框架）。** 在 $E=\mathcal A$ 中令 $x_1=1,x_2=2\cdot1$。按定理 74.1 求 $h,V,p$，写出命题 74.2 给出的有限框架。

</div>

<div data-mb-exercise="ch74-ex02">

**练习 74.2（近单位为何足以有限生成）。** 若 $\|\sum_{i=1}^n\theta_{u_i,v_i}-1_E\|\le\delta<1$，写出每个 $x\in E$ 的有限生成系数，并给出各系数范数关于 $\|x\|$、$\|v_i\|$ 和 $\delta$ 的上界。

</div>

<div data-mb-exercise="ch74-ex03">

**练习 74.3（稠密单生成却不代数有限生成）。** 沿用理想模 $I=\{f\in C([0,1]):f(0)=0\}$。证明任意有限秩一和在 $I$ 上只是乘以某个 $g\in I$，且与恒等算子的距离至少为一。因此 $I$ 不是代数有限生成。

</div>

<div data-mb-exercise="ch74-ex04">

**练习 74.4（投影切出的标准框架）。** 若 $p\in M_n(\mathcal A)$ 为投影，证明 $(pe_i)_{i=1}^n$ 是 $p\mathcal A^n$ 上的有限 Parseval 框架，并求其分析算子和像投影。

</div>

<div data-mb-exercise="ch74-ex05">

**练习 74.5（调整一个非等距同构）。** 在 $\mathcal A=M_2(\mathbb C)$ 的标准模中令 $Jx=bx$，$b=\begin{pmatrix}2&1\\0&1\end{pmatrix}$。证明 $J$ 是非等距代数同构，并用 $u=b(b^*b)^{-1/2}$ 写出调整后的酉模同构，验证 $u^*u=uu^*=1$。

</div>
