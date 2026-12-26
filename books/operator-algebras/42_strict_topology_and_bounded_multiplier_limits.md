# 第四十二章　怎样只用原代数来检测乘子收敛

有限秩投影不会在算子范数下逼近无限维空间的单位，却可以在每个紧算子的左右两侧分别逼近单位。若只允许从原代数内部选择测试元，这两侧的范数读数足以定义乘子上的严格拓扑。本章证明有界严格 Cauchy 网的极限仍是乘子，并确定这种收敛在紧算子例子中与强星收敛的关系。

## 42.1　对每个内部联系取范数读数

设 $\mathcal A$ 是 $C^*$ 代数，$M(\mathcal A)$ 是[第四十一章](41_multiplier_algebras_and_extension_of_representations.md)从双中心化子构造的乘子代数。

**定义 42.1（严格拓扑）。** 对每个 $a\in\mathcal A$，在 $M(\mathcal A)$ 上取半范数
$$
p_a(T)=\|Ta\|+\|aT\|.
\tag{42.1}
$$
严格拓扑是由这些半范数生成的局部凸拓扑。也就是说，$T_\alpha\to T$ 严格收敛，当且仅当对每个 $a$，$\|(T_\alpha-T)a\|\to0$ 且 $\|a(T_\alpha-T)\|\to0$。严格 Cauchy 则是对每个 $a$，$p_a(T_\alpha-T_\beta)$ 在两个指标同时充分靠后时趋零。

半范数来自乘法的线性和范数不等式。若 $p_a(T)=0$ 对每个 $a$ 都成立，则 $T\mathcal A=0$，由第四十一章的本质理想性质得 $T=0$，所以极限唯一。由 $p_a(T^*)=p_{a^*}(T)$，伴随严格连续。对于固定的 $S\in M(\mathcal A)$，左、右乘法也严格连续：例如 $\|(ST)a\|\le\|S\|\|Ta\|$，而 $aST=(aS)T$ 且 $aS\in\mathcal A$；另一侧同理。若 $\mathcal A$ 含幺，则 $M(\mathcal A)=\mathcal A$，而 $p_1(T)=2\|T\|$，所以严格拓扑就是范数拓扑。

**命题 42.2（有界严格完备及乘积收敛）。** 若 $(T_\alpha)_\alpha$ 是严格 Cauchy 网且 $\sup_\alpha\|T_\alpha\|\le C<\infty$，则它严格收敛到某个 $\|T\|\le C$ 的乘子。若 $T_\alpha\to T$、$S_\alpha\to S$ 都严格收敛，且两个网各自范数一致有界，则 $T_\alpha S_\alpha\to TS$ 严格收敛。

**证明。** 对每个 $a$，Banach 空间 $\mathcal A$ 的完备性给 $L(a)=\lim_\alpha T_\alpha a$ 和 $R(a)=\lim_\alpha aT_\alpha$。极限保持线性，且 $\|L(a)\|,\|R(a)\|\le C\|a\|$。乘以固定元素在范数下连续，逐项取极限可将原来每个乘子满足的三条 (41.2) 等式送给 $L,R$。因此定理 41.2 确定了乘子 $T$，满足 $\|T\|=\|L\|\le C$；两个极限式就是严格收敛所需。

对乘积，右侧和左侧分别拆成
$$
\begin{aligned}
(T_\alpha S_\alpha-TS)a
 &=T_\alpha(S_\alpha-S)a+(T_\alpha-T)Sa,\\
a(T_\alpha S_\alpha-TS)
 &=a(T_\alpha-T)S_\alpha+aT(S_\alpha-S).
\end{aligned}
$$
第一行的第一项、第二行的第一项由变动乘子的共同范数界和严格收敛控制；两个剩余项用固定测试元 $Sa$、$aT$，它们都仍在 $\mathcal A$。故四项范数趋零。

## 42.2　原代数在乘子代数中严格稠密

**命题 42.3（保持范数界的严格逼近）。** 令 $(e_\alpha)_\alpha$ 是 $\mathcal A$ 的正收缩逼近单位。对每个 $T\in M(\mathcal A)$，$T e_\alpha$ 和 $e_\alpha T e_\alpha$ 都在 $\mathcal A$ 中，范数不超过 $\|T\|$，并严格收敛到 $T$。若 $T\ge0$，第二个网可以选择为全由正元组成，无需用带符号的近似。

**证明。** 由乘子定义，两种乘积都在原代数中，范数界由 $e_\alpha$ 是收缩得到。$e_\alpha\to1$ 严格收敛正是其逼近单位性质；把上一命题的有界乘积收敛用于常数网 $T$ 和这个网，得到两种极限。若 $T\ge0$，则 $e_\alpha T e_\alpha=(T^{1/2}e_\alpha)^*(T^{1/2}e_\alpha)$。$T^{1/2}$ 属于乘子代数，$T^{1/2}e_\alpha$ 因而在 $\mathcal A$ 中，此乘积确为 $\mathcal A$ 的正元。

不应把严格逼近改写为范数逼近。若 $\mathcal A$ 无单位而非零，它在 $M(\mathcal A)$ 中是闭真理想，向单位严格收敛的一族 $e_\alpha$ 不可能在范数下趋于单位。事实上 $1-e_\alpha$ 是正收缩，在 $M(\mathcal A)/\mathcal A$ 中的像是一个范数为一的单位，故 $\|1-e_\alpha\|=1$。

## 42.3　什么时候等同于强星收敛

在 $\mathcal B(H)$ 中，$T_\alpha\to T$ 强星收敛是指对每个向量 $\xi$，$T_\alpha\xi\to T\xi$ 且 $T_\alpha^*\xi\to T^*\xi$。它比只测试 $T_\alpha$ 的强收敛多出伴随的这一半。

**命题 42.4（有界严格收敛与算子拓扑）。** 在 $\mathcal A$ 的任一忠实非退化等距表示中，范数一致有界的严格收敛网给出强星收敛。若 $\mathcal A=\mathcal K(H)$ 在 $H$ 上按自然方式作用，则在 $M(\mathcal A)=\mathcal B(H)$ 的每个有界球上，强星收敛和严格收敛等价。

**证明。** 令 $D_\alpha=T_\alpha-T$。对 $a\xi$ 有 $\|D_\alpha a\xi\|\le\|D_\alpha a\|\|\xi\|\to0$，所以在有限线性组合上也收敛。非退化性使这些向量稠密，共同范数界把极限推广到整个 $H$；伴随由严格连续性给出相同结论。若 $\mathcal A=\mathcal K(H)$ 且有界网的强星极限为 $T$，则对秩一算子 $\theta_{u,v}$，
$$
D_\alpha\theta_{u,v}=\theta_{D_\alpha u,v},\qquad
\theta_{u,v}D_\alpha=\theta_{u,D_\alpha^*v}.
$$
两者范数随向量范数趋零；线性组合推广到有限秩算子，再用 $\sup_\alpha\|D_\alpha\|<\infty$ 和有限秩在紧算子中的范数稠密性，推广到每个紧算子。于是右、左两侧的范数都趋零，这就是所需的严格极限。

## 习题

[查看本章题解](SOLUTIONS.md#第四十二章)

<div data-mb-exercise="ch42-ex01">

**练习 42.1（同一个投影序列的两个误差）。** 在 $H=\ell^2(\mathbb N)$ 上，令 $p_n$ 投影到前 $n$ 个坐标，取紧对角算子 $he_j=2^{-j}e_j$。计算 $p_h(I_H-p_n)$ 和 $\|I_H-p_n\|$，并说明为何第一个数趋于零并不单独证明 $p_n\to I_H$ 严格收敛。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2（有界球上逐坐标已足够）。** 对 $\mathcal A=c_0(\mathbb N)$ 和 $M(\mathcal A)=\ell^\infty$，证明范数一致有界的网严格收敛到 $t\in\ell^\infty$ 当且仅当它逐坐标收敛到 $t$。再构造一个无共同范数界的序列，说明去掉有界条件后反向可以失败。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3（一般代数中强星不足以检测严格收敛）。** 在 $\mathcal A=C([0,1])$ 的 Lebesgue 乘法表示中，取 $f_n(t)=(1-t)^n$。证明它的乘法算子强星趋于零，但在 $M(\mathcal A)$ 中不严格趋零。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4（为什么还要控制伴随）。** 在 $H=\ell^2(\mathbb N_0)$ 上取右移 $Se_j=e_{j+1}$。证明 $(S^*)^n$ 强收敛到零，但不在 $M(\mathcal K(H))$ 中严格趋零。用一个固定的秩一测试算子指出失败的那一侧。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5（有界球的严格闭性与正性）。** 设 $T_\alpha$ 是 $M(\mathcal A)$ 中的正收缩，且严格 Cauchy。证明它有严格极限 $T$，并证明 $T$ 仍为正收缩。与此相反，给出严格收敛到正收缩但各项并不正的一个序列。

</div>
