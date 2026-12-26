# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** $\sum n^{-4}<\infty$，故 $u\in H$，但 $n^2u_n=1$ 对所有 $n$ 成立，其平方和无穷，故 $u\notin D(A)$。由命题 1.1，$T(h)u\to u$ 于 $H$。对任意固定整数 $N\ge1$，前 $N$ 个差商坐标都各自趋于 $-1$，所以它们的平方和趋于 $N$。全范数平方至少同样大，因而其下极限至少为 $N$。$N$ 任意，故差商范数趋于无穷。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** $A$ 逐坐标乘以 $-n^2$。归纳可知 $A^j$ 的定义域要求 $(n^{2j}u_n)\in H$，因为 $n\ge1$ 使较低次的乘子也受到这一次的控制。对 $z\ge0$，函数 $z^k e^{-tz}$ 的最大值在 $z=k/t$ 取得，值为 $(k/(et))^k$。把 $z$ 取为 $n^2$ 得到

$$
\sum_n n^{4k}e^{-2tn^2}|u_n|^2\le (k/(et))^{2k}\sum_n|u_n|^2.
$$

这既证明 $T(t)u$ 在所需定义域内，也给出取平方根后的范数估计。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 若 $\lambda_n\to\infty$，对任何范数至多为 $M$ 的初值，固定 $t>0$ 后，像的第 $N$ 项以后尾部范数至多为 $M\sup_{n>N}e^{-t\lambda_n}$，随 $N\to\infty$ 一致趋零。逐坐标选取收敛子列并用这个尾部界，知像相对紧。若 $\lambda_n$ 不趋于无穷，则有 $L<\infty$ 和互异的 $n_j$ 使 $\lambda_{n_j}\le L$。各 $R(t)e_{n_j}$ 分别在不同的坐标上取绝对值至少 $e^{-tL}$ 的值，距离两两不小于 $\sqrt2e^{-tL}$，因而无收敛子列。

若 $\lambda_n=1/n^2$，对固定初值 $u$，每个坐标趋于零，余下的无限尾部一致由 $u$ 的平方可和尾部控制，故 $R(t)u\to0$。而 $\lambda_n$ 不趋于无穷，所以上一段的必要性证明说明每个正时间的像仍可不相对紧。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 令 $D_t(a)=e^{-2t}+a^2(1-e^{-2t})$。求导并合并两项，得到

$$
G_t'(a)=\frac{e^{-2t}}{D_t(a)^{3/2}}\le e^t.
$$

在 $a=0$ 取到等号。由中值定理，第一坐标的 Lipschitz 常数至多为 $e^t$，高坐标的线性算子范数至多为 $e^{-4t}\le e^t$，两部分的平方相加得到 $\|S(t)u-S(t)v\|\le e^t\|u-v\|$。令 $u=a e_1$、$v=0$，让 $a\to0$，范数商趋于 $G_t'(0)=e^t$，故常数最小。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 由 (1.2)，对于 $t>0$ 总有 $|G_t(a)|\le(1-e^{-2t})^{-1/2}$。令

$$
t_c=\frac12\log\frac{1}{1-c^{-2}},\qquad t_d=\frac14\log\max\{1,R/d\}.
$$

当 $t\ge t_c$，第一坐标不超过 $c$。当 $t\ge t_d$，高坐标范数 $e^{-4t}R$ 不超过 $d$。故 $\max\{t_c,t_d\}$ 是一个吸收时刻。若 $c=1$，取单个初值 $2e_1$。其第一坐标为 $2/\sqrt{4-3e^{-2t}}$，在任意有限 $t\ge0$ 仍严格大于 $1$，故这一有界集始终没有被吸收。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 若 $\|u\|\le R$，则 $\|T(t)u\|\le e^{-t}R$。在 $t\ge\log\max\{1,R\}$ 时，像进入闭单位球。取有界初值序列 $u_j$ 和 $t_j\to\infty$，对充分大的 $j$ 有 $t_j\ge1$，且 $T(t_j-1)u_j$ 仍有界。于是 $T(t_j)u_j=T(1)T(t_j-1)u_j$ 的尾列在相对紧集中，故有收敛子列。

单点集 $\{0\}$ 紧、严格不变，并吸引每个有界集。由定理 2.1 的唯一性，它就是全局吸引子。若 $B_R=\{\|u\|\le R\}$，则 $\operatorname{dist}(T(t)B_R,\{0\})=R e^{-t}$，因为上界在 $u=R e_1$ 取得。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 对固定 $u$，每个坐标随着 $t\to\infty$ 而衰减为零，尾部范数由 $u$ 的尾部范数统一控制，所以在 $H$ 中趋于零。另一方面，$R(j)e_j=e^{-1/j}e_j$，故与 $e_j$ 的范数差趋于零。这列状态没有收敛子列，因为 $e_j$ 两两相距 $\sqrt2$。

若有全局吸引子 $\mathcal A$，它吸引有界集 $\{e_j:j\ge1\}$，从而 $d(R(j)e_j,\mathcal A)\to0$。从 $\mathcal A$ 中选 $a_j$，使 $\|a_j-R(j)e_j\|\le d(R(j)e_j,\mathcal A)+1/j$。紧性使 $a_j$ 有收敛子列，相应的 $R(j)e_j$ 也会收敛，矛盾。因此逐条轨道都趋零的半群仍可能没有全局吸引子。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 对 $0<|a|<1$，分母平方为 $a^2+(1-a^2)e^{-2t}>0$，对所有实数 $t$ 均有定义，且 $|G_t(a)|\le1$。同样的分母合并运算证明对任意 $r\in\mathbb R$、$s\ge0$ 有 $G_{r+s}(a)=G_s(G_r(a))$，故 $t\mapsto G_t(a)e_1$ 是完整有界轨道。若 $t\to-\infty$，分母趋于无穷，极限为 $0$。若 $t\to+\infty$，分母趋于 $|a|$，极限为 $e_1$ 当 $a>0$，为 $-e_1$ 当 $a<0$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 设 $\mathcal A$ 为全局吸引子，令 $B_0=\{z:d(z,\mathcal A)\le1\}$。该集合非空闭，因为点到非空集的距离是连续函数。固定 $a\in\mathcal A$，由 $\mathcal A$ 有界，$\sup_{b\in\mathcal A}d(a,b)$ 有限。用接近实现 $d(z,\mathcal A)$ 的点作三角不等式，即得 $B_0$ 也有界。全局吸引性保证任何有界初值集的像最终全在 $B_0$ 中，所以 $B_0$ 是吸收集。

对有界序列 $x_j$、$t_j\to\infty$，取 $B=\{x_j:j\ge1\}$。由吸引性，$d(S(t_j)x_j,\mathcal A)\to0$。选择 $a_j\in\mathcal A$ 使 $d(S(t_j)x_j,a_j)\le d(S(t_j)x_j,\mathcal A)+1/j$。$a_j$ 的任一收敛子列使相应的 $S(t_j)x_j$ 子列也收敛，故 $S(t)$ 渐近紧。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 各坐标的乘子满足正时间乘法律。第一坐标联合连续，高坐标由第一章的热模态连续性论证，故整体联合连续。固定 $t>0$，有界初值集的第一坐标经 $e^t$ 放大仍有界，尾部仍受 (1.1) 控制。逐坐标抽取子列及使用尾部估计，得到相对紧性。

但从 $e_1$ 出发，$\|\widetilde S(t)e_1\|=e^t\to\infty$，因此任何有界集都无法吸收单点初值集 $\{e_1\}$。以 $x_j=e_1$、$t_j=j$ 复查渐近紧性的定义，像范数趋于无穷，故渐近紧性也不成立。正时间对固定有界集的紧化不足以替代定理 2.1 的两个长期条件。

</div>
