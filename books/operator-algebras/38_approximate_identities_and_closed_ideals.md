# 第三十八章　没有单位时，怎样逼近单位并计算商范数

紧算子代数没有单位，但在有限维子空间上的正交投影，可以逐个逼近它的每个元素。一般闭理想未必有足够多的投影，这个办法还能成立吗？本章只用[第三十七章](37_abstract_cstar_positivity_and_gelfand_naimark.md)的正性和连续函数演算，构造正收缩组成的双侧逼近单位，再用同一族收缩计算商范数和表示的实际作用空间。

## 38.1　用有限组元素构造双侧逼近

**定义 38.1（正收缩逼近单位）。** 设 $\mathcal A$ 是 $C^*$ 代数。若有向网 $(e_\alpha)_\alpha$ 中每个 $e_\alpha$ 都在 $\mathcal A$ 内，且 $e_\alpha\ge0$、$\|e_\alpha\|\le1$，并且对每个 $x\in\mathcal A$ 有 $e_\alpha x\to x$、$xe_\alpha\to x$（均为范数收敛），称它为正收缩逼近单位。无单位时，以下含 $1$ 的运算在第三十七章的单位化中进行；零代数取 $\mathbb C$ 为单位化。

**定理 38.2（有限组元素的双侧估计）。** 对有限子集 $F\subseteq\mathcal A$ 和 $\delta>0$，设
$$
s_F=\sum_{x\in F}(x^*x+xx^*),\qquad
e_{F,\delta}=s_F(s_F+\delta1)^{-1}.
$$
则 $e_{F,\delta}\in\mathcal A$ 是正收缩，且每个 $x\in F$ 满足
$$
\max\{\|x-xe_{F,\delta}\|,\|x-e_{F,\delta}x\|\}\le \frac{\sqrt\delta}{2}.
\tag{38.1}
$$
按 $F$ 扩大、$\delta$ 减小给指标定向，所得网是正收缩逼近单位。若 $\mathcal A$ 可分，可选出一个正收缩逼近单位序列。

**证明。** $s_F$ 是正元之和；$s_F+\delta1$ 可逆，且 $e_{F,\delta}$ 对应函数 $t\mapsto t/(t+\delta)$，值在 $[0,1]$ 中。它由单位化中一个元素乘 $s_F$ 得到，仍属于 $\mathcal A$。记 $c=1-e_{F,\delta}$，则 $c$ 是正收缩。由 $0\le x^*x\le s_F$ 和 $0\le xx^*\le s_F$，
$$
0\le c x^*x c\le c s_F c,\qquad
0\le c xx^* c\le c s_F c.
$$
在正元之间，序关系蕴含范数比较：用第三十七章的等距表示，把正元的范数写成单位向量二次型的上确界。两边应用 $C^*$ 恒等式，得到 $\|xc\|^2,\|cx\|^2\le\|c s_F c\|$。函数演算和 $(t+\delta)^2\ge4t\delta$ 给
$$
\|c s_F c\|=\max_{t\in\sigma(s_F)}\frac{t\delta^2}{(t+\delta)^2}\le\frac{\delta}{4}.
$$
从包含给定 $x$ 的指标起，(38.1) 就适用于 $x$；令 $\delta$ 减小得到两个范数极限。若取可数稠密集 $\{x_j:j\ge1\}$，使用 $F_n=\{x_1,\ldots,x_n\}$、$\delta=n^{-2}$，则估计先给出稠密集上的两个极限。收缩性给出 $\|e_n(x-x_j)-(x-x_j)\|\le2\|x-x_j\|$，右乘同理，故极限推广到每个 $x$。$F=\varnothing$ 和 $\mathcal A=\{0\}$ 时公式取 $e=0$，并不要求指标网中有非零元素。

## 38.2　闭双侧理想自动对伴随封闭

**命题 38.3（理想上的逼近和商范数）。** 设 $I$ 是 $\mathcal A$ 的闭双侧线性理想，不预先假定 $I^*=I$。则 $I^*=I$。若 $(e_\alpha)_\alpha$ 是 $I$ 的正收缩逼近单位，令 $c_\alpha=1-e_\alpha$，记 $q(x)=x+I$。则
$$
\|q(x)\|=\lim_\alpha\|x c_\alpha\|
        =\lim_\alpha\|c_\alpha x\|
        =\lim_\alpha\|c_\alpha x c_\alpha\|.
\tag{38.2}
$$
商空间 $\mathcal A/I$ 在商范数和诱导的乘法、伴随下是 $C^*$ 代数。

**证明。** 若 $x\in I$，则 $s=x^*x\in I$，因为 $I$ 是左理想。对 $\delta>0$ 令 $e=s(s+\delta1)^{-1}\in I$，这里用到了右理想性质，且单位化中的标量部分不影响归属。与 (38.1) 相同的谱估计给 $\|x-xe\|^2\le\delta/4$。故 $ex^*\to x^*$；每个 $ex^*$ 属于 $I$，由闭性得 $x^*\in I$。于是 $I$ 本身是 $C^*$ 代数，可以使用定理 38.2。

$x c_\alpha$、$c_\alpha x$、$c_\alpha x c_\alpha$ 都与 $x$ 相差 $I$ 中的元素，所以三者范数均不小于 $\|q(x)\|$。另一方面，对任意 $y\in I$，
$$
\|x c_\alpha\|\le \|x+y\|+\|y c_\alpha\|,\qquad
\|y c_\alpha\|\to0.
$$
先取网的上极限，再对 $y$ 取下确界，得到第一条极限。左乘的情形可取伴随，双侧乘的范数则夹在 $\|q(x)\|$ 与 $\|x c_\alpha\|$ 之间。这里不需要 $e_\alpha$ 在原代数中范数收敛。

伴随因为 $I^*=I$ 而良定义，并等距；乘法因为 $I$ 是双侧理想而良定义。对两类各取任意代表，用次乘性取两次下确界，得商范数也次乘。完备性可按商空间的级数证明：从 Cauchy 列取子列，使相邻差的商范数小于 $2^{-j}$；为每个差选范数小于 $2^{1-j}$ 的代表，并从首项代表开始求和，得到一个极限代表。最后用 (38.2) 得
$$
\|q(x)\|^2
=\lim_\alpha\|x c_\alpha\|^2
=\lim_\alpha\|c_\alpha x^*x c_\alpha\|
=\|q(x^*x)\|.
$$
因此商满足 $C^*$ 恒等式；$I=0$ 或 $I=\mathcal A$ 时公式也分别给出原范数或零范数。

## 38.3　表示中逼近到哪个投影

**命题 38.4（作用子空间上的强极限）。** 设 $\pi:\mathcal A\to\mathcal B(H)$ 是复线性星同态，不要求保单位。记
$$
H_{\mathrm{ess}}=\overline{\operatorname{span}}\{\pi(a)\xi:a\in\mathcal A,\ \xi\in H\}.
$$
$\pi$ 在 $H_{\mathrm{ess}}^\perp$ 上恒为零，且对任一正收缩逼近单位 $(e_\alpha)_\alpha$，$\pi(e_\alpha)$ 强收敛到 $H_{\mathrm{ess}}$ 的正交投影。特别地，当且仅当 $H_{\mathrm{ess}}=H$ 时，强极限才是 $I_H$；此时称表示为非退化的。

**证明。** 先说明 $\|\pi(a)\|\le\|a\|$。若 $\mathcal A$ 含幺，$\pi(1)$ 是正交投影；每个 $\pi(a)$ 都能在左右乘 $\pi(1)$ 而不变。限制到这个投影的像上便是含幺星同态，若像为零则结论直接成立。若 $\mathcal A$ 无单位，$\widetilde\pi(a+\lambda1)=\pi(a)+\lambda I_H$ 是单位化上的含幺星同态。两种非零情形都可对正元 $\|a\|^2 1-a^*a$ 取像：它有代数内平方根，所以像也是正元。由算子二次型得到 $\|\pi(a)\|^2\le\|a\|^2$。

若 $\xi\perp H_{\mathrm{ess}}$，则对任意 $\eta\in H$ 有 $\langle\pi(a)\xi,\eta\rangle=\langle\xi,\pi(a^*)\eta\rangle=0$，故 $\pi(a)\xi=0$。在 $\pi(a)\xi$ 上，
$$
\|\pi(e_\alpha)\pi(a)\xi-\pi(a)\xi\|\le\|e_\alpha a-a\|\|\xi\|\to0.
$$
所以在这些向量的有限线性组合上收敛到恒等；由 $\|\pi(e_\alpha)\|\le1$，一致范数界把收敛推广到其闭包。正交补上全部为零，合起来就是所述强极限。

在 $\ell^2(\mathbb N)$ 上，紧算子的恒等表示是非退化的：每个标准基向量都在一个秩一投影的像中。然而有限坐标投影到 $I_H$ 的范数距离始终是 $1$。表示中的强极限因此不同于在代数内添了一个范数极限。下一章用同样的逼近考察介于角代数和理想之间的情形。

## 习题

[查看本章题解](SOLUTIONS.md#第三十八章)

<div data-mb-exercise="ch38-ex01">

**练习 38.1（常数能否更小）。** 固定 $\delta>0$，在 $\mathcal A=\mathbb C$ 中为仅含一个正数 $x$ 的 $F$ 写出 $e_{F,\delta}$，再求 $|x(1-e_{F,\delta})|$ 在 $x\ge0$ 上的最大值。在一般情形，怎样用 $2\times2$ 矩阵中的单个 $x$ 使 (38.1) 取等？矩阵单位记为 $E_{ij}$。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2（非可分时为何可能需要网）。** 对不可数集合 $S$，$c_0(S)$ 是满足每个 $\varepsilon>0$ 时仅有有限个坐标满足 $|x_s|\ge\varepsilon$ 的复函数组成的代数，范数为上确界范数。证明有限集合的指示函数按包含关系组成正收缩逼近单位，而 $c_0(S)$ 没有逼近单位序列。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3（从商里提起正收缩）。** 设 $I$ 为闭双侧理想，$q:\mathcal A\to\mathcal A/I$ 为商映射。证明每个正收缩 $b\in\mathcal A/I$ 都有正收缩代表，并且 $b\ne0$ 时可以选到范数恰为 $\|b\|$ 的正代表。说明不需要先从所有代表中找到一个范数最小的代表。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4（同一个表示里的两种收敛）。** 设 $H=\ell^2(\mathbb N)$，$p_n$ 投影到前 $n$ 个坐标。证明 $(p_n)$ 是 $\mathcal K(H)$ 的正收缩逼近单位。令 $\pi(k)=k\oplus 0$ 作用于 $H\oplus\mathbb C$，求 $\pi(p_n)$ 的强极限及它到该极限的算子范数距离。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5（逐渐看不见的坐标）。** 设 $a=(a_n)_{n\ge1}$ 为有界复序列，$D$ 为 $H=\ell^2(\mathbb N)$ 上的对角算子 $De_n=a_ne_n$。以练习 38.4 的投影，在 $\mathcal B(H)/\mathcal K(H)$ 中计算 $q(D)$ 的范数，给出 $q(D)=0$ 的充要条件。再求 $q(D)$ 在 $a_n=(-1)^n$ 时的逆与范数。

</div>
