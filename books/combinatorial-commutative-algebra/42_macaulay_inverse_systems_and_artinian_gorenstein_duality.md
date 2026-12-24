# 第四十二章　Macaulay 逆系统：用一个多项式读出 Artin Gorenstein 商环

给一个有限维的分次商环，通常先列出若干关系，再逐次数把多余的单项式删掉。有另一种做法：不直接给关系，而给一个多项式，让变量作为偏微分算子去作用，所有把它杀掉的算子就是关系。这个做法特别适合底部只有一个方向的 Artin 环。一个最高次的线性泛函，便能把各次数配成对偶，并从微分像的秩读出整个 Hilbert 函数。本章把这两个方向都证明清楚。

## 42.1 用微分实现分次配对

设 $k$ 为特征零域，$S=k[x_1,\ldots,x_n]$，$D=k[y_1,\ldots,y_n]$。规定 $x_i$ 作用于 $D$ 就是 $\partial/\partial y_i$，把 $f$ 的作用写成 $f\cdot F$。对多指标 $\alpha$，记 $y^{[\alpha]}=y^\alpha/\alpha!$。于是

$$
 x^\beta\cdot y^{[\alpha]}=
 \begin{cases}
 y^{[\alpha-\beta]},&\beta_i\le\alpha_i\text{ 对所有 }i,\\
 0,&\text{否则}.
 \end{cases}
$$

在同次数 $d$，取作用结果的常数，就给 $S_d$ 与 $D_d$ 的完美配对，因为两组上述基恰好逐项对偶。以下用普通除阶乘的写法，它要求特征零；正特征不能直接用普通偏微分替代这一配对。

对齐次非零 $F\in D_s$，定义

$$
 I_F=\operatorname{Ann}(F)=\{f\in S:f\cdot F=0\},\qquad A_F=S/I_F.
$$

所有高于 $s$ 次的算子都杀 $F$，所以 $A_F$ 有限维。$I_F$ 是理想，因为微分算子的作用可复合；它也是齐次的，因为对 $F$ 作用后不同的输入次数落在不同的剩余次数中。

## 42.2 正好留下一个顶次数底方向

设 $\mathfrak m=\bigoplus_{i>0}(A_F)_i$。底（socle）指被 $\mathfrak m$ 杀掉的子空间。对一个标准分次有限维商环，底若是一维，就称为 Artin Gorenstein，本章使用的是这个等价判据。

**定理（一个逆系统生成元给出完美配对）。** $A_F$ 的底恰是 $(A_F)_s$，它为一维；而且乘法后在 $F$ 上求值给完美配对

$$
 (A_F)_d\times(A_F)_{s-d}\longrightarrow k,\qquad
 (\bar f,\bar g)\longmapsto (fg)\cdot F
 \qquad(0\le d\le s).
$$

**证明。** 在次数 $s$，$S_s\to k$ 是由 $F$ 给的非零线性泛函，核恰为 $(I_F)_s$，故商为一维。对非零 $\bar f$，有 $f\cdot F\ne0$，是次数 $s-d$ 的多项式，由同次数完美配对可取一个 $g$ 将它配成非零常数。两侧交换同理，因此新配对两个核都为零，有限维下恰是完美配对。次数 $s$ 的元素必被正次元素杀掉；若 $d<s$ 的非零元素在底中，上面的正次伙伴 $g$ 却把它乘成非零，矛盾。底是分次的，因而没有低次部分。

对每个 $d$，写催化矩阵（catalecticant）的线性算子为

$$
 C_d(F):S_d\longrightarrow D_{s-d},\quad f\longmapsto f\cdot F.
$$

其核正好就是 $(I_F)_d$，所以 Hilbert 函数 $h_d=\dim_k(A_F)_d$ 等于其秩。完美配对又给 $h_d=h_{s-d}$。这里的矩阵不必方阵；只有在 $d=s-d$ 时，才可能直接从一个方形配对表来读。

## 42.3 反过来，从顶次数泛函恢复关系

**定理（Artin Gorenstein 商的逆构造）。** 设 $A=S/I$ 是标准分次的有限维商环，$A_0=k$，底为一维并在次数 $s$。则有齐次 $F\in D_s$ 使 $I=\operatorname{Ann}(F)$，且 $F$ 只差非零标量而唯一。

**证明。** 给任意非零齐次元 $a\in A_d$，在所有仍使 $ab\ne0$ 的齐次 $b$ 中选择最高次数的一个。这总能做到，因为 $b=1$ 可用而 $A$ 有限维。对每个一次生成元 $x_i$，$abx_i=0$，否则 $bx_i$ 次数更高，所以 $ab$ 在底中。它必须处于 $s$ 次，故 $b$ 在 $s-d$ 次。这也说明没有次数超过 $s$ 的非零元，底正是最高的 $A_s$。

取非零线性泛函 $\lambda:A_s\to k$，沿投影拉回 $S_s$。同次数完美配对给唯一 $F$ 实现它。若齐次 $f\in I_d$ 且 $d\le s$，那么对所有 $g\in S_{s-d}$，$(gf)\cdot F=\lambda(\overline{gf})=0$，故 $f\cdot F=0$。若 $f$ 不在 $I_d$，刚构造的 $b$ 给一个 $g$ 使 $\overline{gf}$ 是非零底元，它在 $\lambda$ 下不为零，故 $f$ 不杀 $F$。高于 $s$ 次在两边都为零，得到 $I=I_F$。改变 $\lambda$ 只能将 $F$ 乘一个非零数。

实际上，由所有 $I$ 中算子杀掉的 $D$ 中多项式空间就是 $S\cdot F$。在次数 $d$，被 $I$ 杀掉等价于以同次数配对消去 $I_d$：对低次 $f\in I$，再乘任意互补次的 $g$，仍有 $gf\in I_d$，足以检测 $f$ 作用是否为零。因此该空间在 $d$ 次的维数为 $h_d$。另一方面，$S_{s-d}\cdot F$ 包含在其中，且其维数是 $h_{s-d}=h_d$，故相等。

## 习题

<div data-mb-exercise="ch42-ex01">

取 $F=y_1^{[2]}y_2$。求 $I_F$、Hilbert 函数，以及 $C_1(F)$ 的两个列所给出的多项式。

</div>

<div data-mb-exercise="ch42-ex02">

对 $F=y_1^{[3]}+y_2^{[3]}$，证明 $I_F=(x_1x_2,x_1^3-x_2^3)$，并列出商环各次数的基。注意不必再加两个纯四次生成元。

</div>

<div data-mb-exercise="ch42-ex03">

对 $F=y_1^{[3]}+y_2^{[2]}y_3$，求 $C_2(F)$ 的秩及零空间，进而给出整个 Hilbert 函数。

</div>

<div data-mb-exercise="ch42-ex04">

给出 $S/(x_1,x_2)^2$ 的底及其维数，说明它不能由一个齐次非零逆系统生成元给出。

</div>

<div data-mb-exercise="ch42-ex05">

对 $F=y_1^{[2]}+y_1y_2+2y_2^{[2]}$，写出 $C_1(F)$ 的矩阵及 $C_2(F)$ 的核，并验证 $A_1$ 与自身的乘法配对非退化。

</div>

[查看本章题解](SOLUTIONS.md#第四十二章)
