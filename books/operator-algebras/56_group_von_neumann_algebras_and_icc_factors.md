# 第五十六章　群的共轭类为什么决定弱闭代数的中心

正则表示把群元素实现为平移，但对这些平移取弱算子闭包后，已经不能只靠有限群多项式来描述所有元素。一个仍然可计算的对象是每个算子在单位坐标上的像，它把算子转成一个平方可和族。本章证明这份系数不丢失任何算子信息，并由中心元素的共轭对称性给出因子的判据。

## 56.1　正则表示的两个方向和一份迹

设 $G$ 是离散群，$H=\ell^2(G)$。沿用[第五十一章](51_discrete_group_cstar_algebras_and_folner_approximation.md)的左正则表示 $\lambda_g\delta_t=\delta_{gt}$。再定义右正则表示 $R_h\delta_t=\delta_{t h^{-1}}$；取逆是为了使 $R_gR_h=R_{gh}$。两者分别是群的酉表示，且 $\lambda_g R_h=R_h\lambda_g$，因为两种作用都送坐标 $t$ 到 $gth^{-1}$。

**定义 56.1（群 von Neumann 代数）。** 记
$$
L(G)=\{\lambda_g:g\in G\}''
$$
为左正则表示所生成的群 von Neumann 代数。由[第八章](08_operator_topologies_and_the_bicommutant.md)的双交换子定理，群多项式的线性张成在 $L(G)$ 中弱算子稠密。这里不假定 $G$ 可数，也不假定它满足 Følner 条件。

**命题 56.2（正则迹）。** 在 $L(G)$ 上，$\tau(T)=\langle\delta_e,T\delta_e\rangle$ 是忠实正规迹态。

**证明。** 它是单位向量的读数，故为态；它由到 $\mathbb C\delta_e$ 的秩一投影所给的迹类泛函限制而来，所以按[第十四章](14_trace_class_predual_and_ultraweak_continuity.md)的定义正规。由于 $R_h$ 与左平移交换，$L(G)$ 中每个元素也与 $R_h$ 交换。若 $\tau(T^*T)=0$，则 $T\delta_e=0$，再用右平移得到
$$
T\delta_t=T R_{t^{-1}}\delta_e=R_{t^{-1}}T\delta_e=0
\qquad(t\in G).
$$
基向量的线性张成稠密，故 $T=0$。对正元取平方根，就得到忠实性。

迹等式先在两个群多项式之间成立，因为 $\tau(\lambda_g\lambda_h)=\mathbf1_{\{gh=e\}}=\mathbf1_{\{hg=e\}}=\tau(\lambda_h\lambda_g)$。固定一个群多项式 $S$ 时，两个泛函 $T\mapsto\tau(ST)$、$T\mapsto\tau(TS)$ 都在弱算子拓扑中连续：每个只是把单位坐标的两个测试向量之一换成 $S\delta_e$ 或 $S^*\delta_e$。由弱算子稠密性，等式对每个 $T\in L(G)$ 成立。现在固定这个任意 $T$，关于 $S$ 的两个泛函也弱算子连续，再用同一条稠密性，得到任意 $S,T\in L(G)$ 上的迹等式。这个证明每次只移动一个因子，没有假设弱算子拓扑下两个同时变化的算子可以连续相乘。

## 56.2　一个向量确定整个算子

**命题 56.3（群系数与矩阵条目）。** 对 $T\in L(G)$，记
$$
\widehat T(g)=\langle\delta_g,T\delta_e\rangle\qquad(g\in G).
$$
则 $(\widehat T(g))_{g\in G}\in\ell^2(G)$，并有
$$
\langle\delta_s,T\delta_t\rangle=\widehat T(st^{-1}),\qquad
\tau(T^*T)=\sum_{g\in G}|\widehat T(g)|^2 .
\tag{56.1}
$$
所以 $\widehat T$ 唯一确定 $T$。

**证明。** 第一组系数来自向量 $T\delta_e$，故平方可和；正交基展开给第二个等式。在非可数群上，平方和理解为所有有限部分和的上确界，仍有 Parseval 恒等式。利用右平移与 $T$ 交换，
$$
T\delta_t=R_{t^{-1}}T\delta_e
=\sum_{g\in G}\widehat T(g)\delta_{gt},
$$
级数按 Hilbert 空间范数理解。从第 $s$ 个坐标取值时，仅留下 $gt=s$ 的一项，得到第一式。若两个算子系数相等，则由第一式可知在每个基向量上的像相同，故算子相等。

这些系数只保证平方可和，不能自动把算子写成 $\sum_g\widehat T(g)\lambda_g$ 的算子范数收敛和。例如有限支撑截断必然在 (56.1) 的迹平方范数下逼近，不能仅由此推出算子范数也逼近。

## 56.3　共轭类如何进入中心

**定理 56.4（ICC 因子判据）。** $L(G)$ 是因子，当且仅当每个非单位群元素的共轭类都是无限的。后一条件通常简称为 ICC 条件；平凡群也按空量词满足该条件。

**证明。** 对 $T\in L(G)$ 和 $h\in G$，
$$
\lambda_h T\lambda_h^*\delta_e
=\sum_g\widehat T(g)\delta_{hgh^{-1}},
$$
这里先用 (56.1) 的基向量展开，再施以 $\lambda_h$。因此 $\lambda_h T\lambda_h^*=T$ 等价于 $\widehat T$ 在共轭 $g\mapsto hgh^{-1}$ 下保持。若 $T$ 中心，显然与每个左平移交换。反过来，与所有左平移交换就与所有群多项式交换，并由固定乘法的弱算子连续性，与其弱闭包 $L(G)$ 中所有元素交换。因此中心元素恰是系数在每个共轭类上为常值的算子。

若 $G$ 满足 ICC 条件，任何非单位共轭类上若有一个非零常值，其平方和都将无界，违反 (56.1)。所以中心元素只能有 $\widehat T(e)$ 一个非零系数，由系数唯一性得 $T=\widehat T(e)I$，故是因子。相反，若非单位元素有有限共轭类 $C$，则 $\sum_{g\in C}\lambda_g$ 属于 $L(G)$，共轭会置换和式的各项，所以它中心。其在 $\delta_e$ 上的像是 $\sum_{g\in C}\delta_g$，非零且与 $\delta_e$ 正交，因而不是标量单位。于是 $L(G)$ 不是因子。

## 习题

[查看本章题解](SOLUTIONS.md#第五十六章)

<div data-mb-exercise="ch56-ex01">

**练习 56.1（有限群的中心可以直接相乘）。** 取 $G=S_3$。记 $s$ 为三个换位的左正则算子之和，$t$ 为两个三循环的左正则算子之和。证明中心由 $I,s,t$ 线性张成，并计算 $s^2,st,t^2$。

</div>

<div data-mb-exercise="ch56-ex02">

**练习 56.2（不可颠倒两个群指标）。** 对 $T=\sum_g a_g\lambda_g$ 及 $x,y\in G$，求 $\langle\delta_x,T\delta_y\rangle$。再求 $T^*$ 的群系数，并以迹平方范数验证取伴随保持该范数。要求适用于不交换的群。

</div>

<div data-mb-exercise="ch56-ex03">

**练习 56.3（有中心群元时）。** 设 $G$ 有非单位中心元素 $z$。证明 $\lambda_z$ 是 $L(G)$ 中的非标量中心元。若 $G$ 交换，说明 $L(G)$ 为什么本身交换；这样的代数什么时候是因子？

</div>

<div data-mb-exercise="ch56-ex04">

**练习 56.4（自由群满足 ICC）。** 对两个生成元的自由群 $F_2$，给任一非单位约化词 $g$，选一个字母 $s$，使 $s^m g s^{-m}$ 在相接位置都不发生消去。用约化词长度证明非单位共轭类无限，从而 $L(F_2)$ 是因子。

</div>

<div data-mb-exercise="ch56-ex05">

**练习 56.5（迹范数下的精确逼近）。** 对 $S,T\in L(G)$，证明 $\tau(S^*T)=\sum_g\overline{\widehat S(g)}\widehat T(g)$。若 $F\subset G$ 有限、$T_F=\sum_{g\in F}\widehat T(g)\lambda_g$，求 $\tau((T-T_F)^*(T-T_F))$，并证明它沿有限子集包含网趋零。

</div>
