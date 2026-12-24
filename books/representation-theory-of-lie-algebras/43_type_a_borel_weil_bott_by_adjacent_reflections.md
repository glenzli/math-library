# 第四十三章　A 型 Borel–Weil–Bott：为什么要先平移再排序

负权的旗标线丛没有零次截面，但可能在更高次数留下一个表示。秩二时我们曾沿两种射影直线简化这个问题；任意维数也可以一次只忘掉一个子空间。真正容易漏掉的不是排序，而是排序前的那一个平移：忘掉一层后，纤维上的负次数不仅要改成正次数，还会产生行列式扭转。把相邻两项的变化都写清楚，移位、奇点消失和上同调次数便会从同一个交换规则里出现。

## 43.1 忘掉一个子空间，纤维只剩一条射影直线

沿用[第四十二章](42_full_flags_dominant_borel_weil_and_kodaira.md)的 $X,\mathcal L_\lambda$。取 $1\le i<n$，投影 $p_i:X\to Y_i$ 忘掉 $F_i$。在 $Y_i$ 上，$E=F_{i+1}/F_{i-1}$ 是秩二向量丛；补回 $F_i$ 就是选 $E$ 中的一条子线 $F_i/F_{i-1}$。故 $X=\mathbf P_{\mathrm{lines}}(E)$ 相对于这个投影，$L_i=\mathcal O(-1)$，且

$$
 L_{i+1}\simeq p_i^*(\det E)\otimes L_i^{-1}.
$$

其他 $L_j$ 可从 $Y_i$ 拉回。记 $A=\bigotimes_{j\ne i,i+1}L_j^{-\lambda_j}$ 为基底上的线丛，令 $d=\lambda_i-\lambda_{i+1}$，则

$$
 \mathcal L_\lambda\simeq\mathcal O(d)\otimes p_i^*\!\left((\det E)^{-\lambda_{i+1}}\otimes A\right).
$$

这将线丛的相对次数与来自基底的因子分开，方便核对下一步的扭转。

## 43.2 一次负次数翻转成较低的上同调次数

定义 $\rho=(n-1,n-2,\ldots,0)$，记 $s_i$ 交换坐标 $i,i+1$，并设

$$
 s_i\mathbin{\cdot}\lambda=s_i(\lambda+\rho)-\rho.
$$

所以 \(\mu=s_i\mathbin{\cdot}\lambda\) 的两项为 $\mu_i=\lambda_{i+1}-1$、$\mu_{i+1}=\lambda_i+1$，其余不变。

**命题（相邻反射）。** 若 $d=-1$，$\mathcal L_\lambda$ 的全部上同调为零。若 $d\le-2$，则自然等变地有

$$
 H^j(X,\mathcal L_\lambda)\simeq H^{j-1}(X,\mathcal L_\mu).
$$

**证明。** 由[第十七章的射影直线丛计算](17_fiber_reflections_and_borel_weil_bott_for_sl3.md)，相对次数 $-1$ 时所有直接像为零，故由 Leray 上同调为零。若 $d=-m-2$，其中 $m\ge0$，则唯一可能的直接像是一次，纤维部分为 $\operatorname{Sym}^m E\otimes\det E$。张上基底因子，并用秩二同构 $E\simeq E^\vee\otimes\det E$，得到

$$
 \begin{aligned}
 R^1(p_i)_*\mathcal L_\lambda
 &\simeq \operatorname{Sym}^m E^\vee
       \otimes(\det E)^{m+1-\lambda_{i+1}}\otimes A\\
 &\simeq \operatorname{Sym}^m E^\vee
       \otimes(\det E)^{-\mu_{i+1}}\otimes A
 \simeq (p_i)_*\mathcal L_\mu.
 \end{aligned}
$$

第二步用 $m+1-\lambda_{i+1}=-\lambda_i-1$，最后一步用 $\mu_i-\mu_{i+1}=m\ge0$。$\mathcal L_\mu$ 没有正次直接像。于是两边的 Leray 谱序列分别只剩一次行和零次行，给出上述换算。负下标的上同调理解为零。

## 43.3 只数严格倒序，不交换相等项

令 $t=\lambda+\rho$，将各项弱降序排列为 $t'=(t'_1,\ldots,t'_n)$，并记

$$
 \ell(t)=\#\{(i,j):i<j,\ t_i<t_j\}.
$$

**定理（全旗标的 A 型 Borel–Weil–Bott）。** 若 $t$ 有重复项，则全部上同调消失。若各项互异，设 $\mu=t'-\rho$，则唯一非零上同调为

$$
 H^{\ell(t)}(X,\mathcal L_\lambda)\simeq V_\mu^\vee.
$$

它的维数是 $\prod_{i<j}\frac{t'_i-t'_j}{j-i}$。

**证明。** 若有相邻的严格倒序 $t_i<t_{i+1}$，则 $d+1=t_i-t_{i+1}<0$，相邻反射可用。它交换这两项，使严格倒序对数恰减一，并将求取的上同调下标减一。重复操作直到弱降序，共交换 $\ell(t)$ 次。若有重复项，那时有两个相等项相邻，$t'_i-t'_{i+1}=0$ 对应相对次数 $-1$，全部消失。若无重复，$t'_i-t'_{i+1}\ge1$，故 $\mu$ 支配；由第四十二章，排序后的权只在零次有 $V_\mu^\vee$。原权只在 $\ell(t)$ 次留下它。Weyl 维数公式中分子为 $\mu_i-\mu_j+j-i=t'_i-t'_j$，得到维数。即使有多条交换路径，严格排序的终点和倒序对数都已确定；这里只断言计算得到同构的表示，不要求不同路径给出完全相同的同构映射。

例如 $n=4$，$\lambda=(0,2,0,-1)$ 时，$t=(3,4,1,-1)$，一次交换得到 $(4,3,1,-1)$，故只在一次上同调出现最高权 $(1,0,-1,-1)$ 的不可约表示。

## 43.4 Euler 特征看得见符号，但不是消失证明

令 $\chi(X,\mathcal L_\lambda)=\sum_j(-1)^j\dim H^j(X,\mathcal L_\lambda)$。定理给出直接的无排序公式

$$
 \chi(X,\mathcal L_\lambda)=\prod_{i<j}\frac{t_i-t_j}{j-i}.
$$

若有重复项，右侧为零。若无重复，每换一对严格倒序的相邻项，分子是交替乘积，变号一次，所以未排序的乘积正是 $(-1)^{\ell(t)}$ 乘排序后的维数。反过来，即使先知道这个 Euler 公式，也不能从零推出全部上同调消失，因为不同次数可能相消；这里的消失仍来自相对次数等于 $-1$ 的实际计算。

## 习题

<div data-mb-exercise="ch43-ex01">

设 $n=4$、$\lambda=(-2,0,2,-1)$。分别从前两个可能的倒序相邻交换开始，给出两条完整的排序路径，并求非零上同调的次数与表示。

</div>

<div data-mb-exercise="ch43-ex02">

设 $n=4$、$\lambda=(-2,1,0,-1)$。它的三个起始相对次数都不是 $-1$，为何全部上同调仍然消失？写出导致消失的一次有效反射。

</div>

<div data-mb-exercise="ch43-ex03">

对四维空间的全旗标，计算典范丛的全部上同调。以其最高非零次数与表示核对 Serre 对偶给出的预期。

</div>

<div data-mb-exercise="ch43-ex04">

对本章例子 $\lambda=(0,2,0,-1)$，分别由排序后维数与未排序 Euler 乘积计算 $\chi(X,\mathcal L_\lambda)$。列出 Weyl 维数乘积的六个因子。

</div>

<div data-mb-exercise="ch43-ex05">

若将 $\lambda$ 的每一坐标同时减二，说明上同调次数、维数和等变表示各怎样变化。为什么不能从无排序 Euler 乘积看出表示的这一变化？

</div>

[查看本章题解](SOLUTIONS.md#第四十三章)
