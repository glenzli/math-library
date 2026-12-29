# #h-6c165005ccff6ca8 覆盖尺度、幂次与零维费用

## #h-e315ee745395b9c9 直径与尺度费用

**定义 1.1（直径与尺度费用）。** 设 $n$ 为正整数，$\mathbb R^n$ 取欧氏距离。非空集 $U\subset\mathbb R^n$ 的直径定义为
$$
\operatorname{diam}U=\sup\{|x-y|:x,y\in U\}.
$$
直径可以为 $+\infty$，单点集的直径为 $0$。

给定 $E\subset\mathbb R^n$ 和 $\delta>0$，若有限或可数个非空集合 $U_i\subset\mathbb R^n$ 满足
$$
E\subset\bigcup_i U_i,\qquad \operatorname{diam}U_i\le\delta\quad\text{对每个 }i,
$$
就称这族集合为 $E$ 的一个 $\delta$ 覆盖。盖片可以重叠，也不必包含于 $E$。允许用空族覆盖空集，空和为 $0$。

对于实数 $s\ge 0$，规定每块盖片的费用为
$$
w_s(U)=
\begin{cases}
(\operatorname{diam}U)^s,&s>0,\\
1,&s=0.
\end{cases}
$$
定义 $\mathcal H_\delta^s(E)$ 为所有 $\delta$ 覆盖的总费用 $\sum_i w_s(U_i)$ 的下确界。特别地，$s=0$ 时一块单点盖片也算一块，不需要解释 $0^0$。

## #h-953286c452273898 Hausdorff 外测度

**定义 1.2（Hausdorff 外测度）。** 对任意正整数 $n$、集合 $E\subset\mathbb R^n$ 和实数 $s\ge0$，定义
$$
\mathcal H^s(E)=\lim_{\delta\downarrow0}\mathcal H_\delta^s(E)
=\sup_{\delta>0}\mathcal H_\delta^s(E).
$$
上述尺度单调性保证极限存在，允许取值 $+\infty$。

命题 #h-fdfbd331e675768c（外测度性质）：对任意正整数 $n$、实数 $s\ge0$ 和 $\delta>0$，$\mathcal H_\delta^s$ 和 $\mathcal H^s$ 都是 $\mathbb R^n$ 上的外测度。也就是说，其中任一个函数 $M$ 都在空集上取 $0$，在 $E\subset F\subset\mathbb R^n$ 时满足 $M(E)\le M(F)$，并且对任意一列 $E_j\subset\mathbb R^n$ 满足
$$
M\left(\bigcup_{j=1}^{\infty}E_j\right)\le\sum_{j=1}^{\infty}M(E_j).
$$

**证明。** 先固定 $\delta$。由定义 1.1，空覆盖的费用为 $0$；而覆盖 $F$ 的任何一族盖片也覆盖 $E\subset F$。这给出空集取值和单调性。

证明可列次可加性时，若 $\sum_j\mathcal H_\delta^s(E_j)=+\infty$，不等式直接成立。否则，给定 $\varepsilon>0$，为每个 $E_j$ 选取一个总费用不超过 $\mathcal H_\delta^s(E_j)+\varepsilon 2^{-j}$ 的 $\delta$ 覆盖。把这些盖片合成一列，仍是可数族，且覆盖 $\bigcup_j E_j$。合并后的总费用不超过 $\sum_j\mathcal H_\delta^s(E_j)+\varepsilon$。令 $\varepsilon\downarrow0$，便得到所需不等式。

按定义 1.2 取上确界，空集取值和单调性得以保留。又因为对每个 $\delta>0$ 都有
$$
\mathcal H_\delta^s\left(\bigcup_j E_j\right)
\le\sum_j\mathcal H_\delta^s(E_j)
\le\sum_j\mathcal H^s(E_j),
$$
只对左端取尺度的上确界，就得到 $\mathcal H^s$ 的可列次可加性。

命题 #h-8eb330293e278f35（幂次比较）：设 $n$ 为正整数，$E\subset\mathbb R^n$，$0\le s<t$，$\delta>0$。则
$$
\mathcal H_\delta^t(E)\le\delta^{t-s}\mathcal H_\delta^s(E).
$$
特别地，若 $\mathcal H^s(E)<+\infty$，则 $\mathcal H^t(E)=0$。

**证明。** 对定义 1.1 中任一盖片 $U$，若直径 $d>0$，则 $w_t(U)=d^{t-s}w_s(U)\le\delta^{t-s}w_s(U)$，这也包括 $s=0$ 时的 $w_0(U)=1$。若 $d=0$，左端费用为 $0$，同一不等式仍成立。逐块相加，再对同一类 $\delta$ 覆盖取下确界，就得到第一式。若 $\mathcal H^s(E)$ 有限，则由定义 1.2，
$$
0\le\mathcal H_\delta^t(E)\le\delta^{t-s}\mathcal H^s(E).
$$
令 $\delta\downarrow0$，右端趋于 $0$，故 $\mathcal H^t(E)=0$。

## #h-bd0f431997b7686f Hausdorff 维数

**定义 1.9（Hausdorff 维数）。** 对任意正整数 $n$ 和 $E\subset\mathbb R^n$，定义
$$
\dim_{\mathrm H}E=\inf\{s\ge0:\mathcal H^s(E)=0\},
$$
其中 $\inf\varnothing=+\infty$。按此定义，空集的维数是 $0$。由命题 1.8，一旦某个幂次的外测度为零，所有更大幂次的外测度也为零。但这批幂次不一定有最小值，所以定义用的是下确界。

习题 #h-4a486f64e2a4e570（零维费用与两点临界尺度）：设 $n$ 为正整数，$E\subset\mathbb R^n$。证明：若 $E$ 恰有 $m$ 个点（允许 $m=0$），则 $\mathcal H^0(E)=m$；若 $E$ 有无穷多个点，则 $\mathcal H^0(E)=+\infty$。另对 $F=\{0,1\}\subset\mathbb R$，求每个 $\delta>0$ 的 $\mathcal H_\delta^0(F)$。

解答 #h-6e6023f15b9ffedc（对应 @h-4a486f64e2a4e570）：**练习 1.1 题解。** 按定义 1.1，$s=0$ 时总费用就是所用盖片的块数。有限集 $E$ 有 $m$ 个点时，用各个单点覆盖，对每个 $\delta>0$ 都给出上界 $m$。

若 $m\ge2$，设 $r$ 为 $E$ 中不同两点之间的最小距离。这个最小值取自有限个正数，因而 $r>0$。当 $0<\delta<r$ 时，一块盖片至多含有 $E$ 中的一个点，所以至少要 $m$ 块。于是小尺度下 $\mathcal H_\delta^0(E)=m$，由定义 1.2 得 $\mathcal H^0(E)=m$。若 $m=1$，每个覆盖至少一块，且一块就够；若 $m=0$，使用空覆盖即可。

若 $E$ 无限，对每个正整数 $k$ 都可从中取出一个恰有 $k$ 个点的子集。由有限集的计算和命题 1.3 的单调性，$\mathcal H^0(E)\ge k$，所以 $\mathcal H^0(E)=+\infty$。

对 $F=\{0,1\}$，若 $0<\delta<1$，一块不能盖住两点，故费用为 $2$。若 $\delta\ge1$，$F$ 自身可作一块盖片，且非空集不能用零块盖住，故费用为 $1$。等号 $\delta=1$ 属于后一种情形。
