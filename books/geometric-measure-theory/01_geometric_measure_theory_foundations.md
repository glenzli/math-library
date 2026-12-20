# 第一章　覆盖尺度与 Hausdorff 测度

把从 $0$ 到 $1$ 的线段分成十小段，每段长十分之一，十段的长度加起来仍是 $1$。如果不用等长的小段，改用长短不一、可以重叠的段，甚至准许用无穷多个集合来盖住它，按每块跨过的距离计费，总费用能低于 $1$ 吗？再把要盖的对象换成这条线段上的有理点。只要在里面截取一段正长度的小区间，就能找到有理点；只盖这些点，是否也得付出同样的代价？一个集合处处能碰到，和它占去多大地方，并不是同一回事。要把两者分开，我们给覆盖定一条计费规则，并用同一个尺度限制每一块盖片的大小。

## 1.1 用直径给覆盖计费

《测度与积分》定义 2.1 给出外测度的公理。本章不从现成的测度出发，而用限制直径的覆盖逐步构造外测度，比较同一集合在不同幂次下的费用。
在 $\mathbb R^n$ 中，即使一块盖片没有整齐的形状，也能问它里面的两点最远能相隔多远。这里用上确界，而不用最大值，因为盖片未必包含实现这段距离的点。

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

这样的覆盖总能找到。例如，边长为 $\delta/\sqrt n$ 的网格闭立方体组成 $\mathbb R^n$ 的一个可数覆盖，每块的直径为 $\delta$。有覆盖并不意味着总费用一定有限。对于 $s=1$，我们直接以直径计费，不另乘常数；这就是本章的一维归一化。在数轴上，用一段长度为 $d$ 的区间作盖片，费用就是 $d$。

## 1.2 收紧尺度得到外测度

尺度越小，可选的覆盖越少。若 $0<\delta'\le\delta$，任何 $\delta'$ 覆盖也是 $\delta$ 覆盖，因此 $\mathcal H_{\delta'}^s(E)\ge\mathcal H_\delta^s(E)$。所以不必挑定某个尺度，可以看费用在尺度趋于零时升到多少。

**定义 1.2（Hausdorff 外测度）。** 对任意正整数 $n$、集合 $E\subset\mathbb R^n$ 和实数 $s\ge0$，定义
$$
\mathcal H^s(E)=\lim_{\delta\downarrow0}\mathcal H_\delta^s(E)
=\sup_{\delta>0}\mathcal H_\delta^s(E).
$$
上述尺度单调性保证极限存在，允许取值 $+\infty$。

**命题 1.3（外测度性质）。** 对任意正整数 $n$、实数 $s\ge0$ 和 $\delta>0$，$\mathcal H_\delta^s$ 和 $\mathcal H^s$ 都是 $\mathbb R^n$ 上的外测度。也就是说，其中任一个函数 $M$ 都在空集上取 $0$，在 $E\subset F\subset\mathbb R^n$ 时满足 $M(E)\le M(F)$，并且对任意一列 $E_j\subset\mathbb R^n$ 满足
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

外测度给每个子集赋值，但可列次可加性不是可列可加性。本章不证明一般的 Hausdorff 可测性，例如不证明 Borel 集关于 $\mathcal H^s$ 的可测性。下面算区间的值，也不需要先判定区间可测。

**例题 1.4（用很小的费用覆盖可数集）。** 设 $n$ 为正整数，$E\subset\mathbb R^n$ 至多可数。证明对每个 $s>0$ 和 $\delta>0$，$\mathcal H_\delta^s(E)=\mathcal H^s(E)=0$。对于 $D=\mathbb Q\cap[0,1]$，进一步证明：任给 $\varepsilon>0$，即使用正长度的开区间作盖片，也能得到一个总费用不超过 $\varepsilon$ 的 $\delta$ 覆盖。

**解。** 先把 $E$ 中每个点各用一个单点集盖住。每块的直径都是 $0$，故在 $s>0$ 时总费用是 $0$。由定义 1.1 和定义 1.2，两个外测度值都是 $0$。

对于 $D$，利用有理数的可数性，将它列为 $q_1,q_2,\ldots$。在 $q_j$ 两侧取开区间
$$
U_j=(q_j-d_j/2,\ q_j+d_j/2),\qquad
d_j=\min\{\delta,(\varepsilon 2^{-j})^{1/s}\}.
$$
这个区间包含 $q_j$，直径为正且不超过 $\delta$。这些区间盖住 $D$，而
$$
\sum_{j=1}^{\infty}w_s(U_j)=\sum_{j=1}^{\infty}d_j^s
\le\varepsilon\sum_{j=1}^{\infty}2^{-j}=\varepsilon.
$$
有理数在任意两个不同的实数之间都存在，所以 $D$ 的闭包是 $[0,1]$。不过，盖住一列稠密的点并不等于盖住它的闭包。下一节的下界将说明这一区别值多少费用。

## 1.3 区间的最低费用

用等长小段覆盖一个区间，很容易给出费用的上界。难的是下界：盖片可以是任意集合，还可以有无穷多块。闭区间的紧致性可以帮我们把问题化为有限计算，但不能直接用在任意覆盖上。

**反例 1.5（闭覆盖未必能缩成有限覆盖）。** 闭集 $\{0\}$ 与 $[1/m,1]$（$m=1,2,\ldots$）合在一起覆盖 $[0,1]$，因为对每个 $x\in(0,1]$，总可取 $m$ 使 $1/m\le x$。若只选有限个 $[1/m,1]$，其中最小的左端点仍为正，于是比它更小的正数都没有被盖住；只选 $\{0\}$ 更不够。因此这个覆盖没有有限子覆盖。

正确的做法是先把盖片稍稍张开。这里调用实分析中的 Heine–Borel 定理：数轴上的闭有界区间，任何由开区间组成的覆盖都有有限子覆盖。张开时多出的长度，可以控制在任意小的总量之内。

**引理 1.6（覆盖闭区间的直径下界）。** 设 $a,b\in\mathbb R$ 且 $a\le b$。若有限或可数个非空有界集合 $U_i\subset\mathbb R$ 覆盖 $[a,b]$，则
$$
b-a\le \sum_i\operatorname{diam}U_i.
$$

**证明。** 只需考虑 $a<b$ 且右端有限的情形。记 $\alpha_i=\inf U_i$、$\beta_i=\sup U_i$。任意两点的距离不超过 $\beta_i-\alpha_i$，而 $U_i$ 中的点可以分别任意接近 $\alpha_i$ 和 $\beta_i$，所以 $\operatorname{diam}U_i=\beta_i-\alpha_i$。给定 $\varepsilon>0$，用开区间
$$
J_i=(\alpha_i-\varepsilon 2^{-i-1},\ \beta_i+\varepsilon 2^{-i-1})
$$
包住 $U_i$。$J_i$ 的长度为 $\operatorname{diam}U_i+\varepsilon 2^{-i}$。由上面所述的 Heine–Borel 定理，可从这些 $J_i$ 中取出有限个，仍盖住 $[a,b]$。

怎样用这个有限覆盖估计长度？从 $x_0=a$ 出发。只要 $x_k<b$，就在有限子覆盖中选一个包含 $x_k$ 的开区间，把它的右端点记为 $x_{k+1}$。因为包含的是内点，$x_{k+1}>x_k$，所以每一步选到的都不是先前用过的区间。有限步后必有 $x_N\ge b$；否则当前点仍在 $[a,b]$ 中，还能选到一个新的区间。每一步走过的距离不超过所选区间的长度，于是
$$
b-a\le x_N-a\le
\sum_i\bigl(\operatorname{diam}U_i+\varepsilon 2^{-i}\bigr)
\le\sum_i\operatorname{diam}U_i+\varepsilon.
$$
令 $\varepsilon\downarrow0$，便得到下界。

**命题 1.7（区间的一维外测度）。** 设 $I\subset\mathbb R$ 是区间，即只要含有两点，就含有两点之间的全部实数。允许 $I$ 为空集、单点或无界区间。记 $\ell(I)$ 为其长度：有界非空时为 $\sup I-\inf I$，空集时为 $0$，无界时为 $+\infty$。那么对每个 $\delta>0$，
$$
\mathcal H_\delta^1(I)=\mathcal H^1(I)=\ell(I).
$$

**证明。** 固定 $\delta>0$。空集用空族覆盖，单点用自身覆盖，费用都是 $0$。若 $I$ 有界且含有两个不同的点，记 $a=\inf I$、$b=\sup I$、$L=b-a>0$。取正整数 $m$ 使 $L/m\le\delta$，把 $[a,b]$ 等分为 $m$ 个闭段。这些闭段盖住 $I$，总费用为 $m(L/m)=L$，所以 $\mathcal H_\delta^1(I)\le L$。

反过来，$(a,b)\subset I$：每个介于 $a$ 和 $b$ 之间的点，左右各有 $I$ 中的点。于是对任意 $0<\eta<L/2$，覆盖 $I$ 的盖片也盖住 $[a+\eta,b-\eta]$。所有盖片非空且直径有限，引理 1.6 给出总费用至少为 $L-2\eta$。由于 $\eta$ 可任意小，每个覆盖的费用都至少为 $L$，取下确界即得等式。

若 $I$ 无界，则任给 $R>0$，可在 $I$ 中取到相距至少 $R$ 的两点，它们之间的闭区间也在 $I$ 中。由有界情形和命题 1.3 的单调性，$\mathcal H_\delta^1(I)\ge R$。故无界情形的值为 $+\infty$。最后按定义 1.2 取尺度极限，得到 $\mathcal H^1(I)=\ell(I)$。

现在可以直接比较例题 1.4 中的两个集合：$\mathcal H^1(D)=0$，但 $\mathcal H^1(\overline D)=1$。虽然两者的直径都是 $1$，小尺度的覆盖费用却把它们区分开了。

## 1.4 改变幂次，读出维数

把 $[0,1]$ 等分成 $m$ 段，按幂次 $s>0$ 计费，同一份覆盖的费用便是 $m^{1-s}$。当 $s>1$ 时，继续细分会降低这笔费用。当 $s<1$ 时，这种覆盖越来越贵，但这还不能排除别的覆盖更便宜。要判断下确界，得比较同一尺度下的所有覆盖。

**命题 1.8（幂次比较）。** 设 $n$ 为正整数，$E\subset\mathbb R^n$，$0\le s<t$，$\delta>0$。则
$$
\mathcal H_\delta^t(E)\le\delta^{t-s}\mathcal H_\delta^s(E).
$$
特别地，若 $\mathcal H^s(E)<+\infty$，则 $\mathcal H^t(E)=0$。

**证明。** 对定义 1.1 中任一盖片 $U$，若直径 $d>0$，则 $w_t(U)=d^{t-s}w_s(U)\le\delta^{t-s}w_s(U)$，这也包括 $s=0$ 时的 $w_0(U)=1$。若 $d=0$，左端费用为 $0$，同一不等式仍成立。逐块相加，再对同一类 $\delta$ 覆盖取下确界，就得到第一式。若 $\mathcal H^s(E)$ 有限，则由定义 1.2，
$$
0\le\mathcal H_\delta^t(E)\le\delta^{t-s}\mathcal H^s(E).
$$
令 $\delta\downarrow0$，右端趋于 $0$，故 $\mathcal H^t(E)=0$。

**定义 1.9（Hausdorff 维数）。** 对任意正整数 $n$ 和 $E\subset\mathbb R^n$，定义
$$
\dim_{\mathrm H}E=\inf\{s\ge0:\mathcal H^s(E)=0\},
$$
其中 $\inf\varnothing=+\infty$。按此定义，空集的维数是 $0$。由命题 1.8，一旦某个幂次的外测度为零，所有更大幂次的外测度也为零。但这批幂次不一定有最小值，所以定义用的是下确界。

**命题 1.10（区间和可数集的维数）。** 任一含有两个不同点的实区间 $I$ 都满足 $\dim_{\mathrm H}I=1$。具体地，$0\le s<1$ 时 $\mathcal H^s(I)=+\infty$，$s>1$ 时 $\mathcal H^s(I)=0$，而 $\mathcal H^1(I)=\ell(I)$。对任意正整数 $n$，至多可数的 $E\subset\mathbb R^n$ 都满足 $\dim_{\mathrm H}E=0$，特别是空区间和单点区间的维数都是 $0$。

**证明。** 由命题 1.7，$\mathcal H^1(I)>0$。若某个 $0\le s<1$ 满足 $\mathcal H^s(I)<+\infty$，命题 1.8 会推出 $\mathcal H^1(I)=0$，矛盾。对于 $s>1$，若 $I$ 有界，则 $\mathcal H^1(I)<+\infty$，直接由命题 1.8 得 $\mathcal H^s(I)=0$。若 $I$ 无界，把它写成有界区间 $I\cap[-k,k]$（$k=1,2,\ldots$）的并。每一项的一维外测度都有限，包括可能为空或单点的项；所以每一项的 $s$ 维外测度都为零，再用命题 1.3 的可列次可加性得到 $\mathcal H^s(I)=0$。由定义 1.9，区间的维数为 $1$。

至多可数集在每个 $s>0$ 时的外测度都为零（例题 1.4），故维数为 $0$。临界幂次却未必给出零值：例如单点在 $s=0$ 时必须用至少一块盖片，而一块就够，所以 $\mathcal H^0(\{x\})=1$。同样，$[0,1]$ 的维数是 $1$，但它的一维外测度不是零。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1**　设 $n$ 为正整数，$E\subset\mathbb R^n$。证明：若 $E$ 恰有 $m$ 个点（允许 $m=0$），则 $\mathcal H^0(E)=m$；若 $E$ 有无穷多个点，则 $\mathcal H^0(E)=+\infty$。另对 $F=\{0,1\}\subset\mathbb R$，求每个 $\delta>0$ 的 $\mathcal H_\delta^0(F)$。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2**　设 $L>0$、$0<s<1$。证明对每个 $\delta>0$，
$$
L\le\delta^{1-s}\mathcal H_\delta^s([0,L])\le L+\delta,
$$
并求中间一项在 $\delta\downarrow0$ 时的极限。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3**　设 $E,F$ 是 $\mathbb R^n$ 中的两个非空集合，且
$$
d=\inf\{|x-y|:x\in E,\ y\in F\}>0.
$$
证明对每个 $s\ge0$，$\mathcal H^s(E\cup F)=\mathcal H^s(E)+\mathcal H^s(F)$。用这一结论求 $\mathcal H^1([0,1]\cup[2,4])$。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4**　设 $n,m$ 为正整数，$E\subset\mathbb R^n$，映射 $f:E\to\mathbb R^m$ 满足：存在 $C>0$，使任意 $x,y\in E$ 都有 $|f(x)-f(y)|\le C|x-y|$。证明对每个 $s>0$，
$$
\mathcal H^s(f(E))\le C^s\mathcal H^s(E).
$$
再求 $\mathbb R^n$ 中以不同两点 $p,q$ 为端点的闭线段的一维外测度和 Hausdorff 维数。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5**　设 $n$ 为正整数，$E_j\subset\mathbb R^n$（$j=1,2,\ldots$）。证明
$$
\dim_{\mathrm H}\left(\bigcup_{j=1}^{\infty}E_j\right)
=\sup_{j\ge1}\dim_{\mathrm H}E_j.
$$
再不预设可测性，求 $[0,1]\setminus\mathbb Q$ 的一维外测度和 Hausdorff 维数。

</div>
