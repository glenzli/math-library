# 第二章　外测度与 Carathéodory 可测集

一般的覆盖函数由覆盖代价的下确界定义，未必满足可加性。例如在三点集上，允许以代价一覆盖任一非空真子集，以代价二覆盖全集。两个单点集的覆盖代价均为一，而它们的并集代价仍为一。相反，把全集分为一个单点集与一个两点集时，代价的和恰等于全集的代价。对于同一集合划分，可加性是否成立取决于所考察的集合。本章引入外测度与 Carathéodory 可测性，并证明外测度在可测集族上的限制为测度。

## 2.1　外测度的定义与基本性质

以覆盖代价的下确界度量集合时，包含关系对应代价的单调性；分别覆盖可列多个集合再合并，得到并集代价的上界。外测度以单调性与可列次可加性为基本公理，不要求不交集合的可加性。

**定义 2.1（外测度）。** 设 $X$ 是任意集合，$\mathcal P(X)$ 是它的幂集，即全体子集所成的集合。映射 $\mu^*:\mathcal P(X)\to[0,+\infty]$ 称为 $X$ 上的**外测度**，如果满足：

1. **空集为零：** $\mu^*(\varnothing)=0$。
2. **单调性：** 对任意 $A\subseteq B\subseteq X$，有 $\mu^*(A)\le\mu^*(B)$。
3. **可列次可加性：** 对任意一列 $A_1,A_2,\ldots\subseteq X$，有

   $$
   \mu^*\left(\bigcup_{n=1}^{\infty}A_n\right)
   \le \sum_{n=1}^{\infty}\mu^*(A_n).
   $$

这里不要求各 $A_n$ 两两不交。有限个集合也适用这个不等式，只要在序列末尾补上空集。所有的和都是非负扩展实数的和：有限和中有一项为 $+\infty$，和就是 $+\infty$；无穷和定义为部分和的上确界，可以是 $+\infty$。外测度从一开始就对每个子集都有定义，但这并不意味着它已经是幂集上的测度。

**例题 2.2（三点集上的覆盖外测度）。** 设 $X=\{a,b,c\}$。计算导入所定义的覆盖代价，证明由此所得函数 $\omega^*$ 为外测度，但不是 $\mathcal P(X)$ 上的测度。

**解。** 空集的覆盖代价为零。非空真子集可由一个代价为一的集合覆盖，且非空集合的覆盖代价至少为一。覆盖全集则需要一个代价为二的全集或至少两个代价为一的非空真子集。因此
$$
\omega^*(A)=
\begin{cases}
0,& A=\varnothing,\\
1,& \varnothing\ne A\subsetneq X,\\
2,& A=X.
\end{cases}
$$
空集值为零。由三种情形的取值可直接验证单调性。再设 $U=\bigcup_{n\ge 1}A_n$。若 $U$ 为空，次可加不等式左端为零；若 $U$ 为非空真子集，至少有一个 $A_n$ 非空，右端至少为一；若 $U=X$，则或有 $A_n=X$，或至少有两个 $A_n$ 非空，故右端至少为二。由定义 2.1，$\omega^*$ 为外测度。

但是 $\{a\}$ 和 $\{b\}$ 不交，各自的值为一，并起来的值仍为一。前章的测度对两两不交的可列族要求可加，补上空集便得到两个不交集合也必须可加。因此 $\omega^*$ 不是 $\mathcal P(X)$ 上的测度。

## 2.2　Carathéodory 可测性判据

给定候选集合 $E$ 与任意测试集 $T$，$E$ 将 $T$ 分解为交集和相对补集。由次可加性，两部分外测度的和不小于 $T$ 的外测度。Carathéodory 可测性要求对所有测试集均成立反向不等式，即外测度满足该分解的可加性。

**定义 2.3（Carathéodory 可测性）。** 设 $\mu^*$ 是集合 $X$ 上的外测度。若 $E\subseteq X$ 对每个 $T\subseteq X$ 都满足
$$
\mu^*(T)=\mu^*(T\cap E)+\mu^*(T\setminus E),
\tag{2.1}
$$
就称 $E$ 是 **$\mu^*$ 可测集**，也称 Carathéodory 可测集。记所有这样的集合所成的族为 $\mathcal M_{\mu^*}$。这里的测试集 $T$ 从整个幂集中选，不要求它已经可测。

**命题 2.4（只需检验有限总量）。** 设 $\mu^*$ 是集合 $X$ 上的外测度，$E\subseteq X$。则 $E\in\mathcal M_{\mu^*}$，当且仅当对每个满足 $\mu^*(T)<+\infty$ 的 $T\subseteq X$，都有
$$
\mu^*(T\cap E)+\mu^*(T\setminus E)\le\mu^*(T).
$$

**证明。** 若 $E$ 可测，定义 2.3 给出所需的不等式。反过来，由定义 2.1 的次可加性，对任意 $T\subseteq X$ 都有
$$
\mu^*(T)\le\mu^*(T\cap E)+\mu^*(T\setminus E).
$$
如果 $\mu^*(T)=+\infty$，这条不等式迫使右端也是 $+\infty$，所以式 (2.1) 自动成立。如果 $\mu^*(T)<+\infty$，题设给出反向不等式，两边也就相等。因此 $E$ 可测。

这里的“有限”指测试集的外测度有限，不是指它只含有限多个点，也不要求整空间有有限外测度。尤其不能把式 (2.1) 一概改写为用总量减去一片的外测度：这两个量可能同时为 $+\infty$。

**例题 2.5（整空间检验的局限）。** 对例题 2.2 的三点空间及外测度 $\omega^*$，求 $\mathcal M_{\omega^*}$，并判断是否有不可测集通过了 $T=X$ 的检验。

**解。** $\varnothing$ 和 $X$ 满足定义 2.3，因为相应分解的两部分为 $\varnothing$ 和 $T$。若 $E$ 为非空真子集，取 $x\in E$、$y\in X\setminus E$，并令测试集 $T=\{x,y\}$。测试集的外测度为一，而其两部分外测度之和为二。因此 $E$ 不可测，$\mathcal M_{\omega^*}=\{\varnothing,X\}$。然而对每个这样的 $E$，当 $T=X$ 时均有 $2=1+1$。即使全集外测度有限，仅检验全集上的等式也不足以判定可测性。

零外测度集及其任意子集满足可测性判据。这一事实是所得测度完备性的基础。

**命题 2.6（零外测度集合的子集）。** 设 $\mu^*$ 是集合 $X$ 上的外测度，$N\subseteq X$ 且 $\mu^*(N)=0$。则每个 $B\subseteq N$ 都满足 $\mu^*(B)=0$，并且 $B\in\mathcal M_{\mu^*}$。

**证明。** 由定义 2.1 的单调性，$\mu^*(B)=0$。任取 $T\subseteq X$，因为 $T\cap B\subseteq B$，也有 $\mu^*(T\cap B)=0$。由次可加性和单调性，
$$
\mu^*(T)
\le \mu^*(T\cap B)+\mu^*(T\setminus B)
=\mu^*(T\setminus B)\le\mu^*(T).
$$
所以 $B$ 满足定义 2.3。取 $B=N$，也得到 $N$ 本身可测。

## 2.3　有限集合运算与可加分解

为建立可测集族的封闭性，可依次用两个集合分解测试集。第二次分解只作用于第一次的相对补集，从而避免交集部分的重复计量。

**命题 2.7（有限集合运算的封闭性）。** 设 $\mu^*$ 是集合 $X$ 上的外测度。$\mathcal M_{\mu^*}$ 含有 $\varnothing$ 和 $X$，并且对在 $X$ 中取补、有限并、有限交和集合差封闭。

**证明。** 对 $\varnothing$ 或 $X$，任意测试集 $T\subseteq X$ 的两部分为 $T$ 和空集，故式 (2.1) 成立。将 $E$ 替换为 $X\setminus E$ 仅交换式 (2.1) 右端两项，所以补集可测。

任取 $A,B\in\mathcal M_{\mu^*}$ 和 $T\subseteq X$。先按 $A$ 分解 $T$，再按 $B$ 分解 $T\setminus A$。第二次分解仍适用定义 2.3，因为测试集不必可测。两次应用判据得
$$
\begin{aligned}
\mu^*(T)
&=\mu^*(T\cap A)+\mu^*((T\setminus A)\cap B)
  +\mu^*(T\setminus(A\cup B))\\
&\ge \mu^*(T\cap(A\cup B))+\mu^*(T\setminus(A\cup B)).
\end{aligned}
$$
不等式用到定义 2.1 的次可加性：前两项对应的集合并起来，正是 $T\cap(A\cup B)$。由命题 2.4，$A\cup B$ 可测。反复使用这一步得到有限并封闭。再用德摩根律得到有限交封闭，用 $A\setminus B=A\cap(X\setminus B)$ 得到集合差封闭。空并是 $\varnothing$，空交是 $X$，也都在这族里。

若可测集两两不交，依次使用可测性判据时，每一项均可保留原交集，得到有限和与剩余项的分解公式。

**引理 2.8（两两不交时的有限分解）。** 设 $\mu^*$ 是集合 $X$ 上的外测度，$n\ge 1$ 是整数，$E_1,\ldots,E_n\in\mathcal M_{\mu^*}$ 两两不交。记 $U_n=\bigcup_{k=1}^n E_k$，则对每个 $T\subseteq X$，
$$
\mu^*(T)=\sum_{k=1}^n\mu^*(T\cap E_k)+\mu^*(T\setminus U_n).
\tag{2.2}
$$

**证明。** 当 $n=1$ 时，这就是定义 2.3 的等式。假设已有前 $n$ 个集合的分解，再加入一个与它们都不交的可测集 $E_{n+1}$。用 $E_{n+1}$ 切 $T\setminus U_n$。由于 $E_{n+1}\cap U_n=\varnothing$，切下的是 $T\cap E_{n+1}$，余下的是 $T\setminus U_{n+1}$。由定义 2.3，
$$
\mu^*(T\setminus U_n)
=\mu^*(T\cap E_{n+1})+\mu^*(T\setminus U_{n+1}).
$$
把这个等式代入式 (2.2) 的最后一项，就得到 $n+1$ 时的分解。若 $\mu^*(T)$ 有限，各片的外测度都有限；若 $\mu^*(T)=+\infty$，推导仍成立，因为只用相等的量替换，没有从两边减去任何一项。

## 2.4　可列并与测度

由有限可加分解证明可列并封闭时，无需假定剩余集列的外测度具有连续性。只须利用每个有限分解的剩余集包含全部集合之并的相对补集。

**定理 2.9（Carathéodory）。** 设 $\mu^*:\mathcal P(X)\to[0,+\infty]$ 是集合 $X$ 上的外测度，令 $\mathcal M=\mathcal M_{\mu^*}$ 为定义 2.3 的可测集族。则 $\mathcal M$ 是 $X$ 上的 $\sigma$ 代数，限制 $\mu:\mathcal M\to[0,+\infty]$，$\mu(E)=\mu^*(E)$，是 $\mathcal M$ 上的测度。若 $N\in\mathcal M$ 且 $\mu(N)=0$，则每个 $B\subseteq N$ 都属于 $\mathcal M$，且 $\mu(B)=0$。

**证明。** 按前章 $\sigma$ 代数的定义，需要验证 $\mathcal M$ 含有 $X$，并对补集和可列并封闭。命题 2.7 已经给出前两项。

先设 $E_1,E_2,\ldots\in\mathcal M$ 两两不交，令 $U_n=\bigcup_{k=1}^n E_k$，$U=\bigcup_{k=1}^\infty E_k$。任取满足 $\mu^*(T)<+\infty$ 的 $T\subseteq X$，记 $c=\mu^*(T\setminus U)$。由于 $T\setminus U\subseteq T\setminus U_n$，引理 2.8 和单调性给出
$$
\mu^*(T)\ge\sum_{k=1}^n\mu^*(T\cap E_k)+c
\qquad(n\ge 1).
$$
部分和递增，并以有限实数 $\mu^*(T)$ 为上界；$c$ 也由单调性知是有限的。因此可以在实数中取极限。又因为 $T\cap U=\bigcup_{k=1}^\infty(T\cap E_k)$，由定义 2.1 的次可加性得到
$$
\mu^*(T)\ge\sum_{k=1}^\infty\mu^*(T\cap E_k)+c
\ge\mu^*(T\cap U)+\mu^*(T\setminus U).
$$
这正是命题 2.4 要求的有限总量检验，故 $U\in\mathcal M$。

现在任取一列 $A_1,A_2,\ldots\in\mathcal M$，不要求两两不交。从每一项中删掉前面已经出现过的点，令
$$
D_1=A_1,\qquad D_n=A_n\setminus\bigcup_{k=1}^{n-1}A_k\quad(n\ge 2).
$$
由命题 2.7，每个 $D_n$ 都可测。若 $i<j$，则 $D_i\subseteq A_i$，而 $D_j$ 不含 $A_i$ 中的点，所以它们两两不交。原并集中的每个点在它第一次出现的那一项中被保留，因此 $\bigcup_n D_n=\bigcup_n A_n$。由刚证出的不交可列并封闭性，$\bigcup_n A_n\in\mathcal M$。于是 $\mathcal M$ 是 $\sigma$ 代数。

最后验证可列可加性。仍取两两不交的 $E_k\in\mathcal M$，令 $U=\bigcup_{k=1}^{\infty}E_k$。这次在引理 2.8 中取 $T=U$，不限定 $\mu^*(U)$ 是否有限。剩余项非负，且 $U\cap E_k=E_k$，故对每个 $n\ge 1$，
$$
\mu^*(U)\ge\sum_{k=1}^n\mu^*(E_k).
$$
对部分和取上确界，再用定义 2.1 的次可加性得到反向不等式，便有 $\mu^*(U)=\sum_{k=1}^\infty\mu^*(E_k)$。若 $\mu^*(U)=+\infty$，次可加性同样迫使右端为 $+\infty$。加上 $\mu(\varnothing)=0$，这就满足前章的测度定义：在一个 $\sigma$ 代数上，空集为零，对两两不交的可列族可加。若 $\mu(N)=0$，则 $\mu^*(N)=0$，命题 2.6 保证 $N$ 的每个子集都进入 $\mu$ 的定义域，且测度为零。

## 2.5　Lebesgue 外测度的构造

下面由开区间的可列覆盖构造长度外测度。首先须证明其满足外测度公理，并且所得区间的外测度等于通常长度。

**定义 2.10（长度外测度）。** 对任意 $A\subseteq\mathbb R$，令
$$
\lambda^*(A)=\inf\left\{\sum_j(b_j-a_j): A\subseteq\bigcup_j(a_j,b_j),
        \ -\infty<a_j<b_j<\infty\right\}.
\tag{2.3}
$$
覆盖可以有限、可数或为空。空覆盖的长度和为零，适用于空集。可数个有界开区间可以覆盖整条实线，所以每个集合都有可用的覆盖，最小费用的下确界允许为 $+\infty$。

**命题 2.11（外测度与区间的长度）。** $\lambda^*$ 是 $\mathbb R$ 上的外测度。对每个非空有界区间 $I$，有 $\lambda^*(I)=\sup I-\inf I$。单点的外测度为零，无界区间的外测度为 $+\infty$。

**证明。** 空集值为零，单调性来自覆盖条件。若 $\sum_n\lambda^*(A_n)$ 有限，则给 $A_n$ 选费用小于 $\lambda^*(A_n)+\varepsilon 2^{-n}$ 的开区间覆盖。合并得到可数覆盖，费用小于或等于 $\sum_n\lambda^*(A_n)+\varepsilon$。令 $\varepsilon\downarrow0$ 得到次可加性。若右侧为无穷，该不等式成立。

对闭区间 $[a,b]$（$a\le b$），用 $(a-\delta,b+\delta)$ 覆盖并令 $\delta\downarrow0$，给出 $\lambda^*([a,b])\le b-a$。反过来，任意一组开区间覆盖 $[a,b]$ 都有有限子覆盖。可从实数完备性直接看出这一点。令 $s$ 为所有使 $[a,t]$ 已有有限子覆盖的 $t\in[a,b]$ 的上确界，$t=a$ 已满足条件。选一片覆盖 $s$ 的开区间。由上确界性质，可在这片区间内选一个 $t\le s$，使 $[a,t]$ 已有有限子覆盖。把这片开区间加入有限子覆盖，若 $s<b$，便能将覆盖延伸到 $s$ 右侧的一段，与上确界矛盾。因此 $s=b$，加入覆盖 $s$ 的开区间后便覆盖了 $[a,b]$。

把 $a,b$ 以及落在 $(a,b)$ 中的有限子覆盖端点按大小排列。相邻端点之间的每个开段完全落在某个覆盖区间里，因为其中点被覆盖，而且段内没有覆盖区间的端点。给每个小段任选这样一个覆盖区间。分给同一个区间的开段互不相交，其长度和至多是该区间的长度。全体小段的长度和恰为 $b-a$，故有限子覆盖的总费用至少是 $b-a$。原覆盖也至少付这么多。若 $a=b$，零下界直接成立。一般有界区间夹在其两端点之间的闭区间与内部逐渐拉长的闭区间之间，两边长度可以任意接近，故同样给出区间长。无界区间包含任意长的有界闭区间，因而外测度无穷。

## 2.6　Lebesgue 测度与平移不变性

构造长度外测度后，须验证区间可测。对给定分点 $c$，可将覆盖区间分为两部分，并对可能出现的闭端点作任意小的开覆盖扩张。

**定理 2.12（Lebesgue 测度的定义域与平移）。** 令 $\mathcal L$ 为 $\lambda^*$ 的 Carathéodory 可测集族，令 $\lambda=\lambda^*|_{\mathcal L}$。那么 $\mathcal L$ 包含实线的 Borel $\sigma$ 代数 $\mathcal B(\mathbb R)$，即由开集生成的 $\sigma$ 代数。$\lambda$ 是完备且 $\sigma$ 有限的测度，后者指实线能由可数个有限测度的可测集覆盖。区间测度等于长度。对每个实数 $h$ 和任意 $A\subseteq\mathbb R$，有 $\lambda^*(A+h)=\lambda^*(A)$，其中 $A+h=\{x+h:x\in A\}$。若 $A\in\mathcal L$，则 $A+h\in\mathcal L$ 且 $\lambda(A+h)=\lambda(A)$。

**证明。** 固定 $H=(-\infty,c]$。对满足 $\lambda^*(T)<\infty$ 的任意 $T\subseteq\mathbb R$，选一组覆盖 $T$ 的开区间 $I_j=(a_j,b_j)$，总长小于 $\lambda^*(T)+\varepsilon$。若 $c$ 不在 $I_j$ 内，$I_j$ 原样交给相应一侧。若 $a_j<c<b_j$，则用 $(a_j,c+\varepsilon2^{-j})$ 覆盖左片 $(a_j,c]$，用 $(c,b_j)$ 覆盖右片。两份盖片分别覆盖 $T\cap H$ 与 $T\setminus H$，总长至多多出 $\varepsilon$。因此
$$
\lambda^*(T\cap H)+\lambda^*(T\setminus H)\le\lambda^*(T)+2\varepsilon.
$$
令 $\varepsilon\downarrow0$，由命题 2.4 知 $H\in\mathcal L$。取补得 $(c,\infty)$，用 $(-\infty,c)=\bigcup_n(-\infty,c-1/n]$ 得到另一方向的开半直线，两类开半直线取交即得开区间。每个开集也都是它所包含的有理端点开区间的并，故 $\mathcal L$ 包含全部 Borel 集。定理 2.9 给出完备性与测度公理，命题 2.11 给出区间长度。有限测度的 $[-m,m]$ 随 $m$ 覆盖整条实线，故 $\lambda$ 为 $\sigma$ 有限。

把 $A$ 的任一开区间覆盖平移 $h$，得到 $A+h$ 的等费用覆盖。因此 $\lambda^*(A+h)\le\lambda^*(A)$，用 $-h$ 反向平移给等号。若 $A\in\mathcal L$，对测试集 $T-h$ 用 Carathéodory 等式，把两片分别平移回去，正是 $T\cap(A+h)$ 和 $T\setminus(A+h)$ 的等式。因此 $A+h$ 可测，限制后保留外测度的平移等式。

## 2.7　正则性与 Borel 测度的完备化

开区间覆盖的并为开集，这给出外测度的开集逼近。利用有限闭区间内的相对补集可进一步得到可测集的紧集内逼近。

**定理 2.13（正则逼近与 Borel 完备化）。** 对任意 $A\subseteq\mathbb R$，外测度等于包含 $A$ 的开集的测度下确界。对每个 $E\in\mathcal L$，有
$$
\lambda(E)=\sup\{\lambda(K):K\subseteq E,\ K\text{ 紧}\}.
$$
而且 $\mathcal L$ 正好是 Borel 测度 $\lambda|_{\mathcal B(\mathbb R)}$ 的完备化。

**证明。** 设 $\lambda^*(A)$ 有限。从一个总长小于 $\lambda^*(A)+\varepsilon$ 的开区间覆盖得到开并集 $U\supseteq A$，由次可加性有 $\lambda(U)\le\lambda^*(A)+\varepsilon$。由单调性，每个可用的开集测度都不小于 $\lambda^*(A)$。当 $\lambda^*(A)=\infty$ 时，包含它的开集也全有无穷测度，所以公式仍成立。

若 $E$ 可测且 $\lambda(E)<\infty$，取闭区间 $P=[-m,m]$，使 $\lambda(E\setminus P)<\varepsilon/2$，这由从下连续性得到。取开集 $U\supseteq P\setminus E$，使 $\lambda(U)<\lambda(P\setminus E)+\varepsilon/2$。令 $K=P\setminus U$，它是紧子集且 $K\subseteq E$。$P\cap U$ 是 $P\setminus E$ 与 $P\cap E\cap U$ 的不交并，所以
$$
\lambda((E\cap P)\setminus K)\le\lambda(U)-\lambda(P\setminus E)<\varepsilon/2.
$$
合并两段误差得 $\lambda(E\setminus K)<\varepsilon$，证明有限测度情形。若 $\lambda(E)=\infty$，对每个 $E\cap[-m,m]$ 使用已证有限情形，得到测度任意大的紧子集。

再取 $E\in\mathcal L$ 且 $\lambda(E)<\infty$，选开集 $U_j\supseteq E$ 使 $\lambda(U_j)<\lambda(E)+1/j$。$G=\bigcap_j U_j$ 是包含 $E$ 的 Borel 集，它的测度等于 $\lambda(E)$，故 $G\setminus E$ 是零测集。一般的 $E$ 先切成 $E\cap[-m,m]$，对这些有限测度集逐个取这样的 Borel 外壳，再作并，得到 Borel 集 $G\supseteq E$，且 $G\setminus E$ 是零测集。这时对 $G\setminus E$ 再用外侧开集逼近，取开集交把它包在 Borel 零测集 $N$ 内。于是 $G\setminus N\subseteq E\subseteq G$ 且两侧只差一份 Borel 零测集的子集。这说明 $E$ 属于 Borel 测度的完备化。反过来，$\mathcal L$ 完备且包含 Borel 集，所以加入 Borel 零测集的任意子集再生成 $\sigma$ 代数，也仍在 $\mathcal L$ 中。

**例题 2.14（稠密集及其闭包的测度）。** 设 $D=\mathbb Q\cap[0,1]$，比较 $D$、其闭包以及 $[0,1]\setminus D$ 的长度。

**解。** $D$ 是可列个单点的并，故 Borel 可测且 $\lambda(D)=0$。由有理数的稠密性，$\overline D=[0,1]$ 的长度为一。将区间按 $D$ 与其相对补集分解，由测度可加性得 $\lambda([0,1]\setminus D)=1$。还可将 $D$ 中第 $j$ 个点置于长为 $\varepsilon2^{-j}$ 的开区间中，所得开集的测度至多为 $\varepsilon$，它与 $[0,1]$ 的交仍在 $[0,1]$ 中稠密。因此稠密性不决定 Lebesgue 测度。

**反例 2.15（不能把长度测度扩到实线的所有子集并保持平移）。** 在 $[0,1)$ 上按 $x-y\in\mathbb Q$ 分等价类，用选择公理从每类取一个代表，得到 $V\subseteq[0,1)$。对所有 $q\in\mathbb Q\cap[-1,1]$，$V+q$ 两两不交。若 $v+q=w+r$，则 $v,w$ 在同一等价类，只能 $v=w$，进而 $q=r$。每点与其代表之差都在 $\mathbb Q\cap[-1,1]$，所以这些平移的并包含 $[0,1)$，而且落在 $[-1,2]$ 内。若 $V$ 可测，所有平移都具有同一有限测度 $\lambda(V)$。当它为零时，并集不可能覆盖长度为一的区间。当它为正时，并集的测度是无穷，不能落在长度为三的区间内。因此 $V\notin\mathcal L$。同一个反证也排除了对全体实数子集作这种平移不变的可列可加扩张。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 设 $\lambda:\mathcal P(X)\to[0,+\infty]$ 是幂集上的测度，即它在空集上取零，并且对两两不交的可列族可加。证明 $\lambda$ 是外测度，且 $\mathcal M_\lambda=\mathcal P(X)$。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 设 $\mu^*$ 是集合 $X$ 上的外测度，$A,B\subseteq X$，记 $A\triangle B=(A\setminus B)\cup(B\setminus A)$。若 $\mu^*(A\triangle B)=0$，证明 $\mu^*(A)=\mu^*(B)$，并且 $A$ 可测当且仅当 $B$ 可测。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 设 $\mu^*$ 是集合 $X$ 上的外测度，$A_n\subseteq X$ 不必可测，且 $\sum_{n=1}^{\infty}\mu^*(A_n)<+\infty$。证明属于无穷多个 $A_n$ 的点所成的集合可测，且外测度为零。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 在 $X=\{1,2,\ldots\}$ 上令 $P_k=\{2k-1,2k\}$，其中 $k\ge 1$。对 $A\subseteq X$，令 $\rho^*(A)$ 为与 $A$ 相交的 $P_k$ 的个数，无穷多个时取 $+\infty$。证明 $\rho^*$ 是外测度，且 $E\subseteq X$ 可测当且仅当 $E$ 是若干整对 $P_k$ 的并，允许空并。对 $E=\{1\}$，分别写出取 $T=X$ 和 $T=P_1$ 时式 (2.1) 两边的值。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 设 $\mu^*$ 是集合 $X$ 上的外测度，$A\subseteq X$。证明：$A$ 可测，当且仅当对每个实数 $\varepsilon>0$，都存在可测集 $M$，使 $A\subseteq M$ 且 $\mu^*(M\setminus A)<\varepsilon$。不对 $\mu^*(A)$ 或 $\mu^*(X)$ 作有限性假设。若把这个不等式改成 $\mu^*(M)\le\mu^*(A)+\varepsilon$，结论是否仍成立？

</div>

<div data-mb-exercise="ch02-ex06">

**练习 2.6。** 给定 $r,h\in\mathbb R$ 且 $r\ne0$，令 $T(x)=rx+h$。证明任意 $A\subseteq\mathbb R$ 满足 $\lambda^*(T(A))=|r|\lambda^*(A)$，并证明 $A$ Lebesgue 可测当且仅当 $T(A)$ Lebesgue 可测。再求 $r=0$ 时任意像集的外测度。

</div>

<div data-mb-exercise="ch02-ex07">

**练习 2.7。** 给定 $0<\varepsilon<1$。在 $[0,1]$ 中构造一个紧集 $K$，要求它不含任何有理数、不含任何正长度的区间，且 $\lambda(K)>1-\varepsilon$。

</div>

<div data-mb-exercise="ch02-ex08">

**练习 2.8。** 设 $\nu$ 是 $\mathbb R$ 上的 Borel 测度，对每个有界开区间 $I$ 都有 $\nu(I)=\lambda(I)$。证明 $\nu=\lambda|_{\mathcal B(\mathbb R)}$。可先用开区间覆盖得到一个方向的不等式，再在有限长度的区间内取相对补集。

</div>
