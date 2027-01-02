# 第五章　单调收敛定理与非负积分的运算

考虑 $(0,1]$ 的可列区间划分 $(1/2,1],(1/4,1/2],\ldots$，在第 $k$ 个区间上赋值 $(3/2)^k$。只在前 $n$ 个区间取相应函数值、其余置零，得到非负简单函数列。其逐点极限处处有限但无统一上界。由非负积分的定义和单调性，各近似函数的积分不超过极限函数的积分；下文证明在逐点非降的条件下，积分的极限恰等于逐点极限的积分。

## 1　单调收敛定理

在测度空间 $(X,\mathcal A,\mu)$ 上，不标出积分区域时，积分取遍 $X$。回顾第四章的定义：若非负可测简单函数 $s$ 在有限可测分划的各格 $E_j$ 上取有限常值 $a_j$，则 $\int s\,d\mu=\sum_j a_j\mu(E_j)$。这里约定 $0\cdot\infty=0$。对可测函数 $h:X\to[0,\infty]$，有
$$
\int h\,d\mu=\sup_{0\le s\le h}\int s\,d\mu,
$$
其中 $s$ 遍历只取有限多个有限值的可测简单函数，$s\le h$ 是逐点不等式。若 $h\le k$，则每个可用于 $h$ 的简单函数也可用于 $k$，所以 $\int h\,d\mu\le\int k\,d\mu$。这就是积分的单调性。

设 $s$ 为不超过极限函数的非负简单函数。即使函数列逐点递增至极限，其各项也未必在某个指标达到 $s$。证明中将简单函数的正值乘以略小于一的常数，并利用相应可测集合列的从下连续性。

**定理 5.1（单调收敛定理）。** 设 $(X,\mathcal A,\mu)$ 是任意测度空间，$f_n:X\to[0,\infty]$ 是可测函数，且对每个 $x\in X$ 和每个 $n\ge1$，都有 $f_n(x)\le f_{n+1}(x)$。令 $f(x)=\lim_n f_n(x)$，允许极限为 $+\infty$。则 $f$ 可测，并且
$$
\lim_{n\to\infty}\int f_n\,d\mu=\int f\,d\mu.
$$
等式在 $[0,\infty]$ 中成立。

**证明。** 对每个实数 $t$，$\{f>t\}=\bigcup_n\{f_n>t\}$，所以由第三章的水平集判据，$f$ 可测。由积分的单调性，$\int f_n\,d\mu$ 非降，其极限 $J$ 满足 $J\le\int f\,d\mu$。

任取非负可测简单函数 $s\le f$ 和常数 $0<c<1$，令
$$
A_n=\{x\in X:f_n(x)\ge cs(x)\}.
$$
在 $s$ 的每个水平集上，$A_n$ 的相对部分由 $f_n$ 的阈值条件确定，故对有限多个水平集取并得到 $A_n$ 可测；又因 $f_n$ 非降，$A_n$ 递增。设 $s$ 的正值为 $a_1,\ldots,a_m$，相应水平集为 $E_j=\{s=a_j\}$。对 $x\in E_j$，有 $f(x)\ge a_j>ca_j$，故充分大指标处 $f_n(x)$ 超过 $ca_j$。因此 $E_j\cap A_n$ 随 $n$ 递增且其并为 $E_j$。由第一章测度的从下连续性，无需有限测度条件即得
$$
\mu(E_j\cap A_n)\ \uparrow\ \mu(E_j).
$$

在 $A_n$ 上有 $cs\le f_n$，在其外 $cs\mathbf{1}_{A_n}=0\le f_n$。用单调性和第四章的简单函数积分公式，得到
$$
\int f_n\,d\mu\ \ge\ \int cs\mathbf{1}_{A_n}\,d\mu
=\sum_{j=1}^m ca_j\mu(E_j\cap A_n).
$$
右边是有限项和。若各项极限有限，可以逐项取极限；若有一项趋于无穷大，整个和也趋于无穷大。没有正值时，和为零。于是 $J\ge c\int s\,d\mu$。若 $\int s\,d\mu$ 有限，让 $c$ 递增到 $1$；若它为无穷大，任一个 $c>0$ 已迫使 $J=\infty$。两种情形都得到 $J\ge\int s\,d\mu$。再对所有这样的 $s$ 取上确界，便有 $J\ge\int f\,d\mu$，从而两者相等。

**例题 5.2（可列分段常值函数的积分）。** 在 $(0,1]$ 上用 Lebesgue 测度 $\lambda$。给定有限实数 $q\ge0$，令 $I_k=(2^{-k},2^{1-k}]$，并令 $F_q$ 在 $I_k$ 上取值 $q^k$，其中 $k\ge1$。求 $\int F_q\,d\lambda$。

**解。** 仅在前 $n$ 级，得到 $s_n=\sum_{k=1}^n q^k\mathbf{1}_{I_k}$。由于各段互不相交，每一点都恰好属于其中一段，故 $s_n\uparrow F_q$。各段长 $2^{-k}$，所以简单函数公式和定理 5.1 给出
$$
\int F_q\,d\lambda=\lim_n\sum_{k=1}^n(q/2)^k
=\begin{cases}
q/(2-q),&0\le q<2,\\
+\infty,&q\ge2.
\end{cases}
$$
第一种情形用等比数列求和，第二种情形每项至少为 $1$。导入中的 $q=3/2$ 给出积分 $3$；当 $q=2$ 时，每一点的高度仍然有限，积分却是无穷大。

**反例 5.3（逐点收敛不能代替单调递增）。** 在 $[0,1]$ 上用 Lebesgue 测度，令 $v_n=n\mathbf{1}_{(0,1/n]}$。在 $0$ 处它始终为零，对每个 $x>0$，当 $n>1/x$ 时它也为零，所以 $v_n$ 逐点趋于零。但 $\int v_n\,d\lambda=n(1/n)=1$，并不趋于零函数的积分。这里非降的不是各点的高度；仅仅知道积分数列有极限，不能应用定理 5.1。

## 2　非负积分的加法与齐次性

非负积分的定义涉及 $f+g$ 的积分上确界，即所有不超过 $f+g$ 的简单函数积分；不能直接将这些函数分解为分别不超过 $f$ 和 $g$ 的两项。利用单调收敛定理，可分别选取简单函数的递增逼近序列，对对应项求和后取极限。

**引理 5.4（递增简单函数逼近）。** 在任意测度空间 $(X,\mathcal A,\mu)$ 上，对每个可测函数 $h:X\to[0,\infty]$，存在非负可测简单函数 $h_n$，各值都有限，且对每个 $x\in X$ 有 $h_n(x)\uparrow h(x)$。

**证明。** 对每个整数 $n\ge1$，先截断于高度 $n$，再向下取整至最接近的 $2^{-n}$ 的整数倍：
$$
h_n(x)=2^{-n}\big\lfloor 2^n\min\{h(x),n\}\big\rfloor.
$$
低于 $n$ 的各值对应于 $h$ 落在相邻网格点之间的左闭右开区间，最高值 $n$ 对应于 $\{h\ge n\}$。这些集合都可测，且只有有限多个，所以 $h_n$ 是简单函数。从 $n$ 到 $n+1$，旧网格点仍在新网格上，截断高度也提高了，故 $h_{n+1}\ge h_n$。若 $h(x)<\infty$，当 $n\ge h(x)$ 时，向下取整的误差小于 $2^{-n}$；若 $h(x)=\infty$，则 $h_n(x)=n$。这就证明了逐点递增收敛。

**命题 5.5（加法与有限非负倍数）。** 设 $(X,\mathcal A,\mu)$ 是测度空间，$f,g:X\to[0,\infty]$ 可测，$\alpha\in[0,\infty)$。则 $f+g$ 与 $\alpha f$ 都是非负可测函数，且
$$
\int(f+g)\,d\mu=\int f\,d\mu+\int g\,d\mu,
\qquad
\int\alpha f\,d\mu=\alpha\int f\,d\mu.
$$
在函数值和积分值的运算中，都采用 $0\cdot\infty=0$。

**证明。** 先考虑两个非负简单函数 $s,t$。把它们的常值格两两相交，得到共同的有限可测分划。若在一格 $E$ 上二者分别取值 $a,b$，则和在该格对积分的贡献为 $(a+b)\mu(E)=a\mu(E)+b\mu(E)$。这个等式在 $\mu(E)=\infty$ 时仍成立：两个系数全为零时两边为零，否则两边都是无穷大。对各格求和，便得简单函数的加法公式。对 $\alpha>0$，每一格也有 $(\alpha a)\mu(E)=\alpha(a\mu(E))$，因为零系数仍为零，正系数仍为正。求和即得简单函数的倍数公式。若 $\alpha=0$，则对任何 $f$，$\alpha f$ 都是零函数，所求公式直接成立。

由引理 5.4 取 $s_n\uparrow f$、$t_n\uparrow g$。则 $s_n+t_n\uparrow f+g$；对 $\alpha>0$，也有 $\alpha s_n\uparrow\alpha f$。逐点验证前一个极限时，两项极限都有限就用实数加法；若一项趋于无穷大，和至少与那一项一样大。后一个极限用固定正倍数不改变趋于无穷大的事实。定理 5.1 保证这两个极限函数可测。再用定理 5.1 和刚证得的简单函数公式，
$$
\begin{aligned}
\int(f+g)\,d\mu
&=\lim_n\left(\int s_n\,d\mu+\int t_n\,d\mu\right)
=\int f\,d\mu+\int g\,d\mu,\\
\int\alpha f\,d\mu
&=\lim_n\alpha\int s_n\,d\mu
=\alpha\int f\,d\mu\qquad(\alpha>0).
\end{aligned}
$$
这里的数列极限也遵循同样的规则，所以没有要求各级积分有限。

## 3　Darboux 和与 Riemann 积分的一致性

Darboux 上、下和通过自变量区间的有限分划定义。为与 Lebesgue 积分比较，可在分划点单独定义简单函数的值，因为有限点集为零测集。证明的首要步骤是确定 Riemann 可积函数的 Lebesgue 可测性。

本节使用[第二章定理 2.12](02_outer_measure_and_measurable_sets.md)构造的实线 Lebesgue 测度 $\lambda$。区间测度等于长度，因此单点与有限点集都为零测集。还要用它的完备性，Lebesgue 零测集的任意子集仍是 Lebesgue 可测的零测集。

**定理 5.6（与 Riemann 积分的一致性）。** 设实数 $a\le b$，$f:[a,b]\to[0,\infty)$ 有界且 Riemann 可积。则 $f$ 对 $[a,b]$ 上的 Lebesgue $\sigma$ 代数可测，并且
$$
\int_{[a,b]} f\,d\lambda=\int_a^b f(x)\,dx,
$$
右边是 Riemann 积分，左边使用限制到 $[a,b]$ 的 Lebesgue 测度。

**证明。** 若 $a=b$，函数在单点上可测，两种积分都是零。以下设 $a<b$，取有限上界 $B$，使得 $0\le f\le B$。

对任一分划 $P:a=x_0<\cdots<x_m=b$，记 $m_i,M_i$ 分别为 $f$ 在闭区间 $[x_{i-1},x_i]$ 上的下确界和上确界。在开小区间 $(x_{i-1},x_i)$ 上，令 $\ell_P=m_i$、$u_P=M_i$；在所有分点上，令 $\ell_P=0$、$u_P=B$。这样得到两个可测简单函数，且处处有 $\ell_P\le f\le u_P$。由第四章的简单函数公式，分点集测度为零，因而
$$
\begin{aligned}
\int\ell_P\,d\lambda&=\sum_{i=1}^m m_i(x_i-x_{i-1})=D_-(P),\\
\int u_P\,d\lambda&=\sum_{i=1}^m M_i(x_i-x_{i-1})=D_+(P),\\
\int(u_P-\ell_P)\,d\lambda&=D_+(P)-D_-(P).
\end{aligned}
$$
这里 $D_-(P),D_+(P)$ 是 Darboux 下和、上和。最后一个式子是对非负简单函数 $u_P-\ell_P$ 直接计算，尚未用到 $f$ 的 Lebesgue 积分。

现在调用微积分中的 Darboux 判别法：有界实值函数 Riemann 可积，当且仅当可以取分划使上和与下和之差任意小；可积时，下和的上确界与上和的下确界都等于 Riemann 积分。取分划 $P_n$ 使 $D_+(P_n)-D_-(P_n)<2^{-n}$，并令
$$
L=\sup_n\ell_{P_n},\qquad U=\inf_n u_{P_n}.
$$
由第三章命题 3.6，$L=\sup_n\ell_{P_n}$ 可测。又因 $B-u_{P_n}$ 是非负可测函数，$U=B-\sup_n(B-u_{P_n})$ 也可测（这里的上确界不超过 $B$）。于是 $0\le L\le f\le U\le B$。由第三章命题 3.5，$U-L$ 可测。对每个整数 $k\ge1$，令 $E_k=\{U-L\ge1/k\}$。对每个 $n$ 都有
$$
k^{-1}\mathbf{1}_{E_k}\le U-L\le u_{P_n}-\ell_{P_n}.
$$
由积分的单调性和上面的简单函数计算，$k^{-1}\lambda(E_k)<2^{-n}$ 对每个 $n$ 都成立，所以 $\lambda(E_k)=0$。于是 $E=\{U>L\}=\bigcup_k E_k$ 是零测集；在 $E$ 外，$f=L$。

对任意实数 $t$，$\{f>t\}$ 在 $E$ 外与 $\{L>t\}$ 相同，在 $E$ 内的部分则是零测集的子集。Lebesgue 测度的完备性保证后者可测。由第三章的水平集判据，$f$ 可测。现在可以对 $\ell_P\le f\le u_P$ 应用积分的单调性，得到对每个 $P$ 都有
$$
D_-(P)\le\int_{[a,b]}f\,d\lambda\le D_+(P).
$$
左边取上确界，右边取下确界，由 Darboux 判别法，两者都是 $\int_a^b f(x)\,dx$，故等式成立。

完备性用于由 $L$ 的可测性推出 $f$ 的可测性。若仅考虑 Borel $\sigma$ 代数，则须另行假设 $f$ 为 Borel 可测函数；在此条件下，上下 Darboux 和仍给出相同积分值。

**反例 5.7（有界 Lebesgue 可测不保证 Riemann 可积）。** 在 $[0,1]$ 上令 $r=\mathbf{1}_{\mathbb Q\cap[0,1]}$。有理点集是可数个零测单点的并，因此可测且测度为零，故 $\int r\,d\lambda=0$。但是每个正长度的小区间都含有有理数和无理数，所以任意分划的下和都是 $0$，上和都是 $1$。由 Darboux 判别法，$r$ 不 Riemann 可积。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1。** 设 $(X,\mathcal A,\mu)$ 是测度空间，$h_k:X\to[0,\infty]$ 是可测函数。证明
$$
\int\left(\sum_{k=1}^{\infty}h_k\right)d\mu
=\sum_{k=1}^{\infty}\int h_k\,d\mu,
$$
允许两边为无穷大。再在 $[0,1]$ 上用 Lebesgue 测度，计算 $H(x)=\sum_{k=1}^{\infty}\mathbf{1}_{[0,2^{-k}]}(x)$ 的积分，并确定 $H$ 在何处取无穷大。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2。** 在任意测度空间上，证明：非负可测函数 $u$ 的积分为零，当且仅当 $\mu(\{u>0\})=0$。再证明：若非负可测函数 $f,g$ 满足 $f\le g$ 且 $\int f\,d\mu=\int g\,d\mu<\infty$，则 $\mu(\{f<g\})=0$。若两个积分都为无穷大，举例说明结论可能不成立。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3。** 在任意测度空间上，设非负可测函数 $f_n$ 逐点非增，令 $f=\lim_n f_n$。若 $\int f_1\,d\mu<\infty$，证明 $\int f_n\,d\mu\downarrow\int f\,d\mu$。论证中要避免出现 $\infty-\infty$。去掉积分有限的条件后，给出一个反例。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4。** 用 $(r_k)_{k\ge1}$ 不重复地列出 $[0,1]$ 中的有理数。定义 $h(r_k)=2^{-k}$，并在无理点处令 $h(x)=0$。用 Darboux 和证明 $h$ Riemann 可积，并求其 Riemann 积分和 Lebesgue 积分。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5。** 设 $p>0$，令 $w_p(0)=+\infty$，且对 $0<x\le1$ 令 $w_p(x)=x^{-p}$。求 $w_p$ 在 $[0,1]$ 上的 Lebesgue 积分。可先用 $\max\{x,1/n\}$ 替换横坐标 $x$，得到在整个闭区间上连续的逼近函数。

</div>
