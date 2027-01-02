# 第十二章　依测度收敛与一致可积

[第五章](05_monotone_convergence_and_additivity.md)的例子 $n\mathbf1_{(0,1/n]}$ 在 $[0,1]$ 上逐点收敛到零，而各项积分均为 $1$。固定任意正阈值，函数值超过该阈值的集合测度趋于零，但这些集合上的积分未必趋于零。

依测度收敛通过超阈值集合的测度刻画，一致可积性则统一控制函数族在小测度集合上的积分。有限测度情形的 Vitali 收敛定理给出由这两个条件刻画 $L^1$ 收敛的方法。

## 12.1 依测度收敛及其子列性质

设 $(X,\mathcal A,\mu)$ 为测度空间，本章均考虑有限实值或复值可测函数。本节不要求 $\mu$ 有限、$\sigma$ 有限或完备。几乎处处的断言，仍指在一个可测零集之外成立。

**定义 12.1（依测度收敛）。** 若对每个 $\varepsilon>0$，
$$
\mu\bigl(\{|f_n-f|>\varepsilon\}\bigr)\longrightarrow0,
$$
则称 $f_n$ **依测度收敛**到 $f$，记为 $f_n\xrightarrow{\mu}f$。当 $\mu$ 是概率测度时，这正是依概率收敛。即使 $\mu(X)$ 无穷，本章仍用整个 $X$ 上的异常集来检验，不把它换成每个有限测度区域内的检验。

这一定义不受可测代表的选取影响：对每个 $n$，在 $f_n$ 和 $f$ 的两个异常零集之外，改变代表前后的超阈值集合相同。第十一章末尾的二进小区间序列说明，依测度收敛并不要求原序列逐点收敛。[第十一章](11_lp_norm_inequalities_and_completeness.md)的估计则给出：若 $1\le p<\infty$ 且 $f_n\to f$ 按 $L^p$ 范数成立，则
$$
\mu\bigl(\{|f_n-f|>\varepsilon\}\bigr)\le \varepsilon^{-p}\|f_n-f\|_p^p\longrightarrow 0.
$$

**命题 12.2（依测度极限的唯一性）。** 若 $f_n\xrightarrow{\mu}f$ 且 $f_n\xrightarrow{\mu}g$，则 $f=g$ 在 $\mu$ 几乎处处成立。

**证明。** 对每个 $\varepsilon>0$，由三角不等式，
$$
\{|f-g|>\varepsilon\}
\subseteq\{|f-f_n|>\varepsilon/2\}\cup\{|g-f_n|>\varepsilon/2\}.
$$
右侧两项的测度随 $n$ 增加都趋于零，故左侧的测度是零。把 $\varepsilon$ 取成 $1/k$ 并取可数并，便得 $\mu(\{f\ne g\})=0$。

**命题 12.3（抽取几乎处处收敛的子列）。** 若 $f_n\xrightarrow{\mu}f$，则存在严格递增的 $(n_k)$，使 $f_{n_k}\to f$ 几乎处处。

**证明。** 对每个 $k$，可以选 $n_k>n_{k-1}$，使 $A_k=\{|f_{n_k}-f|>2^{-k}\}$ 满足 $\mu(A_k)\le2^{-k}$；首次只要求 $n_1\ge1$。设 $E=\bigcap_N\bigcup_{k\ge N}A_k$。对每个 $N$，次可加性给出
$$
\mu(E)\le\mu\left(\bigcup_{k\ge N}A_k\right)\le\sum_{k\ge N}2^{-k}\longrightarrow0.
$$
所以 $E$ 是可测零集。在它之外，每点只属于有限多个 $A_k$，故充分靠后的误差不超过 $2^{-k}$，这就给出了几乎处处收敛。证明没有用总测度有限。

## 12.2 Egorov 定理与几乎一致收敛

逐点收敛时，给定误差所需的指标下界可以依赖于自变量。有限测度空间上的 Egorov 定理表明，除去任意小测度的可测集后，可在其余点上统一选取指标下界。

**定理 12.4（Egorov 定理）。** 设 $\mu(X)<\infty$，且 $f_n\to f$ 在 $\mu$ 几乎处处成立。则对每个 $\delta>0$，存在可测集 $E$ 满足 $\mu(E)<\delta$，使 $f_n$ 在 $X\setminus E$ 上一致收敛到 $f$。这称为**几乎一致收敛**。

**证明。** 对 $k,N\ge1$，令
$$
E_{k,N}=\bigcup_{n\ge N}\{|f_n-f|>1/k\}.
$$
固定 $k$，这些集合随 $N$ 增加而递减。若某点处 $f_n\to f$，它不可能落在 $\bigcap_N E_{k,N}$，所以这个交是零集。由[第一章的测度从上连续性](01_sigma_algebras_and_measures.md)，且 $\mu(E_{k,1})\le\mu(X)<\infty$，有 $\mu(E_{k,N})\to0$。因此可为每个 $k$ 选 $N_k$，使 $\mu(E_{k,N_k})<\delta 2^{-k-1}$。令 $E=\bigcup_k E_{k,N_k}$，则 $\mu(E)<\delta$。对任意 $x\notin E$ 和 $n\ge N_k$，均有 $|f_n(x)-f(x)|\le1/k$。先按所需误差选 $k$，再统一取 $n\ge N_k$，便得一致收敛。

**推论 12.5（有限测度上的子列判据）。** 若 $\mu(X)<\infty$，则几乎处处收敛推出依测度收敛。此外，$f_n\xrightarrow{\mu}f$ 当且仅当每条子列都存在一条进一步的子列，在几乎处处收敛到 $f$。

**证明。** 若几乎处处收敛，给定阈值 $\varepsilon>0$ 和 $\delta>0$，取 Egorov 定理中的 $E$。充分靠后的 $\{|f_n-f|>\varepsilon\}$ 都包含于 $E$，测度小于 $\delta$。因为 $\delta$ 任意，即得依测度收敛。

若原列依测度收敛，任何子列都依测度收敛，再用命题 12.3 即可。反过来，若原列不依测度收敛到 $f$，则对某个 $\varepsilon>0$ 和 $\delta>0$，存在子列使得 $\mu(\{|f_n-f|>\varepsilon\})\ge\delta$ 对该子列的所有项成立。这条子列的任何进一步子列也满足同样的下界。若其中有一条几乎处处收敛到 $f$，由前一结论必依测度收敛，产生矛盾。

有限总测度不能直接去掉。在 $[0,\infty)$ 上用长度测度，$f_n=\mathbf1_{[n,n+1)}$ 逐点趋零，但 $\mu(\{|f_n|>1/2\})=1$ 对所有 $n$ 成立。它也不可能删去一个有限测度集后就一致趋零：若能，则从某个 $n$ 起，整个区间 $[n,n+1)$ 都必须被删去，而这些区间不交，总长度是无穷。该例说明无限测度空间中，即使函数列一致有界，支撑集向远处平移也可破坏依测度收敛。

## 12.3 一致可积性与小集判据

**定义 12.6（一致可积）。** 本章对非空函数族 $\mathcal U\subseteq L^1(\mu)$，采用如下截尾条件：
$$
\lim_{M\to\infty}\ \sup_{u\in\mathcal U}
\int_{\{|u|>M\}}|u|\,\mathrm d\mu=0.
\tag{12.1}
$$
满足此条件时，称 $\mathcal U$ **一致可积**。用在序列 $(f_n)$ 上时，函数族取为 $\{f_n:n\ge1\}$。关系式要求统一的截尾高度 $M$ 同时适用于整个函数族。在无限测度空间上，后面关于 $L^1$ 收敛的定理不直接沿用这个条件。

**命题 12.7（有限测度上的小集判据）。** 若 $\mu(X)<\infty$，则 $\mathcal U$ 一致可积当且仅当同时满足：

1. $\sup_{u\in\mathcal U}\|u\|_1<\infty$；
2. 对每个 $\varepsilon>0$，存在 $\delta>0$，使每个可测集 $A$ 若满足 $\mu(A)<\delta$，则 $\sup_{u\in\mathcal U}\int_A |u|\,\mathrm d\mu<\varepsilon$。

**证明。** 若一致可积，先选一个 $M>0$ 使截尾积分的上确界小于 $1$。对每个 $u$，
$$
\int_X |u|\,\mathrm d\mu\le M\mu(X)+1.
$$
用到了 $\mu(X)$ 有限。再给定 $\varepsilon>0$，重新选 $M>0$ 使截尾上确界小于 $\varepsilon/2$。对任意可测集 $A$，
$$
\int_A |u|\,\mathrm d\mu
\le M\mu(A)+\int_{\{|u|>M\}}|u|\,\mathrm d\mu.
$$
取 $\delta=\varepsilon/(2M)$ 得第 2 项。这项估计与《测度与积分》[第十章练习 10.1](SOLUTIONS.md#第十章)控制一个积分的小集证明相同，区别在于 $M$ 要对整个函数族统一选取。

反过来，记 $C=\sup_{u\in\mathcal U}\|u\|_1<\infty$。给定 $\varepsilon>0$，将第 2 项应用于 $\varepsilon/2$，取得相应的 $\delta>0$。对 $A=\{|u|>M\}$，有 $\mu(A)\le\|u\|_1/M\le C/M$。取 $M>C/\delta$，则所有这样的 $A$ 都适用第 2 项，从而截尾积分的上确界小于 $\varepsilon$，得 (12.1)。

两个条件相互独立。第五章的函数列 $n\mathbf1_{(0,1/n]}$ 的 $L^1$ 范数均为 $1$，但取 $n>M$，截尾积分仍为 $1$，故其不一致可积。反过来，在一个概率为 $1$ 的单点空间上，若 $u_n$ 恒为 $n$，则所有测度小于 $1$ 的可测集均为空集，第 2 项成立；但 $\|u_n\|_1=n$，第 1 项不成立。

有两种便于检验的一致可积条件：

- 若 $|u|\le g$ 几乎处处对每个 $u\in\mathcal U$ 成立，且 $g\ge0$ 可积，则截尾积分至多为 $\int_{\{g>M\}}g\,\mathrm d\mu$，由支配收敛趋零。
- 若 $1<r<\infty$ 且 $\sup_{u\in\mathcal U}\|u\|_r\le C<\infty$，则在 $\{|u|>M\}$ 上有 $|u|\le |u|^r/M^{r-1}$，故截尾积分的上确界至多为 $C^r/M^{r-1}$。在有限测度空间中，这也同时保证各 $u$ 属于 $L^1$，见第十一章的范数比较。

## 12.4 Vitali 收敛定理

**定理 12.8（Vitali 收敛定理，有限测度情形）。** 设 $\mu(X)<\infty$，$f_n\in L^1(\mu)$，$f$ 可测，且 $f_n\xrightarrow{\mu}f$。下述两件事等价：

1. $f\in L^1(\mu)$ 且 $\|f_n-f\|_1\to0$；
2. 函数族 $\{f_n:n\ge1\}$ 一致可积。

**证明。** 先设第 1 项成立。由三角不等式，$\sup_n\|f_n\|_1<\infty$。对任一固定 $h\in L^1$，$\int_{\{|h|>M\}}|h|\,\mathrm d\mu\to0$（用支配收敛）。因此用命题 12.7 证明中的截尾估计，可使 $\int_A|h|\,\mathrm d\mu$ 随 $\mu(A)$ 变小而统一变小。给定 $\varepsilon>0$，选 $N$ 使 $n\ge N$ 时 $\|f_n-f\|_1<\varepsilon/3$。对 $f$ 与有限列 $f_1,\ldots,f_{N-1}$，选同一个 $\delta>0$，使每个 $\mu(A)<\delta$ 的集合上的这些绝对值积分均小于 $\varepsilon/3$。对 $n\ge N$ 又有
$$
\int_A|f_n|\,\mathrm d\mu
\le \int_A |f|\,\mathrm d\mu+\|f_n-f\|_1.
$$
合并有限前段与后段的估计，得到 $\sup_n\int_A|f_n|\,\mathrm d\mu\le 2\varepsilon/3<\varepsilon$。因此命题 12.7 的两项成立，即得一致可积。

再设第 2 项成立。由命题 12.3，选出 $f_{n_k}\to f$ 几乎处处的子列。在每个可测 $A$ 上对 $\mathbf1_A|f_{n_k}|$ 使用[第六章的 Fatou 引理](06_fatou_and_dominated_convergence.md)，得
$$
\int_A |f|\,\mathrm d\mu\le\liminf_k\int_A|f_{n_k}|\,\mathrm d\mu\le\sup_n\int_A|f_n|\,\mathrm d\mu.
\tag{12.2}
$$
取 $A=X$，由命题 12.7 的第 1 项得 $f\in L^1$；由其第 2 项又知当 $A$ 的测度足够小时，$f$ 和所有 $f_n$ 在 $A$ 上的绝对值积分都可以同时控制。

给定 $\varepsilon>0$，先取 $\eta>0$ 使 $\eta\mu(X)<\varepsilon/3$，再取 $\delta>0$ 使 $\mu(A)<\delta$ 时 $\sup_n\int_A|f_n|<\varepsilon/3$，于是由 (12.2) 也有 $\int_A|f|<\varepsilon/3$。令 $A_n=\{|f_n-f|>\eta\}$。依测度收敛保证充分靠后有 $\mu(A_n)<\delta$。从而
$$
\|f_n-f\|_1
\le \eta\mu(X)+\int_{A_n}|f_n|\,\mathrm d\mu+\int_{A_n}|f|\,\mathrm d\mu
<\varepsilon .
$$
这里得到的是全列的范数收敛，而非仅用于验证极限函数 $f$ 可积的子列收敛。

**例题 12.9（无共同可积支配函数的 L¹ 收敛序列）。** 在 $[0,1]$ 上取 Lebesgue 测度，令 $I_n=[2^{-n},2^{1-n})$，取 $f_n=(2^n/n)\mathbf1_{I_n}$。证明 $f_n\to0$ 按 $L^1$ 范数成立，但不存在可积非负函数 $g$ 使 $|f_n|\le g$ 几乎处处对所有 $n$ 成立。

**解。** $I_n$ 两两不交、长度为 $2^{-n}$，故 $\|f_n\|_1=1/n\to0$。由第十一章的估计，$f_n$ 依测度收敛到零，再由定理 12.8，函数族一致可积。若存在这样的 $g$，先把各项的异常零集合并。对任何正整数 $N$，在各自的 $I_n$ 上积分，得到
$$
\int_0^1 g\,\mathrm d\mu\ge\sum_{n=1}^{N}\int_{I_n}|f_n|\,\mathrm d\mu=\sum_{n=1}^{N}\frac1n.
$$
右侧随 $N$ 增加发散，矛盾。因此，在依测度收敛的条件下，一致可积性比存在共同可积支配函数更为一般。

**例题 12.10（无限测度空间的 Vitali 收敛反例）。** 在 $[0,\infty)$ 上取 Lebesgue 测度，令 $h_n=n^{-1}\mathbf1_{[0,n)}$。则 $h_n$ 一致趋于零，也依测度收敛到零；同时 $h_n$ 具有 (12.1) 的截尾控制和命题 12.7 的两项估计，却不按 $L^1$ 范数收敛到零。

**解。** $\|h_n\|_\infty=1/n\to0$，所以对任意固定阈值，充分靠后的异常集为空。$|h_n|\le1$，当 $M\ge1$ 时截尾积分恒为零。对任何 $A$，$\int_A|h_n|\le\mu(A)$；而 $\|h_n\|_1=1$ 对每个 $n$ 都成立。事实上，在任意固定的有限测度集合上，$\int_A|h_n|\le\mu(A)/n\to0$。在每个固定有限测度集合上的积分趋于零，而总积分保持不变。定理 12.8 证明里的 $\eta\mu(X)$ 项在这里不能变小，恰好说明有限总测度如何排除了这种情形。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1（依测度收敛的完备度量）。** 设 $\mu(X)<\infty$。对有限值可测函数按几乎处处相等所得的等价类，定义
$$
d(f,g)=\int_X \min\{1,|f-g|\}\,\mathrm d\mu .
$$
证明 $d$ 是完备度量，且 $d(f_n,f)\to0$ 当且仅当 $f_n\xrightarrow{\mu}f$。提示：分别在 $|f_n-f|$ 大于与不大于阈值的集合上估计积分；证明完备性时让相邻差的异常集的测度可求和。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2（Egorov 定理的定量例）。** 在 $[0,1]$ 上用长度测度，令 $f_n(t)=t^n$，$0<\delta<1$。若允许删去测度至多为 $\delta$ 的可测集 $E$，求
$$
\inf_{\mu(E)\le\delta}\ \sup_{t\in[0,1]\setminus E} f_n(t).
$$
说明能否用同一个 $E$ 同时对所有正整数 $n$ 取到该下确界。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3（幂次尖峰列的一致可积判据）。** 在 $[0,1]$ 上取 Lebesgue 测度，令 $f_n=n^a\mathbf1_{(0,n^{-b})}$，其中 $a\in\mathbb R$、$b>0$。证明对所有这样的 $a,b$ 都有 $f_n\xrightarrow{\mu}0$。并确定 $a,b$ 在什么关系下这列函数一致可积，在什么关系下按 $L^1$ 范数趋于零。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4（一致可积族的有界线性组合与闭包）。** 在有限测度空间上，设 $\mathcal U,\mathcal V\subseteq L^1(\mu)$ 均一致可积。证明所有形如 $a u+b v$（$u\in\mathcal U,\ v\in\mathcal V,\ |a|,|b|\le1$）的函数组成一致可积的族。再证明 $\mathcal U$ 的 $L^1$ 范数闭包仍一致可积。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5（Vitali 判据从 $L^1$ 提升到 $L^p$）。** 设 $\mu(X)<\infty$，$1\le p<\infty$，$f_n\in L^p(\mu)$ 且 $f_n\xrightarrow{\mu}f$。证明 $f\in L^p$ 且 $\|f_n-f\|_p\to0$，当且仅当 $\{|f_n|^p:n\ge1\}$ 一致可积。并证明：若还满足 $\sup_n\|f_n\|_q<\infty$，其中 $p<q\le\infty$，则上述一致可积条件自动成立。

</div>
