# 第六十一章　σ 有限空间的 Vitali 定理与积分紧性

在有限测度空间中，依测度收敛与一致可积性蕴含积分范数收敛。在无限测度空间中，一致可积性并不能保证积分在有限测度集合之外一致趋于零。本章引入积分紧性这一附加条件，并在此基础上建立 σ 有限测度空间的全局 Vitali 收敛判据。

## 61.1 一致可积性与积分紧性

设 $(X,\mathcal A,\mu)$ 为 $\sigma$ 有限测度空间，固定可测集的递增穷尽列 $E_1\subseteq E_2\subseteq\cdots$，$\mu(E_k)<\infty$ 且 $\bigcup_k E_k=X$。对非空 $\mathcal U\subset L^1(\mu)$，沿用 [第十二章](12_convergence_in_measure_and_uniform_integrability.md) 的一致可积定义：

$$
\tau(M)=\sup_{f\in\mathcal U}\int_{\{|f|>M\}}|f|\,d\mu\longrightarrow0
\quad(M\to\infty).
$$

另定义积分紧性（相对于这一穷尽）：

$$
\rho(k)=\sup_{f\in\mathcal U}\int_{X\setminus E_k}|f|\,d\mu\longrightarrow0.
$$

前者控制函数绝对值较大部分的积分，后者控制穷尽集补集上的积分。二者蕴含 $L^1$ 范数的共同上界：先选 $k$ 使相应积分小于 1，再选 $M>0$ 使截尾积分小于 1，则

$$
\sup_f\|f\|_1\le M\mu(E_k)+2.
$$

截尾条件也蕴含积分的一致绝对连续性：对任意可测 $A$，

$$
\int_A|f|\le M\mu(A)+\tau(M).
$$

反之，若有一致 $L^1$ 上界和积分的一致绝对连续性，由 Markov 不等式，若范数一致上界为 $C$，则 $\sup_f\mu\{|f|>M\}\le C/M\to0$；应用积分的一致绝对连续性于这些超水平集，即得一致可积性。这一反向推论不要求空间具有有限测度。

## 61.2 局部依测度收敛

称 $f_n$ 局部依测度收敛到可测函数 $f$，如果对每个固定 $k$ 和 $\epsilon>0$，

$$
\mu(E_k\cap\{|f_n-f|>\epsilon\})\to0.
$$

这等价于在所有有限测度的可测子集 $A$ 上依测度收敛，因为 $\mu(A\setminus E_k)\to0$。故定义与所选穷尽列无关。全空间依测度收敛蕴含局部依测度收敛，但反方向一般不成立。

在 $\sigma$ 有限空间上，有如下 Vitali 判据：

**定理。** 设 $f_n\in L^1(\mu)$，$f$ 为可测函数，则 $f\in L^1(\mu)$ 且 $\|f_n-f\|_1\to0$，当且仅当 $f_n$ 局部依测度收敛到 $f$、且 $\{f_n\}$ 同时满足高度一致可积和积分紧性。

## 61.3 Vitali 判据的充分性

固定 $k$，将函数限制于 $(E_k,\mathcal A|_{E_k},\mu|_{E_k})$。由局部依测度收敛及高度一致可积，有限测度空间的 Vitali 定理表明 $f$ 在 $E_k$ 可积且

$$
\int_{E_k}|f_n-f|\,d\mu\longrightarrow0.
$$

对于 $m>k$，由同一论证，在 $E_m\setminus E_k$ 上也有积分范数收敛，故

$$
\int_{E_m\setminus E_k}|f|\,d\mu
=\lim_n\int_{E_m\setminus E_k}|f_n|\,d\mu
\le\rho(k).
$$

令 $m\to\infty$，应用单调收敛定理，得 $\int_{X\setminus E_k}|f|\le\rho(k)$。取足够大的 $k$ 使 $\rho(k)<\infty$，由该有限尾积分及穷尽集上的可积性可知 $f$ 全局可积。最后对每个 $k$，

$$
\|f_n-f\|_1
\le\int_{E_k}|f_n-f|\,d\mu+2\rho(k).
$$

先令 $n\to\infty$，再令 $k\to\infty$，便证明全局 $L^1$ 收敛。

## 61.4 Vitali 判据的必要性及穷尽列无关性

设 $f_n\to f$ 于 $L^1$。由 Markov 不等式可得全局依测度收敛，故局部条件成立。给定 $\epsilon>0$，指标充分大的各项满足 $\|f_n-f\|_1<\epsilon$。因为

$$
\int_{X\setminus E_k}|f_n|\le\int_{X\setminus E_k}|f|+\epsilon,
$$

$k$ 足够大时，$f$ 在补集上的积分趋于零；前面有限项 $f_n$ 的相应积分亦可同时任意小。因此积分紧性成立。对截尾积分作类似估计，注意在 $|f_n|>M$ 而 $|f|\le M/2$ 的集合上，$|f_n|\le2|f_n-f|$；在 $|f|>M/2$ 的区域则用 $|f_n|\le|f_n-f|+|f|$。合并两部分可得

$$
\int_{\{|f_n|>M\}}|f_n|
\le2\|f_n-f\|_1+\int_{\{|f|>M/2\}}|f|.
$$

右端对指标充分大的项可以取得一致的小上界，再对前面有限项选择更大的 $M$，即证明高度一致可积。

在一致可积条件下，积分紧性也不依赖所选递增有限测度穷尽列：设另一有限测度递增穷尽列为 $G_m$，先选 $k$ 使 $E_k$ 之外的积分一致小于任意预先给定的正数，再利用 $\mu(E_k\setminus G_m)\to0$ 和积分的一致绝对连续性估计两个穷尽集之差上的积分。

## 61.5 习题

<div data-mb-exercise="ch61-ex01">

对实半线上的 $f_n=n^{-1}1_{[0,n]}$，判断全局依测度收敛、一致可积、积分紧性与 $L^1$ 收敛，穷尽取 $E_k=[0,k]$。

</div>

<div data-mb-exercise="ch61-ex02">

对 $f_n=n1_{(0,1/n)}$，判断同样四项性质，并说明它与上一题的积分不收敛的原因有何区别。

</div>

<div data-mb-exercise="ch61-ex03">

若函数族满足高度一致可积且积分紧性，证明其在 $L^1$ 中一致有界且积分一致绝对连续。反向仅由在 $L^1$ 中一致有界且积分一致绝对连续可推出哪一个尾条件？

</div>

<div data-mb-exercise="ch61-ex04">

严格证明充分性的空间尾估计 $\int_{X\setminus E_k}|f|\le\rho(k)$，说明这一步为什么不必预先知道 $f$ 全局可积。

</div>

<div data-mb-exercise="ch61-ex05">

给定两个不同的有限测度递增穷尽，证明一致可积加积分紧性在其中一个穷尽成立时，在另一个穷尽中也成立。

</div>

[本章习题解答](SOLUTIONS.md#第六十一章)
