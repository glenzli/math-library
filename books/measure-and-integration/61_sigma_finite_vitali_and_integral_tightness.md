# 第六十一章　σ 有限空间的 Vitali 定理与积分紧性

在有限测度空间内，依测度收敛和一致可积可以合成积分范数收敛。但在无限测度空间中，即使函数值始终很小，也可能把全部质量分散到越来越大的区域。这不是尖峰导致的局部集中，因而增加高函数值的控制也无济于事。正确的补充条件应当限制有限测度集合之外的积分尾部，本章以此建立 σ 有限空间的全局 Vitali 判据。

## 61.1 两种互不相同的质量控制

设 $(X,\mathcal A,\mu)$ 为 $\sigma$ 有限测度空间，固定递增穷尽 $E_1\subseteq E_2\subseteq\cdots$，$\mu(E_k)<\infty$ 且 $\bigcup_k E_k=X$。对非空 $\mathcal U\subset L^1(\mu)$，沿用 [第十二章](12_convergence_in_measure_and_uniform_integrability.md) 的一致可积定义：

$$
\tau(M)=\sup_{f\in\mathcal U}\int_{\{|f|>M\}}|f|\,d\mu\longrightarrow0
\quad(M\to\infty).
$$

另定义积分紧性（相对于这一穷尽）：

$$
\rho(k)=\sup_{f\in\mathcal U}\int_{X\setminus E_k}|f|\,d\mu\longrightarrow0.
$$

第一个条件控制函数大小的尾部，第二个控制空间集合的尾部。两个条件合在一起自动给 $L^1$ 范数的共同上界：先选 $k$ 使空间尾小于一，再选 $M$ 使高度尾小于一，则

$$
\sup_f\|f\|_1\le M\mu(E_k)+2.
$$

高度条件同时给小集控制：对任意可测 $A$，

$$
\int_A|f|\le M\mu(A)+\tau(M).
$$

反向若有共同 $L^1$ 上界和共同小集控制，由 Markov 不等式使 $\{|f|>M\}$ 的测度统一趋于零，便得到高度条件，这个反方向不要求总测度有限。

## 61.2 局部依测度收敛

称 $f_n$ 局部依测度收敛到可测函数 $f$，如果对每个固定 $k$ 和 $\epsilon>0$，

$$
\mu(E_k\cap\{|f_n-f|>\epsilon\})\to0.
$$

这等价于在所有有限测度的可测子集 $A$ 上依测度收敛，因为 $\mu(A\setminus E_k)\to0$。所以定义不依赖穷尽的具体选择。全空间依测度收敛当然推出局部版本，但反方向一般不成立。

在 $\sigma$ 有限空间上，有如下 Vitali 判据：

**定理。** 设 $f_n\in L^1(\mu)$，$f$ 为可测函数，则 $f\in L^1(\mu)$ 且 $\|f_n-f\|_1\to0$，当且仅当 $f_n$ 局部依测度收敛到 $f$、且 $\{f_n\}$ 同时满足高度一致可积和积分紧性。

## 61.3 充分性：先在有限区域积分，再排除逃逸

固定 $k$，限制到 $(E_k,\mathcal A|_{E_k},\mu|_{E_k})$。由局部依测度收敛及高度一致可积，有限测度 Vitali 定理给 $f$ 在 $E_k$ 可积且

$$
\int_{E_k}|f_n-f|\,d\mu\longrightarrow0.
$$

对于 $m>k$，同样有在 $E_m\setminus E_k$ 的积分范数收敛，故

$$
\int_{E_m\setminus E_k}|f|\,d\mu
=\lim_n\int_{E_m\setminus E_k}|f_n|\,d\mu
\le\rho(k).
$$

对 $m\to\infty$ 用单调收敛，得 $\int_{X\setminus E_k}|f|\le\rho(k)$。取足够大的 $k$ 使 $\rho(k)<\infty$，加上内部有限积分，得到 $f$ 全局可积。最后对每个 $k$，

$$
\|f_n-f\|_1
\le\int_{E_k}|f_n-f|\,d\mu+2\rho(k).
$$

先令 $n\to\infty$，再令 $k\to\infty$，便证明全局 $L^1$ 收敛。

## 61.4 必要性：极限函数与有限个早期成员

设 $f_n\to f$ 于 $L^1$。Markov 不等式得到全局依测度收敛，故局部条件成立。给定 $\epsilon>0$，充分靠后的项满足 $\|f_n-f\|_1<\epsilon$。因为

$$
\int_{X\setminus E_k}|f_n|\le\int_{X\setminus E_k}|f|+\epsilon,
$$

$k$ 足够大时，$f$ 的空间尾趋零；有限个早期 $f_n$ 的空间尾也可同时做小。因此积分紧性成立。高度尾类似，注意在 $|f_n|>M$ 而 $|f|\le M/2$ 的集合上，$|f_n|\le2|f_n-f|$；在 $|f|>M/2$ 的区域则用 $|f_n|\le|f_n-f|+|f|$。合起来得到

$$
\int_{\{|f_n|>M\}}|f_n|
\le2\|f_n-f\|_1+\int_{\{|f|>M/2\}}|f|.
$$

对后期项的右边可统一做小，再对有限个早期项选择更大的 $M$，即证明高度一致可积。

两个条件合用时，积分紧性也不依赖穷尽：给另一递增有限测度穷尽 $G_m$，先选 $k$ 使 $E_k$ 之外各函数的积分统一很小，再利用 $\mu(E_k\setminus G_m)\to0$ 和共同小集控制估计内层部分。

## 61.5 习题

<div data-mb-exercise="ch61-ex01">

对实半线上的 $f_n=n^{-1}1_{[0,n]}$，判断全局依测度收敛、一致可积、积分紧性与 $L^1$ 收敛，穷尽取 $E_k=[0,k]$。

</div>

<div data-mb-exercise="ch61-ex02">

对 $f_n=n1_{(0,1/n)}$，判断同样四项性质，并说明它与上一题的质量失败机制有什么不同。

</div>

<div data-mb-exercise="ch61-ex03">

若函数族满足高度一致可积且积分紧性，证明其共同 $L^1$ 上界与小集控制。反向仅由共同 $L^1$ 上界和小集控制可推出哪一个尾条件？

</div>

<div data-mb-exercise="ch61-ex04">

严格证明充分性的空间尾估计 $\int_{X\setminus E_k}|f|\le\rho(k)$，说明这一步为什么不必预先知道 $f$ 全局可积。

</div>

<div data-mb-exercise="ch61-ex05">

给定两个不同的有限测度递增穷尽，证明一致可积加积分紧性在其中一个穷尽成立时，在另一个穷尽中也成立。

</div>

[本章习题解答](SOLUTIONS.md#第六十一章)
