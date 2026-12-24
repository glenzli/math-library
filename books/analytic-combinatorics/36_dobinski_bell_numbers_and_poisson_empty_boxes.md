# 第三十六章　Dobiński 公式和空盒：先随机选盒，再得到均匀集合分拆

把 $n$ 个标号随手投进固定的 $m$ 个盒子，丢掉空盒，会得到一个集合分拆。但这并不均匀：一个有五块的分拆和一个只有两块的分拆，可以给它们安排的有名盒子数不同。若盒子数本身也随机，权重恰当时，这种偏差却会消失。更好的是，删掉的空盒数不但容易算，而且和最后得到的分拆完全独立。本章从计数恒等式反推出这个抽样办法；下一章可以不用逐一控制分拆的块，而改去研究一个明确的一维盒数分布。

## 36.1 从所有函数反推 Bell 数

记 $S(n,k)$ 为把 $n$ 个标号分成 $k$ 个非空块的方案数，$B_n=\sum_k S(n,k)$，并约定 $B_0=1$。对正整数 $n$ 和非负整数 $m$，把所有映射 $[n]\to[m]$ 按非空纤维划分：

$$
 m^n=\sum_{k=1}^n S(n,k)m^{\underline k},
 \qquad m^{\underline k}=m(m-1)\cdots(m-k+1).
$$

每个分拆的 $k$ 个块可以注入 $m$ 个有名盒子，共 $m^{\underline k}$ 种；当 $m<k$ 时这项为零。把等式各项除以 $m!$，再对 $m\ge0$ 求和。对固定 $k$，有 $\sum_{m\ge k}m^{\underline k}/m!=\sum_{j\ge0}1/j!=\mathrm e$，因此

$$
 B_n=\mathrm e^{-1}\sum_{m\ge0}\frac{m^n}{m!}.
$$

这就是 Dobiński 公式。它与[指数公式](06_labelled_products_and_exponential_formula.md)给出的 Bell 数指数生成函数一致，但这里每一项已经有一个盒子数的含义。

## 36.2 均匀分拆居然有独立的 Poisson 空盒

设 $n\ge1$。先抽正整数 $M$，其分布为

$$
 \Pr(M=m)=\frac{m^n}{\mathrm e\,m!\,B_n}\quad(m\ge1).
$$

给定 $M=m$，将 $n$ 个标号独立均匀地投到 $m$ 个不同盒子里，再忘掉有名盒子，把非空纤维当作分拆 $\Pi$。记 $K$ 为分拆的块数，$E=M-K$ 为空盒数。

**定理。** $\Pi$ 在 $B_n$ 个分拆中均匀，且 $E$ 独立于 $\Pi$，服从 $\operatorname{Poisson}(1)$。

**证明。** 固定任一有 $k$ 个块的分拆 $\pi$。若要求刚好有 $\ell$ 个空盒，盒数必为 $m=k+\ell$。对这个 $m$，映射到有名盒子而使非空纤维恰为 $\pi$ 的函数有 $m^{\underline k}$ 个，各概率 $m^{-n}$。所以

$$
 \Pr(\Pi=\pi,E=\ell)
 =\frac{m^n}{\mathrm e\,m!\,B_n}\,
     \frac{m^{\underline k}}{m^n}
 =\frac1{B_n}\frac{\mathrm e^{-1}}{\ell!}.
$$

右边已分离成两个正规化因子。注意这里的独立是 $E$ 与 $\Pi$（因而也与 $K$）的独立，不是与 $M$ 独立；后者已经是二者的和。

## 36.3 两份精确矩公式

从定义和 Dobiński 公式，$M$ 的任一整数幂矩为 $\mathbb E M^r=B_{n+r}/B_n$（整数 $r\ge0$）。因此利用 $M=K+E$ 及独立性，

$$
 \mathbb E K=\frac{B_{n+1}}{B_n}-1,\qquad
 \operatorname{Var}K=\frac{B_{n+2}}{B_n}
                 -\left(\frac{B_{n+1}}{B_n}\right)^2-1.
$$

若更关心块的大小，令 $C_j$ 是大小恰为 $j$ 的块数。给非负整数 $a_j$（只有有限多个非零），设 $s=\sum_j ja_j$。当 $s\le n$ 时，

$$
 \mathbb E\prod_j(C_j)_{\underline{a_j}}
 =\frac{n^{\underline s}}{\prod_j(j!)^{a_j}}\frac{B_{n-s}}{B_n}.
$$

这是先从 $[n]$ 按次序挑出 $s$ 个不同标号，再组成按所选顺序标记的块。每个大小 $j$ 的块内部次序可忘掉，须除以 $j!$；但同大小的标记块彼此有次序，不能再除以 $a_j!$。最后把剩余标号任意分拆，并除以总方案数。若 $s>n$，期望为零。

## 习题

<div data-mb-exercise="ch36-ex01">

列出三标号分拆按块数的方案数。用联合公式求随机分拆有两个块、且没有空盒的概率。

</div>

<div data-mb-exercise="ch36-ex02">

根据新标号所在的块，证明 $B_{n+1}=\sum_{k=0}^n\binom nk B_k$。用此递推和本章公式算出 $n=3$ 时块数的均值与方差。

</div>

<div data-mb-exercise="ch36-ex03">

写出大小一、大小二的块数 $C_1,C_2$ 的期望和 $\mathbb E(C_1C_2)$，用 Bell 数精确表示，设 $n\ge3$。

</div>

<div data-mb-exercise="ch36-ex04">

给定 $M=m$ 时，算出空盒数的条件期望。再用 Dobiński 和式直接求无条件期望，与 $\operatorname{Poisson}(1)$ 结论核对。

</div>

<div data-mb-exercise="ch36-ex05">

设 $2\le q\le n$。用合并标号的办法，求 $q$ 个指定标号处于同一个块的概率；再从盒模型用 $\mathbb E(M^{1-q})$ 得到同一结果。

</div>
