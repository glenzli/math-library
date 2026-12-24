# 第六十五章　集合交只允许若干大小时，怎样用多项式给家族限额

若许多同样大小的集合只能在少数允许的大小上相交，就可给每个集合造一个专用的多项式：它在自己处不为零，在别的集合处全部为零。家族再大，也不可能造出比多项式空间维数更多的独立函数。真正的节省来自所有集合大小相同；在这一层上，常数和低次项可以由恰好给定次数的单项式表达，不必把每一层的维数统统加起来。

## 65.1 一份集合配一条只认自己的函数

设 $\mathcal F\subseteq\binom{[n]}{k}$，且任意两个不同的 $A,B\in\mathcal F$ 满足 $|A\cap B|\in L$，其中 $L\subseteq\{0,\ldots,k-1\}$、$|L|=s$。用 $\mathbf1_B\in\{0,1\}^n$ 记集合坐标，对 $A$ 取

$$
 f_A(x)=\prod_{\ell\in L}\left(\sum_{i\in A}x_i-\ell\right).
$$

在 $x=\mathbf1_B$ 处，括号中的线性和是 $|A\cap B|$。于是 $A\ne B$ 时该乘积为零，$A=B$ 时为固定的非零数 $\prod_{\ell\in L}(k-\ell)$。所以这些函数限制在家族的点上仍线性无关：线性关系若在每个 $\mathbf1_B$ 处取值，就只留下该点自己的系数。

因为布尔坐标满足 $x_i^a=x_i$（$a\ge1$），任何次数至多 $s$ 的多项式在这一集合上都可换成次数至多 $s$ 的多线性表达。若不使用等势性，直接数这些单项式只能得到 $\sum_{r=0}^s\binom nr$ 的上界。

## 65.2 固定大小以后，把低次项抬到同一层

**引理（定层提升）。** 写 $x_R=\prod_{i\in R}x_i$，$R\subseteq[n]$、$|R|=r\le s\le k$。在 $k$ 元集合的指示向量上有

$$
  \sum_{\substack{S\supseteq R\\|S|=s}}x_S=
                   \binom{k-r}{s-r}x_R.
$$

**证明。** 若 $R\nsubseteq B$，两边在 $\mathbf1_B$ 都为零。若 $R\subseteq B$，左边数的是含 $R$ 的 $s$ 元子集 $S\subseteq B$，只需在 $B\setminus R$ 中再选 $s-r$ 个，所以等于所给二项式系数。

**定理（Ray–Chaudhuri–Wilson 型限额）。** 在以上实数情形，$|\mathcal F|\le\binom ns$。

**证明。** 提升系数在实数上都非零，故所有低次单项式限制到 $k$ 层后，都是恰好 $s$ 次单项式的线性组合。于是 $f_A$ 在该层上的限制属于一个由 $\binom ns$ 个函数张成的空间。既然它们甚至在更小的家族 $\mathcal F$ 上仍线性无关，个数就不超过这个维数上界。

证明只要求实数中能除以提升系数。若把相同的公式搬到特征 $p$ 的域，计数式仍成立，但系数可能恰变成零，则不能直接推出同一个定层维数上界。

## 65.3 等交的情形为什么像 Fisher 不等式

若任两不同集合恰交 $\lambda$ 个点，则 $L=\{\lambda\}$，得到族大小至多 $n$。也可直接用指示向量矩阵看出这一点：Gram 矩阵对角为 $k$，非对角为 $\lambda$，即 $(k-\lambda)I+\lambda J$，其中 $J$ 全为一。因 $k>\lambda\ge0$，矩阵正定，指示向量线性无关。

[有限设计章节](09_double_counting_and_finite_design_obstructions.md)的 Fisher 不等式是用「每对点共同落在哪些区组」的条件约束区组数下界。这里的条件改为「每对区组交多少点」，结论是家族数上界；二者用的矩阵方法相似，但不应把行的相关约束和列的相关约束混为一谈。

## 习题

<div data-mb-exercise="ch65-ex01">

设 $\mathcal F$ 是 $k$ 元集合族，任两不同成员恰交 $\lambda<k$ 个点。分别用分离多项式和 Gram 矩阵给出 $|\mathcal F|\le n$ 的理由。

</div>

<div data-mb-exercise="ch65-ex02">

构造 $s=k$ 时达到上界 $\binom ns$ 的家族，说明允许的交大小有哪些。

</div>

<div data-mb-exercise="ch65-ex03">

在 $4$ 元集合层上，用恰好二次的单项式表达常数一与 $x_i$。哪一步不能照抄到特征三？

</div>

<div data-mb-exercise="ch65-ex04">

若家族成员不一定等大，但每个成员自己的大小都不在 $L$，而任两不同成员交大小在 $L$，用同样的分离法给出相应上界。

</div>

<div data-mb-exercise="ch65-ex05">

设非平凡 $2$-$(v,k,\lambda)$ 设计恰有 $v$ 个区组，$\lambda>0$。用其方阵关联矩阵证明任两不同区组恰交 $\lambda$ 个点。

</div>

[查看本章题解](SOLUTIONS.md#第六十五章)
