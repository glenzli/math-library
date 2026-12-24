# 第二十四章　首行越填越长，特征标怎样留在同一份多项式里

对称群 $S_n$ 随 $n$ 增大，特征标表的行列都会变多。但若一个 Young 图只增长第一行，其他行固定，它在任意排列上的取值不必每次重算。先从若干选定字母上的小表示诱导：只有被排列保住的字母子集参与求迹，而这些子集是一些完整循环。Pieri 规则再把这份容易数出的迹逐层拆开，读出填长首行的单个不可约特征标。

## 24.1　诱导表示的迹由被保住的循环组成

所有表示取复系数，沿用[第十四章](14_frobenius_characteristic_and_schur_characters.md)的记号 $\chi^\lambda$。给定分割 $\lambda\vdash k$，令 $S^\lambda$ 是其不可约表示，对 $n\ge k$ 考虑诱导表示
$$
U_{\lambda,n}=
\operatorname{Ind}_{S_{n-k}\times S_k}^{S_n}(\mathbf1\boxtimes S^\lambda).
\tag{24.1}
$$
$S_0$ 取平凡群，空分割给平凡特征标。记 $X_i(g)$ 为 $g\in S_n$ 的 $i$ 长循环数，包括 $X_1$ 的固定点。另用同名 $X_i$ 作多项式变量，令其权重为 $i$，一个单项式的加权次数是各变量次数乘相应权重之和。多项式 $\binom{X}{j}=X(X-1)\cdots(X-j+1)/j!$，$j=0$ 时为一。

**命题 24.1（从小表示诱导的循环多项式）。** 对每个 $n\ge k$，$U_{\lambda,n}$ 的特征标为
$$
\mathcal I_\lambda(X)=
\sum_{\rho\vdash k}\chi^\lambda(\rho)\prod_{i\ge1}\binom{X_i}{m_i(\rho)}
\tag{24.2}
$$
在循环数上的取值，其中 $m_i(\rho)$ 是分割 $\rho$ 的 $i$ 部分数。右端加权次数至多为 $k$。

**证明。** 诱导空间是按陪集索引的 $S^\lambda$ 副本的直和。陪集 $S_n/(S_{n-k}\times S_k)$ 对应全部 $k$ 元字母子集，作用 $g$ 将这个子集上的副本送到像子集的副本。不被保住的子集不产生对角块，对迹贡献零。若子集被保住，则 $g$ 在相应纤维上作用的迹是其限制在这 $k$ 个字母上的 $\chi^\lambda$ 值；这是因为剩下 $n-k$ 个字母只作用在平凡因子上，识别字母的顺序只改变共轭。一个稳定子集必须取一些完整循环，选出循环型 $\rho$ 恰有 $\prod_i\binom{X_i(g)}{m_i(\rho)}$ 种。相加即 (24.2)。每项加权次数正好至多 $\sum_i i\,m_i(\rho)=k$。

## 24.2　用水平条把诱导特征标拆开

对任一分割 $\mu$，当 $n-|\mu|\ge\mu_1$ 时写
$$
\mu[n]=(n-|\mu|,\mu_1,\mu_2,\ldots),
$$
取零部件可删；空分割的 $\mu_1$ 约定为零。称 $\mu$ 满足 $\mu\preceq\lambda$，若每个 $j\ge1$ 都有 $\lambda_j\ge\mu_j\ge\lambda_{j+1}$，缺失部件以零补齐。这是两排部件交错的条件，不是把 $\preceq$ 用作一般的分割序。

**引理 24.2（诱导系数的填行三角形）。** 若 $n\ge|\lambda|+\lambda_1$，则
$$
\chi_{U_{\lambda,n}}=\sum_{\mu\preceq\lambda}\chi^{\mu[n]} .
\tag{24.3}
$$
每项只出现一次，且除 $\mu=\lambda$ 之外均有 $|\mu|<|\lambda|$。

**证明。** 由[第十四章](14_frobenius_characteristic_and_schur_characters.md)，(24.1) 的 Frobenius 特征等于 $h_{n-k}s_\lambda$。按[第五章](05_schur_basis_and_pieri_rule.md)的 Pieri 规则，结果是全部 $s_\pi$ 的和，其中 $\pi/\lambda$ 是长度 $n-k$ 的水平条。水平条等价于 $\pi_j\ge\lambda_j\ge\pi_{j+1}$：若有 $\pi_{j+1}>\lambda_j$，第 $j,j+1$ 行会同在某一列新增一格；反之若相邻行不可能重复新增列，更不相邻的两行也不可能重复（两行间每行的旧长度不大于上方旧长度，新长度不小于下方新长度）。设 $\mu_j=\pi_{j+1}$，则除 $\pi_1\ge\lambda_1$ 外正是 $\mu\preceq\lambda$。反过来给这样的 $\mu$，因为 $|\mu|\le k$，取 $\pi_1=n-|\mu|\ge n-k\ge\lambda_1$，就构造了合格的 $\pi=\mu[n]$。Pieri 规则的系数为一，且只有每个 $\mu_j=\lambda_j$ 才能有 $|\mu|=k$。由 Frobenius 特征的可逆性得到 (24.3)。

## 24.3　递归消掉较短的尾部

**定理 24.3（填长首行的特征多项式）。** 令 $P_\varnothing=1$，对非空 $\lambda$ 按大小递归定义
$$
P_\lambda=\mathcal I_\lambda
              -\sum_{\substack{\mu\preceq\lambda\\\mu\ne\lambda}}P_\mu .
\tag{24.4}
$$
它是加权次数恰为 $|\lambda|$ 的有理系数多项式，对一切 $n\ge|\lambda|+\lambda_1$ 和 $g\in S_n$，
$$
\chi^{\lambda[n]}(g)=P_\lambda(X_1(g),X_2(g),\ldots).
\tag{24.5}
$$
这种在所有充分大的 $n$ 上同时给同样取值的有限变量多项式是唯一的。

**证明。** 递归只用更小的 $|\mu|$；若 $n$ 已满足 $\lambda$ 的界，则也满足这些 $\mu$ 的界，因为 $|\mu|+\mu_1\le|\lambda|+\lambda_1$。故对大小归纳，将 (24.3) 移项并代 (24.2)，就得到 (24.5)。$\mathcal I_\lambda$ 中 $X_1^k$ 的系数为 $\chi^\lambda(1^k)/k!>0$，来自全由固定点组成的循环型；其他循环型用不出 $k$ 个 $X_1$ 因子，递归减去的项加权次数又更低，故次数恰为 $k$。空分割次数为零。

最后，若两个多项式相减后只用 $X_1,\ldots,X_b$，固定这些变量为任意非负整数 $x_1,\ldots,x_b$。拼出相应数量的短循环，再加一个长度 $L>b$ 的循环；通过令 $L$ 足够大，可以使总字母数落到共同适用范围，却不改变短循环的读数。差多项式因而在全部非负整数格点上为零。按变量数归纳，固定其余坐标看成一元多项式，它有无穷多根，故其各系数在其余格点上全为零；从而差多项式本身零。

例如 $\lambda=(1)$ 时 $\mathcal I_{(1)}=X_1$，移去空尾部便得到 $P_{(1)}=X_1-1$。它来自置换表示减掉一条平凡直线。下一章将在平均多个此类多项式的乘积时，检验张量分解的重数如何稳定下来。

## 习题

<div data-mb-exercise="ch24-ex01">

由 (24.2) 与 (24.4) 求 $P_{(1)},P_{(2)},P_{(1,1)}$，并列明各自的适用 $n$ 范围。

</div>

<div data-mb-exercise="ch24-ex02">

用 $S_3$ 的平凡表示求 $P_{(3)}$。检查在 $n=6$ 时，它在单位排列上的值是多少。

</div>

<div data-mb-exercise="ch24-ex03">

用 $S_3$ 的二维标准表示求 $P_{(2,1)}$，并在 $n=5$ 时对一个三循环加两个固定点的排列求值。

</div>

<div data-mb-exercise="ch24-ex04">

形式上把 $P_{(2)}$ 代入 $S_3$ 的三个循环型，算出每个值。为何这不能当作有一个填长尾部 $(2)$ 的不可约表示在 $S_3$ 上取这些值？

</div>

<div data-mb-exercise="ch24-ex05">

沿固定最后一个字母的嵌入 $S_{n-1}\to S_n$，解释为什么限制特征标对应于把 $X_1$ 改成 $X_1+1$。在 $n\ge5$ 时，用它分解 $S^{(2)[n]}$ 的限制（记号 $(2)[n]$ 是尾部 $(2)$ 的填行分割）。

</div>

[查看本章题解](SOLUTIONS.md#第二十四章)

## 延伸阅读

[Church、Ellenberg 与 Farb 对 FI 模的研究](https://arxiv.org/abs/1204.4533) 把特征多项式推广到多类表示序列。本章仅用诱导与 Pieri 规则证明单个填行 Specht 族的多项式，未调用一般的 FI 稳定定理。
