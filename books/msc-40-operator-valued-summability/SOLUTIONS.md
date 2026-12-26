# 习题解答

## 第一章　怎样判断算子矩阵传递极限

<div data-mb-solution="operator-summability-01-01-answer" data-mb-for="operator-summability-01-01">

**1.1** 对任意有限集合 $F$ 和模长至多一的输入，三角不等式给 $\left|\sum_{k\in F} a_{n,k}x_k\right|\le\sum_{k\in F}|a_{n,k}|$。对非零条目取 $x_k=\overline{a_{n,k}}/|a_{n,k}|$，对零条目取 $x_k=0$，就可达到这个上界。实数情形用符号函数也是同一个选择。令有限集合增大，得 $D_n=\sum_k |a_{n,k}|$，包括和为无穷的情形。以 $B=I$ 使用定理 1.2，条件依次为 $\sup_n\sum_k|a_{n,k}|<\infty$，每个固定 $k$ 有 $a_{n,k}\to0$，以及 $\sum_k a_{n,k}\to1$。第一项已经保证每行的标量级数绝对收敛。

</div>

<div data-mb-solution="operator-summability-01-02-answer" data-mb-for="operator-summability-01-02">

**1.2** 第 $n$ 行的非零算子为 $A_{n,n}=A_{n,2n}=I/2$。对范数各不超过一的两个向量，其平均的范数至多一。取两者都是同一个单位向量即可达到一，故每行 $D_n=1$。任一固定列 $k$ 在 $n>k$ 后全为零，每行算子和又是 $I$。定理 1.2 因此适用，给出正则性。

</div>

<div data-mb-solution="operator-summability-01-03-answer" data-mb-for="operator-summability-01-03">

**1.3** 对 $y_n=x_1$，有 $D_n=1$、行算子和为 $I$，但是第一列一直为 $I$。取 $x_1=1$、$x_k=0$（$k>1$），输入趋于零而输出恒为一。

对 $y_n=2x_n$，有 $D_n=2$，固定列最终为零，但行算子和等于 $2I$。输入恒为一时，所得的输出恒为二。

对 $y_n=n(x_n-x_{n+1})$，固定列仍最终为零，各行算子和都等于目标 $B=0$。取这两个位置的输入为 $1,-1$ 得 $D_n=2n$，所以第一项失效。收敛输入 $x_k=(-1)^k/\sqrt{k}$ 趋于零，而输出的绝对值等于 $\sqrt{n}+n/\sqrt{n+1}$，发散到无穷。

</div>

<div data-mb-solution="operator-summability-01-04-answer" data-mb-for="operator-summability-01-04">

**1.4** 对每个固定 $u\in\ell^2$，有 $\|R_nu\|=|u_n|\to0$，所以第一列强趋零。对每个 $k\ge2$，第 $k$ 列仅在 $n=k-1$ 的行可能非零。由 $\|R_n\|=1$，有 $D_n\le2$，各行算子和 $I+R_n$ 强趋于 $I$。所以变换正则。另一方面，$R_ne_n=e_1$，故第一列的算子范数始终为一，行算子和与 $I$ 的算子范数距离也始终为一。

</div>

<div data-mb-solution="operator-summability-01-05-answer" data-mb-for="operator-summability-01-05">

**1.5** 对任意有限 $F$，正交性给

$$
\left\|\sum_{k\in F} k^{-1}u_k e_k\right\|^2
=\sum_{k\in F}k^{-2}|u_k|^2
\le\sum_{k\in F}k^{-2}
\qquad (|u_k|\le1).
$$

取有限集合上的各输入均为一，再让集合增至全体正整数，得到 $D=(\sum_{k\ge1}k^{-2})^{1/2}$。每项算子的范数却为 $1/k$，和为无穷。若 $\sup_k|u_k|\le M$，则第 $p$ 至第 $q$ 项组成的尾和的范数平方至多为 $M^2\sum_{k\ge p}k^{-2}$。这一上界随 $p$ 趋于无穷而趋零，所以任意有界输入均在这行给出 $\ell^2$ 中的收敛级数。

</div>

## 第二章　正交方向怎样改变行范数与收敛

<div data-mb-solution="operator-summability-02-01-answer" data-mb-for="operator-summability-02-01">

**2.1** 正交性给 $\|m_n^{-1/2}\sum_{j=1}^{m_n}P_jx_{n+j}\|\le1$，其中各 $\|x_k\|\le1$，故 $D_n\le2$。取 $x_{n+j}=e_j$ 和 $x_n=m_n^{-1/2}\sum_{j=1}^{m_n}e_j$，两部分输出相同且范数都是一，故 $D_n=2$。对任何固定列 $k$，当 $n>k$ 时它已不参与求和。行算子和为

$$
I+m_n^{-1/2}\sum_{j=1}^{m_n}P_j.
$$

若 $m_n\to\infty$，其与 $I$ 的算子范数距离 $m_n^{-1/2}$ 趋零。反之，若行算子和强趋于 $I$，作用于 $e_1$ 给 $m_n^{-1/2}e_1\to0$，因此 $m_n\to\infty$。由定理 1.2，这恰好刻画正则性。

</div>

<div data-mb-solution="operator-summability-02-02-answer" data-mb-for="operator-summability-02-02">

**2.2** 每块有限长，沿输入数列向后走时块编号 $j$ 趋于无穷，故 $|x_k|=1/j\to0$。第 $j$ 块内每项输出为 $(2j^2)^{-1}e_j$，整块的输出为 $j^{-1}e_j$。第一行的输出因而是 $v=(1/j)_{j\ge1}\in c_0$。若部分和停在第 $J$ 块，较早的坐标已与 $v$ 相等，第 $J$ 坐标的误差至多 $1/J$，更晚的坐标误差也至多 $1/J$。这验证了部分和在上确界范数中收敛。所有其余行的输出都是零，故输出数列 $(v,0,0,\ldots)$ 在 $c_0$ 的范数意义下趋于零。

</div>

<div data-mb-solution="operator-summability-02-03-answer" data-mb-for="operator-summability-02-03">

**2.3** 将 $y_n-u$ 写成 $(x_n-u)+(x_{n+1})_1e_n$。反三角不等式给

$$
\big|\|y_n-u\|-|(x_{n+1})_1|\big|\le\|x_n-u\|.
$$

右边趋于零，坐标泛函的连续性又给 $(x_{n+1})_1\to u_1$。故 $\|y_n-u\|\to|u_1|$，正确传递的范数极限恰好是第一坐标为零的向量。

</div>

<div data-mb-solution="operator-summability-02-04-answer" data-mb-for="operator-summability-02-04">

**2.4** 固定 $n$，设 $J$ 是 $C$ 的第 $n$ 行的非零位置集合。对每个 $j\in J$，令 $K_j$ 为 $A$ 的第 $j$ 行的非零位置集合。若 $k\notin\bigcup_{j\in J} K_j$，则 $(CA)_{n,k}=0$。这个并集是有限集，因此可交换有限求和，得到

$$
\sum_k(CA)_{n,k}x_k
=\sum_{j\in J} C_{n,j}\left(\sum_{k\in K_j} A_{j,k}x_k\right).
$$

若 $x_k\to u$，括号定义的数列 $y_j$ 由 $A$ 的性质趋于 $Bu$。再对收敛输入 $y$ 应用 $C$ 的性质，右端随 $n\to\infty$ 趋向 $D(Bu)$。

</div>

<div data-mb-solution="operator-summability-02-05-answer" data-mb-for="operator-summability-02-05">

**2.5** 令 $z=\widetilde x-x$，则 $z\in c_0(X)$。由引理 1.1 的行尾估计，每个 $S_nz$ 都存在。把这个收敛级数与本来存在的 $S_nx$ 相加，得到 $\widetilde x$ 逐行可求和，且 $S_n\widetilde x-S_nx=S_nz$。要估计后者，取 $D=\sup_nD_n<\infty$，对任意 $N$ 写

$$
\|S_nz\|\le\sum_{k=1}^N\|A_{n,k}z_k\|+D\sup_{k>N}\|z_k\|.
$$

固定 $N$ 后，第一项由每个固定列的强收敛性而趋零。再令 $N\to\infty$，第二项也趋零，故两输出之差趋零。

</div>
