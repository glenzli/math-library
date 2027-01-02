# 第一百六十七章　von Neumann 迹不等式及其取等条件

固定两个同型矩阵的奇异值，考察左右奇异向量与 Frobenius 内积的最优匹配。本章将问题归结为非负矩阵的行列和约束，并通过有限和的差分分解证明 von Neumann 迹不等式。我们还将讨论非退化奇异值条件下何时取等，给出相应的奇异向量取等条件。

## 167.1 双次随机矩阵的加权和

设 $a_1\ge\cdots\ge a_r\ge0$、$b_1\ge\cdots\ge b_r\ge0$ 为两组非负非增数列。若矩阵 $M=(m_{ij})\in\mathbb R^{r\times r}$ 的元素非负，且每一行及每一列的元素和均不大于1，则称它为双次随机矩阵（doubly substochastic）。

**引理 167.1（双次随机矩阵的加权和）。** 对以上数据，
$$
\sum_{i,j=1}^r a_i b_j m_{ij}\le\sum_{i=1}^r a_i b_i.
\tag{167.1}
$$
若两序列均严格递减且末项严格正，取等当且仅当 $M=I_r$。

**证明。** 令 $a_{r+1}=b_{r+1}=0$，记非负差分 $\alpha_k=a_k-a_{k+1}$、$\beta_\ell=b_\ell-b_{\ell+1}$。于是 $a_i=\sum_{k=i}^r\alpha_k$、$b_j=\sum_{\ell=j}^r\beta_\ell$。交换有限求和顺序得到
$$
\sum_{i,j=1}^r a_i b_j m_{ij}
=\sum_{k,\ell=1}^r\alpha_k\beta_\ell
\sum_{i\le k,\ j\le\ell}m_{ij}.
$$
矩形区域内的和既不超过其 $k$ 行的总和 $k$，也不超过其 $\ell$ 列的总和 $\ell$，所以不超过 $\min(k,\ell)$。于是
$$
\sum_{i,j=1}^r a_i b_j m_{ij}
\le\sum_{k,\ell=1}^r\alpha_k\beta_\ell\min(k,\ell)
=\sum_{i=1}^r a_i b_i.
$$
最后一个等号由 $\min(k,\ell)=\sum_{i\le k,\ i\le\ell}1$ 再交换有限求和次序得到。两边之差等于 $\sum_{k,\ell=1}^{r}\alpha_k\beta_\ell(\min(k,\ell)-\sum_{i\le k,\ j\le\ell}m_{ij})$，其中每项非负。因此一般非增非负序列下，取等的充要条件是对每一对满足 $\alpha_k\beta_\ell>0$ 的指标，该矩形和恰等于 $\min(k,\ell)$。此判据允许某些差分为零。

若两数列严格递减且末项为正，则每个 $\alpha_k,\beta_\ell$ 严格正，因此取等时每个矩形和必须恰达到其上界。特别对 $k=\ell=1$，有 $m_{11}=1$；由非负性和第一行、第一列和不超过1，其他第一行、第一列元素必零。若前 $k-1$ 个对角元素都等于1且对应行列其余元素全零，则前 $k\times k$ 子矩形之和为 $k-1+m_{kk}$，由等于 $k$ 知 $m_{kk}=1$，从而该行及该列的其余元素均为零。归纳得 $M=I_r$。反向显然。$\square$

上述差分分解不要求 $M$ 的行列和均为1，也不依赖双随机矩阵的排列矩阵凸分解。行列和不超过1的条件适用于下文的奇异向量投影系数。

## 167.2 奇异向量的内积与迹不等式

令 $A,B\in\mathbb C^{m\times n}$，其中 $m,n\ge1$，$r=\min(m,n)$。写奇异值分解（按非增序排列，必要时保留零项）
$$
A=\sum_{i=1}^r a_i u_i v_i^*,\qquad
B=\sum_{j=1}^r b_j p_j q_j^*.
$$
每组左奇异向量 $u_i,p_j$ 在 $\mathbb C^m$ 中分别正交归一；每组右奇异向量 $v_i,q_j$ 在 $\mathbb C^n$ 中分别正交归一。Frobenius 内积的迹表示展开为
$$
\operatorname{tr}(A^*B)
=\sum_{i,j=1}^r a_i b_j(u_i^*p_j)(q_j^*v_i).
\tag{167.2}
$$
这里 $A^*B$ 是 $n\times n$ 矩阵，展开后的每项来自秩一矩阵的迹，因此索引 $i,j$ 分别属于两组奇异分解。

**定理 167.2（von Neumann 迹不等式）。** 对任意同型复矩阵 $A,B$，
$$
\big|\operatorname{tr}(A^*B)\big|
\le\sum_{i=1}^r\sigma_i(A)\sigma_i(B),
\tag{167.3}
$$
其中奇异值均按非增序排列。实矩阵得到相同结论，只需将伴随换成转置。

**证明。** 在 (167.2) 中取
$$
m_{ij}=|u_i^*p_j|\ |q_j^*v_i|\ge0.
$$
对固定 $i$，由 Cauchy–Schwarz 不等式及两组奇异向量的正交归一性，
$$
\sum_j m_{ij}
\le
\left(\sum_j |u_i^*p_j|^2\right)^{1/2}
\left(\sum_j |q_j^*v_i|^2\right)^{1/2}
\le1.
$$
最后一步是正交投影的 Bessel 不等式：$u_i,v_i$ 为单位向量，各自对一组正交归一向量的投影系数平方和至多1。类似地对固定 $j$ 交换两组奇异向量，得到 $\sum_i m_{ij}\le1$。所以 $M=(m_{ij})$ 双次随机。再由三角不等式与引理167.1，
$$
|\operatorname{tr}(A^*B)|
\le\sum_{i,j}a_i b_j m_{ij}
\le\sum_i a_i b_i.
$$
这就是 (167.3)。$\square$

## 167.3 非退化奇异值的取等条件

当两矩阵共享成对奇异向量并按对应奇异值大小排列时，取 $B=\sum_i b_i u_i v_i^*$，(167.2) 中非对角项为零且对角项为 $a_i b_i$，故不等式确能达到。如果再将 $B$ 乘以同一模为1的复数，迹内积的绝对值不变，仍达到上界。

**命题 167.3（非退化奇异值的取等刻画）。** 若 $a_1>\cdots>a_r>0$ 且 $b_1>\cdots>b_r>0$，固定 $A$ 的上述奇异向量组，则 (167.3) 取等当且仅当存在复数 $\zeta$ 满足 $|\zeta|=1$ 使
$$
B=\zeta\sum_{i=1}^r b_i u_i v_i^*.
$$

**证明。** 充分性由上文的构造可知。设 (167.3) 取等，则定理167.2中的两个上界均取等。由严格递减且末项正，引理167.1给出 $M=I_r$。特别 $m_{ii}=|u_i^*p_i|\ |q_i^*v_i|=1$，而两个因子均不超过1，故每个因子均等于1。单位向量的 Cauchy–Schwarz 取等条件给 $p_i=\xi_i u_i$、$q_i=\eta_i v_i$，其中 $|\xi_i|=|\eta_i|=1$。所以
$$
B=\sum_i b_i\xi_i\overline{\eta_i}u_i v_i^*,\qquad
\operatorname{tr}(A^*B)=\sum_i a_i b_i\xi_i\overline{\eta_i}.
$$
因为所有 $a_i b_i$ 严格正，复数和的三角不等式取等要求各个非零项具有同一相位，即所有 $\xi_i\overline{\eta_i}$ 相同，记为 $\zeta$，即得结论。$\square$

有重奇异值或零奇异值时，严格递减条件不再成立，取等矩阵在重奇异值对应子空间中可能具有额外自由度。例如当 $A=I$ 时，任意正半定 $B$ 都能取等，而其特征向量不必与指定的标准坐标基相同。因此不能把命题167.3的取等刻画直接推广到退化情形。

## 167.4 固定奇异值的最优内积与距离

固定 $A$ 及递减非负序列 $b_i$，令 $B$ 遍历具有这些奇异值的全部同型矩阵。由定理167.2，
$$
\max_B\operatorname{Re}\operatorname{tr}(A^*B)
=\sum_i a_i b_i,
$$
因为上界可由 $A$ 的奇异向量构造达到。于是利用 Frobenius 距离平方的展开
$$
\|A-B\|_F^2=\sum_i a_i^2+\sum_i b_i^2
-2\operatorname{Re}\operatorname{tr}(A^*B),
$$
由此得到
$$
\min_B\|A-B\|_F^2=\sum_i(a_i-b_i)^2.
$$
这说明如果另一个矩阵的奇异值已经确定，将其左右奇异向量分别与 $A$ 的对应奇异向量对齐可使 Frobenius 距离达到最小值；若非退化，实部最大还要求统一相位为1。第19章的低秩最优逼近可以看成与此相关的特殊优化，只不过其中允许优化若干奇异值本身。

## 习题

<div data-mb-exercise="ch167-ex01">

**167.1** 对 $a=(4,2),b=(3,1)$ 与 $M=\begin{pmatrix}1/2&1/4\\1/2&1/2\end{pmatrix}$，验证双次随机条件，计算加权和及引理167.1上界。

</div>

<div data-mb-exercise="ch167-ex02">

**167.2** 设 $A=\operatorname{diag}(5,2)$，$B=\operatorname{diag}(-3,4)$，求 $|\operatorname{tr}(A^*B)|$ 及奇异值上界，并构造保持 $B$ 奇异值而达到上界的矩阵。

</div>

<div data-mb-exercise="ch167-ex03">

**167.3** 对秩一矩阵 $A=uv^*,B=pq^*$，直接验证迹公式并用向量 Cauchy–Schwarz 不等式证明迹不等式，讨论两矩阵均非零时的取等条件。

</div>

<div data-mb-exercise="ch167-ex04">

**167.4** 给 $A=\operatorname{diag}(7,3,1)$ 和指定奇异值 $b=(5,4,0)$，求具有这些奇异值的矩阵与 $A$ 的最小 Frobenius 距离平方，并给出一个最优矩阵。

</div>

<div data-mb-exercise="ch167-ex05">

**167.5** 证明 $|\operatorname{tr}(A^*B)|\le\|A\|_F\|B\|_F$ 也可由 (167.3) 和数列 Cauchy–Schwarz 不等式推出，并说明此界与奇异值匹配上界相比何时严格较弱。

</div>
