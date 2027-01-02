# 第一百一十三章　指数型序列的 Hankel 秩与最小递推

有限个互异指数节点的几何序列线性组合具有常系数线性递推结构。由该序列构造的 Hankel 矩阵可通过 Vandermonde 矩阵分解；当矩阵尺寸充分时，其秩等于非零系数的节点数。本章证明节点多项式是最低次首一递推多项式，并说明矩阵秩与最低阶递推之间的关系。

## 113.1 Hankel 矩阵与指数型序列

设给定复数序列 $(s_k)_{k\ge0}$，对正整数 $p,q$ 定义 $p\times q$ 的 Hankel 矩阵
$$
H_{p,q}=(s_{i+j})_{0\le i<p,\ 0\le j<q}.
$$
其每条反对角线上的元素相同。Toeplitz 矩阵的元素依赖行列索引之差，而 Hankel 矩阵的元素依赖索引之和。

考虑具有下列形式的序列
$$
s_k=\sum_{\ell=1}^r c_\ell z_\ell^k,
\qquad k\ge0,
\tag{113.1}
$$
其中 $r\ge1$，复数 $z_1,\ldots,z_r$ 两两不同，且系数 $c_1,\ldots,c_r$ 均非零。允许某个 $z_\ell=0$，约定 $z_\ell^0=1$，因此零节点仍可对首项 $s_0$ 作出贡献。定义评价型 Vandermonde 矩阵
$$
V_{p,r}(z)=(z_\ell^i)_{0\le i<p,\ 1\le\ell\le r}.
$$
因节点互异，若 $p\ge r$，前 $r$ 行组成可逆 Vandermonde 方阵，故整个矩阵列满秩；若 $p<r$，取任意 $p$ 个节点对应的列得到可逆的 $p$ 阶 Vandermonde 方阵，故整个矩阵行满秩。因此 $\operatorname{rank}V_{p,r}(z)=\min(p,r)$。

## 113.2 Vandermonde 分解与 Hankel 矩阵的秩

**定理 113.1（Hankel 矩阵的 Vandermonde 分解与秩）。** 对 (113.1) 的节点与系数，有
$$
H_{p,q}=V_{p,r}(z)\operatorname{diag}(c_1,\ldots,c_r)V_{q,r}(z)^\top.
\tag{113.2}
$$
因此 $\operatorname{rank}H_{p,q}\le r$；若 $p,q\ge r$，则 $\operatorname{rank}H_{p,q}=r$，且
$$
\det H_{r,r}
=\left(\prod_{\ell=1}^r c_\ell\right)
\prod_{1\le i<j\le r}(z_j-z_i)^2\ne0.
\tag{113.3}
$$

**证明。** (113.2) 右端矩阵的第 $(i,j)$ 个元素为 $\sum_\ell c_\ell z_\ell^i z_\ell^j=s_{i+j}$，故分解成立。秩上界由中间因子的阶数 $r$ 得到。若 $p,q\ge r$，左 Vandermonde 因子表示从 $\mathbb C^r$ 到 $\mathbb C^p$ 的单射，右转置因子表示从 $\mathbb C^q$ 到 $\mathbb C^r$ 的满射，对角因子可逆。故复合的秩为 $r$。对于 $p=q=r$，两个 Vandermonde 方阵的行列式相同，由第六十九章的行列式公式，对 (113.2) 取行列式即得 (113.3)。$\square$

右因子采用普通转置而非共轭转置，所以即使节点均为实数，若系数可为负，Hankel 矩阵也不一定正半定。对于复数，行列式公式中的节点差因子为平方而非模平方。秩结论不以正定性为前提。若仅有一侧的尺寸足够，仍可精确求秩：当 $q\ge r$ 时，右转置因子满射、对角因子可逆，故 (113.2) 的像等于左因子的像，得到 $\operatorname{rank}H_{p,q}=\min(p,r)$；当 $p\ge r$ 时由转置论证得 $\operatorname{rank}H_{p,q}=\min(q,r)$。若两侧尺寸均小于 $r$，则只能由此得到秩上界，可能出现系数抵消。

## 113.3 节点多项式与最低阶递推

定义节点多项式
$$
P(t)=\prod_{\ell=1}^r(t-z_\ell)
=t^r+a_{r-1}t^{r-1}+\cdots+a_0.
$$
令 $a_r=1$。由 $P(z_\ell)=0$，对每个 $k\ge0$，
$$
\begin{aligned}
\sum_{j=0}^r a_j s_{k+j}
&=\sum_{\ell=1}^r c_\ell z_\ell^k
\left(\sum_{j=0}^r a_j z_\ell^j\right)\\
&=\sum_{\ell=1}^r c_\ell z_\ell^k P(z_\ell)=0.
\end{aligned}
$$
所以序列满足由首一多项式确定的递推
$$
s_{k+r}=-\sum_{j=0}^{r-1}a_j s_{k+j}
\qquad(k\ge0).
\tag{113.4}
$$
对于零节点，仍有 $z_\ell^k z_\ell^j=z_\ell^{k+j}$（包含 $k=j=0$ 时的约定），故上述推导同样适用。

**命题 113.2（最低阶递推）。** 若非零多项式 $Q(t)=\sum_{j=0}^d q_jt^j$ 满足
$$
\sum_{j=0}^d q_js_{k+j}=0\qquad(k\ge0),
$$
则 $Q$ 被 $P$ 整除。特别地，不存在阶数小于 $r$ 的非零常系数线性递推，而 $P$ 是唯一的最低次首一递推多项式。

**证明。** 对每个 $0\le k<r$，将 (113.1) 代入所给递推，得到
$$
\sum_{\ell=1}^r z_\ell^k c_\ell Q(z_\ell)=0.
$$
将这 $r$ 个等式合并，其系数矩阵是可逆 $V_{r,r}(z)$，故 $c_\ell Q(z_\ell)=0$ 对每个 $\ell$ 成立。由于各 $c_\ell$ 非零，所以 $Q(z_\ell)=0$。这些节点两两不同，故 $Q$ 被全部线性因子的乘积 $P$ 整除。因 $P$ 自身满足递推多项式条件，且次数为 $r$，即得最低阶和首一唯一性。$\square$

上述证明仅需递推关系在起始的 $r$ 个移位处成立即可推出各节点处多项式为零；反之，若 $P$ 整除 $Q$，则 $Q(z_\ell)=0$ 对全部节点成立，直接代入 (113.1) 即知递推关系在所有 $k\ge0$ 上成立。因此在本章模型及互异节点、系数非零假设下，起始的这 $r$ 个移位条件与整个无限序列上的递推条件等价。

## 113.4 二节点序列的秩与递推计算

令 $s_k=3\cdot1^k+2^k$。前五项为 $4,5,7,11,19$。于是
$$
H_{2,2}=\begin{pmatrix}4&5\\5&7\end{pmatrix},\qquad
\det H_{2,2}=28-25=3.
$$
由 (113.3)，亦得 $3\cdot1\cdot(2-1)^2=3$。节点多项式为
$$
P(t)=(t-1)(t-2)=t^2-3t+2,
$$
所以 $s_{k+2}=3s_{k+1}-2s_k$。例如 $3\cdot5-2\cdot4=7$，$3\cdot7-2\cdot5=11$。最低递推阶数为二。下一章研究由有限样本及递推多项式反求节点与系数。

## 习题

<div data-mb-exercise="ch113-ex01">

**113.1** 对序列 $s_k=3\cdot1^k+2^k$，计算 $s_0$ 至 $s_4$、二阶 Hankel 方阵的行列式，并由节点多项式写出最低阶递推。

</div>

<div data-mb-exercise="ch113-ex02">

**113.2** 对序列 $s_k=4\cdot0^k$（约定 $0^0=1$），写出前三项和 $H_{2,2}$，确定其秩与最低阶递推，说明零节点为何不破坏一般结论。

</div>

<div data-mb-exercise="ch113-ex03">

**113.3** 对 $s_k=1^k-2^k$，计算前三项、$H_{2,2}$ 及其行列式，并判断这个实对称 Hankel 矩阵是否正半定。

</div>

<div data-mb-exercise="ch113-ex04">

**113.4** 仍取 113.3 的序列，计算 $H_{1,1}$、$H_{1,2}$ 的秩，与 $H_{2,2}$ 的秩比较，解释为何定理 113.1 中尺寸 $p,q\ge r$ 的条件有意义。

</div>

<div data-mb-exercise="ch113-ex05">

**113.5** 对任意满足 (113.1) 的 $r$ 节点序列，设一个次数不超过 $r$ 的非零多项式构成递推。证明其必须是节点多项式 $P$ 的一个非零常数倍，并解释最低次首一递推的唯一性。

</div>
