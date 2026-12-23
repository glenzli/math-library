# 第十章　正矩阵递推为何只剩一种长期比例

一组互相交换份额的量每一步都由线性关系更新。如果每个新分量都受所有旧分量的正影响，最初哪个分量大通常不会一直保留下来。真正稳定的可能不是绝对数值，而是各分量的比例；总量仍会按一个倍率增长或缩小。找出这个倍率后，将矩阵每一行改成加权平均，便能用最大值和最小值之差直接估计比例的收敛速度。

## 10.1 从逐分量的共同倍率出发

设 $A=(a_{ij})$ 为 $n$ 阶实矩阵，每个条目严格为正。向量的不等号按分量解释。对正向量 $z$，$A z\ge m(z)z$，其中
$$
m(z)=\min_i\frac{(Az)_i}{z_i}.
$$
这个量对 $z$ 的整体缩放不变。把 $z$ 归一化为分量和一，求和可知 $m(z)$ 不超过 $A$ 的最大列和。

**定理 10.1（正矩阵的正特征向量）。** 存在 $\rho>0$、$v>0$、$\ell>0$，满足 $Av=\rho v$、$\ell^{\mathsf T}A=\rho\ell^{\mathsf T}$。$\rho$ 是谱半径，代数重数为一，且其他特征值的模均严格小于 $\rho$。

**证明。** 令 $\rho=\sup_{z>0}m(z)>0$，取分量和一的近极值序列。从闭单纯形的紧性可取收敛子列，其极限 $v\ge0$ 分量和仍为一。逐分量取极限给 $Av\ge\rho v$，又 $Av$ 每项严格为正。若其中有一个不等式严格，则 $A(Av-\rho v)$ 的每项均严格为正。取正向量 $y=Av$ 会有 $Ay>\rho y$，从而 $m(y)>\rho$，矛盾。所以 $Av=\rho v$，并由 $Av>0$ 知 $v>0$。

令 $D=\operatorname{diag}(v_1,\ldots,v_n)$，$P=\rho^{-1}D^{-1}AD$。$P$ 每行和为一且条目严格为正，因此对复向量有 $\|P z\|_\infty\le\|z\|_\infty$，所有特征值模至多一。$P\mathbf1=\mathbf1$，故 $\rho$ 的确是 $A$ 的谱半径。若 $Pz=\lambda z$ 且 $|\lambda|=1$，选 $|z_i|$ 最大处；$i$ 行的加权平均若有同样的最大模，则各 $z_j$ 均有这个模且相位相同。否则三角不等式或取最大模的估计严格。因为每个权都正，$z$ 必为常向量，所以 $\lambda=1$ 且其特征空间恰一维。若另有 Jordan 链，取 $(P-I)u=w\ne0$、$Pw=w$，则 $P^ku=u+kw$，范数发散，与压缩性矛盾。故代数重数也为一。对 $A^{\mathsf T}$ 做同样的存在性论证，因它和 $A$ 有同一特征多项式，得到的正特征值同是谱半径 $\rho$，给出 $\ell$。$\square$

**推论 10.2（逐分量的上下界）。** 对任意 $z>0$，有
$$
\min_i (Az)_i/z_i\le\rho\le\max_i (Az)_i/z_i .
$$
任一端取等恰当 $z$ 是相应的正特征向量。

**证明。** 用 $\ell_i z_i>0$ 作为权重，对这些比值加权平均，所得恰为 $\ell^{\mathsf T}Az/(\ell^{\mathsf T}z)=\rho$。任一端取等要求全体比值等于 $\rho$。$\square$

## 10.2 将递推归一化为加权平均

将 $\ell$ 归一化为 $\ell^{\mathsf T}v=1$，则 $\pi_i=\ell_i v_i$ 为一组和为一的正权重，且 $\pi^{\mathsf T}P=\pi^{\mathsf T}$。对实向量 $z$ 记 $\operatorname{osc}(z)=\max_i z_i-\min_i z_i$。设 $\eta=\min_{ij}P_{ij}>0$，则 $0<n\eta\le1$。

**定理 10.3（比例极限和显式速度）。** 对每个实初值 $x$ 和 $k\ge1$，
$$
\left\|\rho^{-k}D^{-1}A^kx-\mathbf1\,\ell^{\mathsf T}x\right\|_\infty
 \le (1-n\eta)^k\operatorname{osc}(D^{-1}x).
\tag{10.1}
$$
所以 $\rho^{-k}A^k$ 收敛到秩一映射 $v\ell^{\mathsf T}$。若 $x\ge0$ 非零，除以当步各分量之和以后，比例趋于 $v$ 除以其分量和。

**证明。** 若 $n\eta=1$，每一行都均匀平均，振幅一步降为零。否则将 $P$ 写成 $\eta\mathbf1\mathbf1^{\mathsf T}+(1-n\eta)C$，其中 $C$ 是非负的行随机矩阵。第一项只加一个常向量；每个 $Cz$ 的分量是 $z$ 各值的凸组合，故振幅不扩张。因此 $\operatorname{osc}(P^kz)\le(1-n\eta)^k\operatorname{osc}(z)$。又 $\pi^{\mathsf T}P^kz=\pi^{\mathsf T}z$ 始终落在 $P^kz$ 的最大、最小值之间，所以它与每个分量的距离都不超过当步振幅。用 $z=D^{-1}x$ 即得到 (10.1)。逐列应用可得矩阵极限。若 $x\ge0$ 非零，$\ell^{\mathsf T}x>0$，故可再除以总和并得到所述比例。$\square$

## 习题

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 对 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$，求 $\rho,v,\ell$（令 $v_1=v_2=1$），并算 $\rho^{-k}A^k(1,0)^{\mathsf T}$。核对 (10.1) 中的比率。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 对 $A=\begin{pmatrix}1&2\\3&4\end{pmatrix}$，先用 $z=(1,1)^{\mathsf T}$ 估计谱半径，再试 $z=(1,2)^{\mathsf T}$。直接求特征值核对上下界。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 对 $0<\eta\le1/2$ 的矩阵 $P=\begin{pmatrix}1-\eta&\eta\\\eta&1-\eta\end{pmatrix}$，证明振幅收缩估计对每个实向量都取等。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 找一个每行和为一的正矩阵 $P$，使它对欧氏范数不是压缩。为什么这与定理 10.1 的谱结论不冲突？

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 若 $A,B$ 同阶且全正，$a_{ij}\le b_{ij}$ 对所有位置成立且至少一处严格，证明 $\rho(A)<\rho(B)$。

</div>

[查看本章题解](SOLUTIONS.md#第十章)
