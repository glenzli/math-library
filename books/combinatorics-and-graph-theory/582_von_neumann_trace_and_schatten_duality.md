# 第五百八十二章　von Neumann 迹不等式与 Schatten 范数：怎样用奇异值比较非对称矩阵的内积？

上一章证明了对称矩阵最大谱和的变分公式，而在一般矩阵中，行列空间可以不同，也可能根本没有实特征值可供排序。代替特征值的是非负的奇异值，它们描述线性映射沿正交输入输出方向的大小。若把矩阵嵌入一个更大的实对称分块矩阵，Ky Fan 变分原理就能直接约束任意正交方向对之间的双线性能量，再进一步得到两个矩阵的迹内积不能超过其奇异值的同序乘积和。本章证明这一 von Neumann 迹不等式，并将其转化为 Schatten 范数的对偶公式和三角不等式，连接主序、矩阵内积及可分向量范数。

## 582.1 对称膨胀与奇异值谱

设 $M\in\mathbb R^{m\times n}$（$m,n\ge1$），令 $r=\min(m,n)$。写其奇异值分解
$$
 M=\sum_{i=1}^r\sigma_i(M)u_i v_i^{\mathsf T},
 \qquad \sigma_1(M)\ge\cdots\ge\sigma_r(M)\ge0,
$$
其中 $u_i\in\mathbb R^m$、$v_i\in\mathbb R^n$ 分别为正交单位向量组。定义对称膨胀
$$
 H(M)=\begin{pmatrix}0&M\\M^{\mathsf T}&0\end{pmatrix}.
$$
对每个奇异方向有 $Mv_i=\sigma_i u_i$、$M^{\mathsf T}u_i=\sigma_i v_i$，所以 $(u_i,v_i)/\sqrt2$ 和 $(u_i,-v_i)/\sqrt2$ 分别是特征值为 $\sigma_i,-\sigma_i$ 的单位特征向量；不同下标及两个符号之间都正交。若 $m\ne n$，其余维度由较大空间的未使用正交方向补齐，特征值为零。因而 $H(M)$ 的最大的 $r$ 个特征值恰为 $\sigma_1(M),\dots,\sigma_r(M)$，包括必要的零值。

**定理 582.1（奇异值的 Ky Fan 变分原理）**　对 $1\le k\le r$ 有
$$
 \sum_{i=1}^k\sigma_i(M)
 =\max_{\substack{U^{\mathsf T}U=I_k\\V^{\mathsf T}V=I_k}}
       \operatorname{tr}(U^{\mathsf T}MV),
 \qquad U\in\mathbb R^{m\times k},\ V\in\mathbb R^{n\times k}. \tag{582.1}
$$

**证明**　对任意候选 $U,V$，列向量 $z_i=(u_i,v_i)/\sqrt2$ 是正交单位组，因为各边列向量正交。并且
$$
 z_i^{\mathsf T}H(M)z_i=u_i^{\mathsf T}Mv_i.
$$
对这些 $k$ 个向量用上一章的 Ky Fan 变分公式，得所有右端候选值都不超过 $H(M)$ 的前 $k$ 个特征值之和，即原矩阵前 $k$ 个奇异值之和。而取前 $k$ 个对应奇异向量作为列，右端每项为 $\sigma_i(M)$，达到上界。证毕。

特别地，对任意正交方向对 $u_i,v_i$，若将 $v_i$ 乘以适当的正负号，仍然形成正交单位组，由式（582.1）得到
$$
 \sum_{i=1}^k |u_i^{\mathsf T} M v_i|\le \sum_{i=1}^k\sigma_i(M).
$$

## 582.2 迹内积的奇异值上界

给同形状实矩阵 $A,B\in\mathbb R^{m\times n}$，用 Frobenius 内积
$$
 \langle A,B\rangle=\operatorname{tr}(A^{\mathsf T}B)=\sum_{ij}a_{ij}b_{ij}.
$$

**定理 582.2（von Neumann 迹不等式）**　有
$$
 |\operatorname{tr}(A^{\mathsf T}B)|
 \le\sum_{i=1}^r \sigma_i(A)\sigma_i(B). \tag{582.2}
$$

**证明**　取 $A$ 的奇异值分解 $A=\sum_i a_i u_i v_i^{\mathsf T}$，$a_i=\sigma_i(A)$ 按不增序排列。则
$$
 |\langle A,B\rangle|\le\sum_{i=1}^r a_i|u_i^{\mathsf T}Bv_i|.
$$
令 $c_i=|u_i^{\mathsf T}Bv_i|$。由上一节的符号调整结论，任意前 $k$ 项的和均满足
$$
 \sum_{i=1}^k c_i\le\sum_{i=1}^k\sigma_i(B).
$$
不要求 $c_i$ 已经排序。令 $a_{r+1}=0$，因 $a_i-a_{i+1}\ge0$，离散分部求和给
$$
 \begin{aligned}
 \sum_{i=1}^r a_i c_i
 &=\sum_{k=1}^r(a_k-a_{k+1})\sum_{i=1}^k c_i\\
 &\le\sum_{k=1}^r(a_k-a_{k+1})\sum_{i=1}^k\sigma_i(B)
 =\sum_{i=1}^r a_i\sigma_i(B).
 \end{aligned}
$$
证明不等式。证毕。

当两个矩阵共享对应的左、右奇异方向且奇异值都按同样顺序排列时，内积每项正好为 $\sigma_i(A)\sigma_i(B)$，所以达到上界。若 $B$ 整体取相反数，则也能达到绝对值上界。此处仅给一种明确的取等情形，不宣称涵盖重根及零奇异值导致的所有等号情况。

## 582.3 Schatten 范数和对偶

对 $1\le p<\infty$ 定义
$$
 \|A\|_{S_p}=\left(\sum_i\sigma_i(A)^p\right)^{1/p},
 \qquad
 \|A\|_{S_\infty}=\sigma_1(A).
$$
其中 $p=2$ 等于通常的 Frobenius 范数，因为 $\sum_i\sigma_i^2=\operatorname{tr}(A^{\mathsf T}A)$；$p=1$ 称核范数，$p=\infty$ 为欧氏算子范数。

设对偶指数 $p,q$ 满足 $1/p+1/q=1$，约定 $1/\infty=0$。

**定理 582.3（迹内积的 Schatten 对偶性）**　对于任意 $A\in\mathbb R^{m\times n}$，
$$
 \|A\|_{S_p}
 =\max_{\|B\|_{S_q}\le1}|\langle A,B\rangle|. \tag{582.3}
$$
特别地，每个 $S_p$ 定义一个范数，具有三角不等式。

**证明**　迹不等式及普通有限向量 Hölder 不等式给 $|\langle A,B\rangle|\le\|A\|_{S_p}\|B\|_{S_q}$，于是右端不超过左端。若 $A=0$，两端自动为零。若 $A\ne0$，取其奇异分解，构造共享同一奇异方向的 $B=\sum_i b_i u_i v_i^{\mathsf T}$。

对 $1<p<\infty$，选择 $b_i=\sigma_i(A)^{p-1}/\|A\|_{S_p}^{p-1}$。因为 $(p-1)q=p$，有 $\sum_i b_i^q=1$。而
$$
 \langle A,B\rangle=\sum_i\sigma_i(A)b_i
 =\frac{\sum_i\sigma_i(A)^p}{\|A\|_{S_p}^{p-1}}=\|A\|_{S_p}.
$$
对 $p=1,q=\infty$，取所有 $b_i=1$，其最大奇异值为 1，内积为 $\sum_i\sigma_i(A)$；对 $p=\infty,q=1$，令 $b_1=1$、其余为 0，核范数为 1，内积为 $\sigma_1(A)$。故每种情形都达到式（582.3）的右端。

同形状矩阵 $A,C$ 的和由该对偶公式得
$$
 \begin{aligned}
 \|A+C\|_{S_p}
 &=\max_{\|B\|_{S_q}\le1}|\langle A+C,B\rangle|\\
 &\le\max_{\|B\|_{S_q}\le1}(|\langle A,B\rangle|+|\langle C,B\rangle|)\\
 &\le\|A\|_{S_p}+\|C\|_{S_p}.
 \end{aligned}
$$
非负性、正定性及齐次性由奇异值定义直接得到，故全部为范数。证毕。

## 582.4 部分奇异值和也给范数

由定理 582.1，$K_k(A)=\sum_{i=1}^k\sigma_i(A)$ 是一族线性泛函的最大值。因此
$$
 K_k(A+C)\le K_k(A)+K_k(C).
$$
非负性等其他范数条件同样由奇异值定义可得，所以称 $K_k$ 为 Ky Fan $k$ 范数；$K_1=S_\infty$、$K_r=S_1$。也即对于任意同形状矩阵有弱主序形式
$$
 \sum_{i=1}^k\sigma_i(A+C)
 \le\sum_{i=1}^k(\sigma_i(A)+\sigma_i(C))
 \quad\text{对每个 }k.
$$
之所以称为弱主序，是因为核范数三角不等式在最后一项通常也可能严格，并不像实对称矩阵特征值的总和那样由迹保证相等。

## 582.5 习题

<div data-mb-exercise="ch582-ex01">

若实矩阵的奇异值为 $(5,2,0)$，计算 $\|A\|_{S_1},\|A\|_{S_2},\|A\|_{S_\infty}$ 三种 Schatten 范数以及 $K_2(A)$。

</div>

<div data-mb-exercise="ch582-ex02">

取 $A=\operatorname{diag}(3,1)$、$B=\operatorname{diag}(1,2)$。计算迹内积和定理 582.2 的上界，并给出一个与 $B$ 奇异值相同、能使内积等于该上界的矩阵。

</div>

<div data-mb-exercise="ch582-ex03">

对任意非零秩一实矩阵 $A=uv^{\mathsf T}$，证明所有 $1\le p\le\infty$ 的 Schatten 范数都等于 $\|u\|\|v\|$。

</div>

<div data-mb-exercise="ch582-ex04">

设 $A$ 的奇异值为 $(4,2)$，奇异方向已知。构造一个 $S_2$ 范数不超过 1 的矩阵 $B$，使迹内积正好等于 $\|A\|_{S_2}$。

</div>

<div data-mb-exercise="ch582-ex05">

给定 $A=\operatorname{diag}(3,0)$、$B=\operatorname{diag}(-3,0)$，验证奇异值的弱主序不等式并说明其最后一个前缀和为何可能严格。

</div>
