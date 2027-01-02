# 第一百八十六章　完全正线性映射、Choi 判据与 Kraus 表示

正线性映射保持矩阵的半正定性，但未必在任意分块矩阵空间上的逐块线性扩张中保持半正定性。完全正性要求所有这类扩张均为正映射，并可在有限维情形由一个显式矩阵的半正定性刻画。本章建立完全正性的有限检验准则，证明合同和表示的存在性及最小项数，并导出关于非 Hermitian 矩阵的 Schwarz 不等式。

## 186.1 分块扩张与完全正性

设 $\Phi:M_n(\mathbb C)\to M_m(\mathbb C)$ 为复线性映射。对于整数 $k\ge1$，在 $k\times k$ 的 $n$ 阶分块矩阵上定义线性映射
$$
(\operatorname{id}_k\otimes\Phi)\bigl((T_{ij})_{i,j=1}^k\bigr)
=(\Phi(T_{ij}))_{i,j=1}^k.
$$
输出分块矩阵的每块尺寸为 $m\times m$，整体尺寸为 $km\times km$。若此扩张正，则称 $\Phi$ 为 $k$-正；若它对每个正整数 $k$ 都正，则称 $\Phi$ 为完全正。若 $\Phi$ 为 $k$-正且 $1\le j\le k$，可将 $j\times j$ 块半正定矩阵补零为 $k\times k$ 块矩阵，再对其扩张像取前 $j$ 个主块，即得 $j$-正性。特别地，完全正映射必为正映射，而逆命题一般不成立。

例如若存在矩形矩阵 $K_\ell\in\mathbb C^{m\times n}$（$1\le\ell\le r$）使
$$
\Phi(T)=\sum_{\ell=1}^r K_\ell T K_\ell^*,
\tag{186.1}
$$
则对任意分块矩阵 $G$，
$$
(\operatorname{id}_k\otimes\Phi)(G)
=\sum_\ell(I_k\otimes K_\ell)G(I_k\otimes K_\ell)^*.
$$
该式由逐块计算得到。若 $G\succeq0$，各合同变换及其和均半正定，所以 $\Phi$ 完全正。称 (186.1) 为有限合同和表示（也称 Kraus 表示）。零映射允许 $r=0$，此时空和为零。

## 186.2 Choi 矩阵的有限判据

记 $E_{ij}=e_i e_j^*$ 为 $M_n(\mathbb C)$ 的矩阵单位，定义 $nm$ 阶 Choi 矩阵
$$
C_\Phi=\sum_{i,j=1}^n E_{ij}\otimes\Phi(E_{ij}).
\tag{186.2}
$$
即其第 $(i,j)$ 块恰为 $\Phi(E_{ij})$。由 $\Phi$ 在这 $n^2$ 个基向量上的取值可构造该矩阵，反之由 (186.2) 可唯一确定 $\Phi$。

**定理 186.1（Choi 判据）。** 以下四个条件等价：

1. $\Phi$ 完全正。
2. $\Phi$ 为 $n$-正。
3. $C_\Phi\succeq0$。
4. $\Phi$ 存在式 (186.1) 的有限合同和表示。

**证明。** 条件1显然蕴含条件2。为证条件2蕴含条件3，在 $\mathbb C^n\otimes\mathbb C^n$ 中选 $\omega=\sum_{i=1}^n e_i\otimes e_i$，对应的秩一半正定矩阵为
$$
\omega\omega^*=\sum_{i,j=1}^n E_{ij}\otimes E_{ij}.
$$
由 $n$-正性知将 $\operatorname{id}_n\otimes\Phi$ 作用于该矩阵，所得矩阵为 $C_\Phi$，故半正定。

为证条件3蕴含条件4，将半正定 $C_\Phi$ 用谱分解写成
$$
C_\Phi=\sum_{\ell=1}^r v_\ell v_\ell^*,
\qquad r=\operatorname{rank}C_\Phi
$$
（将正特征值的平方根并入相应特征向量）。将 $v_\ell$ 关于第一个张量因子的标准基展开为 $v_\ell=\sum_{i=1}^n e_i\otimes u_{\ell i}$，其中 $u_{\ell i}\in\mathbb C^m$。定义 $K_\ell\in\mathbb C^{m\times n}$ 的第 $i$ 列为 $u_{\ell i}$。比较上述分解的第 $(i,j)$ 块，有
$$
\Phi(E_{ij})=\sum_\ell u_{\ell i}u_{\ell j}^*
=\sum_\ell K_\ell E_{ij}K_\ell^*.
$$
由于 $\{E_{ij}:1\le i,j\le n\}$ 是矩阵空间的复线性基，由线性性得到对所有 $T$ 的 (186.1)。条件4蕴含条件1已在第186.1节证明。$\square$

因此检查输入维数 $n$ 级的正性，即可推出任意更大的分块扩张正性，而无需逐一检验所有 $k$。等价地，构造 $nm$ 阶的 Choi 矩阵并检验半正定性即可。

## 186.3 最小 Kraus 项数及保单位、保迹判据

**推论 186.2（最小 Kraus 项数）。** 若 $\Phi$ 完全正，则合同和表示中的最小项数等于 $\operatorname{rank}C_\Phi$。

**证明。** 上述定理从 Choi 矩阵的谱分解得到恰有 $\operatorname{rank}C_\Phi$ 项的合同表示。反之，若有 $s$ 项表示，令 $v_\ell=\sum_i e_i\otimes K_\ell e_i$，则其 Choi 矩阵为 $\sum_{\ell=1}^s v_\ell v_\ell^*$，其秩至多为 $s$。故最小项数等于 Choi 矩阵的秩。零映射的最小项数为零，Choi 矩阵也为零。$\square$

对任何 (186.1) 表示，$\Phi(I_n)=\sum_\ell K_\ell K_\ell^*$，所以保单位等价于 $\sum_\ell K_\ell K_\ell^*=I_m$。另一方面称 $\Phi$ 保迹，若 $\operatorname{tr}\Phi(T)=\operatorname{tr}T$ 对所有 $T$ 成立。由矩形矩阵乘积的迹循环关系，
$$
\operatorname{tr}\Phi(T)
=\operatorname{tr}\left(T\sum_\ell K_\ell^*K_\ell\right).
$$
因此当 $\sum_\ell K_\ell^*K_\ell=I_n$ 时保迹。反之若对所有 $T$ 保迹，取矩阵单位 $T=E_{ij}$，从 $\operatorname{tr}(E_{ij}R)=R_{ji}$（$R=\sum_\ell K_\ell^*K_\ell-I_n$）可知 $R=0$，故条件必要。保单位与保迹的判据分别涉及输出与输入空间的单位矩阵；当 $n\ne m$ 时，不可能同时保单位与保迹，因为 $I_n$ 与 $I_m$ 的迹不同。

## 186.4 转置反例与二正映射的 Schwarz 不等式

考虑 $M_n(\mathbb C)$ 上的转置映射 $\tau(T)=T^{\mathsf T}$，它是保单位正线性映射。其 Choi 矩阵为
$$
C_\tau=\sum_{i,j=1}^n E_{ij}\otimes E_{ji}.
$$
对标准张量基 $e_a\otimes e_b$，该矩阵将其映为 $e_b\otimes e_a$。当 $n\ge2$ 时，非零向量 $e_1\otimes e_2-e_2\otimes e_1$ 的像为其相反向量，因而是特征值 $-1$ 的特征向量。所以 $C_\tau$ 不半正定，由定理186.1，$\tau$ 不是完全正映射。因此当输入输出维数同为 $n\ge2$ 时，正线性映射类严格包含完全正映射类。事实上，对该转置映射，取 $\mathbb C^2$ 的标准基 $f_1,f_2$，在 $\mathbb C^2\otimes\mathbb C^n$ 中令 $v=f_1\otimes e_1+f_2\otimes e_2$。半正定矩阵 $vv^*$ 在 $\operatorname{id}_2\otimes\tau$ 下的像将 $f_1\otimes e_2-f_2\otimes e_1$ 映为其负值，因此转置也不是2-正映射。当 $n=1$ 时，转置为恒等映射，当然完全正。

![二阶转置的 Choi 矩阵在标准张量基上为交换矩阵：第一、第四标准基向量不变，第二、第三互换。三个对称方向有特征值+1，反对称差具有特征值−1，二次型为−2。](assets/transpose-choi-eigenspaces.svg)

图 186.1　二阶转置映射的 Choi 矩阵及谱分解。交换作用保持对称子空间并在反对称子空间上取负；负特征值排除了完全正性。

**命题 186.3（保单位二正映射的 Schwarz 不等式）。** 若 $\Phi$ 是保单位且2-正的映射，则对任意 $X\in M_n(\mathbb C)$（不要求 Hermitian），有
$$
\Phi(X)^*\Phi(X)\preceq\Phi(X^*X).
\tag{186.3}
$$

**证明。** 矩阵
$$
G=\begin{pmatrix}X^*X&X^*\\X&I_n\end{pmatrix}
=\binom{X^*}{I_n}\begin{pmatrix}X&I_n\end{pmatrix}
\succeq0.
$$
由2-正性、正映射保持共轭转置及保单位，
$$
\begin{pmatrix}\Phi(X^*X)&\Phi(X)^*\\
\Phi(X)&I_m\end{pmatrix}\succeq0.
$$
对可逆右下主块取 Schur 补得 $\Phi(X^*X)-\Phi(X)^*\Phi(X)\succeq0$，即得 Schwarz 不等式。$\square$

完全正映射满足2-正条件，故 (186.3) 在保单位的完全正映射上成立。上一章的单矩阵谱 Jensen 不等式仅涉及 Hermitian 矩阵及其谱函数，正性已足够。本节的分块扩张涉及更强的正性假设。

## 习题

<div data-mb-exercise="ch186-ex01">

**186.1** 在 $n=2$ 时按基 $e_1\otimes e_1,e_1\otimes e_2,e_2\otimes e_1,e_2\otimes e_2$ 写出转置映射的 Choi 矩阵，求其全部特征值及重数。

</div>

<div data-mb-exercise="ch186-ex02">

**186.2** 对 $\Phi(T)=\operatorname{tr}T$（从 $M_n(\mathbb C)$ 到 $M_1(\mathbb C)$），求 Choi 矩阵及其秩，给出最少项数的合同表示，并判断其保单位及保迹性。

</div>

<div data-mb-exercise="ch186-ex03">

**186.3** 取 $K=(1,0)$、$\Phi(T)=KTK^*$，求 $M_2$ 到 $M_1$ 的该映射的 Choi 矩阵，判定完全正性与最小合同数。

</div>

<div data-mb-exercise="ch186-ex04">

**186.4** 对 $M_2(\mathbb C)$ 上的对角保留映射 $\Phi(T)=\operatorname{diag}(T_{11},T_{22})$，求 Choi 矩阵的秩、一个最短合同和表示，判断是否同时保单位和保迹。

</div>

<div data-mb-exercise="ch186-ex05">

**186.5** 令 $\Phi$ 为上题的对角保留映射，取 $X=\begin{pmatrix}1&2\\3&4\end{pmatrix}$，直接计算式 (186.3) 的两边，并说明非 Hermitian 输入为何仍合法。

</div>
