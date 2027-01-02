# 第一百八十八章　有界秩矩阵集合的切锥与最佳逼近

上章讨论固定秩矩阵构成的光滑流形及其切空间。若矩阵秩仅受上界约束，则在低秩点附近，矩阵秩可能增加，局部允许的速度不再一定构成线性空间。本章利用分块消元刻画有界秩集合的切锥，并研究 Frobenius 范数下到固定秩切空间和有界秩切锥的最佳逼近。

## 188.1 有界秩集合与切锥

在 $\mathbb F^{m\times n}$ 中，对 $0\le r\le\min(m,n)$ 定义
$$
\mathcal D_r=\{A:\operatorname{rank}A\le r\}.
$$
$\mathcal D_r$ 为闭集：当 $r<\min(m,n)$ 时，其充要条件是所有 $(r+1)$ 阶子式为零，而这些子式为连续多项式；若 $r=\min(m,n)$，则 $\mathcal D_r$ 是整个空间。

给定 $A\in\mathcal D_r$，定义一阶切锥 $\mathcal T_A\mathcal D_r$ 为所有满足如下条件的 $H$：
$$
\text{存在 }t_j>0,\ t_j\to0,\ A_j\in\mathcal D_r,\quad
\frac{A_j-A}{t_j}\longrightarrow H.
\tag{188.1}
$$
收敛按 Frobenius 范数理解（在有限维与任何其他矩阵范数等价）。该定义通过矩阵差商的极限刻画一阶可行方向。若存在可微曲线 $\gamma(t)$ 在 $\mathcal D_r$ 内通过 $A$ 且速度为 $H$，则取正参数序列立即给出 (188.1)。对于有界秩集合，下面通过显式曲线构造证明其逆命题。

## 188.2 切锥的分块秩刻画

设 $A$ 的秩为 $k\le r$，仍以 $P_c=AA^+,P_r=A^+A$ 记列空间与行空间投影。

**定理188.1（有界秩切锥的刻画）。** 有
$$
\mathcal T_A\mathcal D_r
=\{H:\operatorname{rank}((I_m-P_c)H(I_n-P_r))\le r-k\}.
\tag{188.2}
$$
特别地，若 $k=r$，条件化为上章的线性切空间方程；若 $k<r$，则速度的法向块，即由 $\ker A$ 到 $(\operatorname{im}A)^\perp$ 的压缩映射，可以具有至多 $r-k$ 的秩。

**证明。** 先考虑 $k=0$，此时 $A=0$，而 $\mathcal D_r$ 对任意非零标量缩放保持不变。故 (188.1) 中的 $A_j/t_j$ 属于闭集 $\mathcal D_r$，极限 $H$ 也属于它；反之，对任意满足该条件的 $H$，取曲线 $tH$ 即可。所以 (188.2) 成立。

若 $k\ge1$，采用固定的酉（或正交）坐标变换使 $A$ 的表示为 $\operatorname{diag}(\Sigma,0)$ 的矩形分块形式，其中 $\Sigma$ 是可逆的 $k$ 阶块。此变换保持秩和范数。写第一阶速度为 $H=(H_{ij})_{i,j=1}^2$。假设 (188.1) 成立，则在这些坐标下
$$
A_j=
\begin{pmatrix}
\Sigma+t_j H_{11}^{(j)}&t_j H_{12}^{(j)}\\
t_j H_{21}^{(j)}&t_j H_{22}^{(j)}
\end{pmatrix},
$$
其中各 $H_{ab}^{(j)}\to H_{ab}$。当 $j$ 充分大时，其左上块 $P_j=\Sigma+t_jH_{11}^{(j)}$ 可逆。由式 (187.2)，秩不超过 $r$ 等价于
$$
\operatorname{rank}\bigl(t_jH_{22}^{(j)}
-t_j^2 H_{21}^{(j)}P_j^{-1}H_{12}^{(j)}\bigr)\le r-k.
$$
除以非零 $t_j$ 保持秩，所得矩阵趋于 $H_{22}$，因为逆矩阵在可逆 $\Sigma$ 附近连续，其他因子有界。由有界秩集合的闭性，得 $\operatorname{rank}H_{22}\le r-k$。在所选坐标中，这等价于 (188.2)。

反之，若 $\operatorname{rank}H_{22}\le r-k$，构造曲线
$$
A(t)=\begin{pmatrix}
P(t)&tH_{12}\\
tH_{21}&tH_{22}+t^2H_{21}P(t)^{-1}H_{12}
\end{pmatrix},\qquad
P(t)=\Sigma+tH_{11}.
\tag{188.3}
$$
对充分接近零的实参数 $t$，$P(t)$ 可逆，且 Schur 补精确等于 $tH_{22}$，故由 (187.2) 得 $\operatorname{rank}A(t)\le k+\operatorname{rank}H_{22}\le r$。此外 $A(0)=A,A'(0)=H$，因为含 $t^2$ 的修正项在零处导数为0。取任何正参数趋于零的序列便满足 (188.1)。最后应用逆坐标变换。$\square$

注意 (188.3) 中的二阶修正项通常不可省略：即使 $H$ 属于切锥，直线 $A+tH$ 也可能在非零 $t$ 时不满足秩上界。例如 $A=\operatorname{diag}(1,0)$、$H=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ 的右下块为零，故是秩一集合的切向速度；但 $A+tH$ 的行列式为 $-t^2$，非零 $t$ 时秩为2。用 (188.3) 修正右下块为 $t^2$ 可得到秩一曲线。

## 188.3 固定秩切空间的正交投影

对矩阵空间采用实内积 $\langle H,G\rangle=\operatorname{Re}\operatorname{tr}(H^*G)$，对应 Frobenius 范数。令 $A$ 的秩为 $k$，则在第187章所用适配坐标中，$T_A\mathcal M_k$ 为右下块等于零的矩阵空间。

**命题188.2（固定秩切空间的正交投影）。** 任意矩阵 $Z$ 到 $T_A\mathcal M_k$ 的唯一最近点为
$$
\Pi_T(Z)=P_cZ+ZP_r-P_cZP_r.
\tag{188.4}
$$
其正交剩余（法向投影）为 $(I_m-P_c)Z(I_n-P_r)$。

**证明。** 令 $N=(I_m-P_c)Z(I_n-P_r)$，则 $Z-N$ 展开为式 (188.4)。在适配基中，$N$ 仅有右下块，并恰等于 $Z$ 的右下块；$Z-N$ 的该块为零，所以它属于切空间。任何切空间矩阵的右下块均为零，故其与 $N$ 的 Frobenius 内积为零（酉或正交坐标变换保持该内积）。因此这个分解为正交分解，唯一最近点即 $Z-N$。$k=0$ 时两个投影为零，最近点为零矩阵；若矩阵满行秩或满列秩，则法向块为空块，最近点即 $Z$。$\square$

## 188.4 切锥上的 Frobenius 最佳逼近

切锥 (188.2) 不一定为线性空间，直接使用正交投影 (188.4) 可能舍弃允许的增秩方向。设 $s=r-k$，将 $Z$ 按上章适配的坐标分成四块 $Z_{11},Z_{12},Z_{21},Z_{22}$。

**命题188.3（有界秩切锥上的最佳逼近）。** 一个使 $\|Z-H\|_F$ 在 $H\in\mathcal T_A\mathcal D_r$ 中最小的 $H$，可令前三块等于 $Z$ 的对应块，并将右下块替换为 $Z_{22}$ 的最佳秩至多 $s$ 的 Frobenius 近似。若 $\sigma_i$ 为 $Z_{22}$ 的降序奇异值，则平方最小误差为
$$
\min_{H\in\mathcal T_A\mathcal D_r}\|Z-H\|_F^2=\sum_{i>s}\sigma_i^2.
\tag{188.5}
$$

**证明。** 在适配坐标中，由定理188.1，唯一约束是 $H_{22}$ 的秩至多 $s$。Frobenius 误差平方分解为各块误差平方之和，故任何最小误差解必让其他三块误差为零，右下块的最优化问题则归结为第19章的最佳低秩逼近。截断奇异值分解给出一个最优解，且其平方误差为被截去奇异值的平方和。这证明 (188.5)。若右下块为空，误差为零；若 $s=0$，右下块被替换成零，即为线性切空间的唯一正交投影。$\square$

若 $0<s<\min(m-k,n-k)$ 且截断位置有正奇异值重合，即 $\sigma_s=\sigma_{s+1}>0$，最佳右下块近似不唯一：在对应的奇异向量中，分别保留第 $s$ 个或第 $s+1$ 个分量，便得到两个不同的等误差最优解。例如 $m=n=3$、$A=\operatorname{diag}(1,0,0)$、$r=2$、$Z=\operatorname{diag}(0,1,1)$ 时，$\operatorname{diag}(0,1,0)$ 和 $\operatorname{diag}(0,0,1)$ 均是距离为1的最近点。因而切锥上的最近点对应一般不是单值线性映射。这一现象反映了有界秩集合的局部几何与固定秩流形的差异。

## 习题

<div data-mb-exercise="ch188-ex01">

**188.1** 对 $A=\operatorname{diag}(1,0,0)$，令 $\mathcal D_2$ 为三阶实矩阵的秩至多2集合。判断切向速度 $H$ 应满足的右下块条件，并给出两个属于切锥而其和不属于切锥的速度矩阵。

</div>

<div data-mb-exercise="ch188-ex02">

**188.2** 对 $A=\operatorname{diag}(1,0)$、$H=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，用公式 (188.3) 写出一条秩一曲线并直接验证其速度。

</div>

<div data-mb-exercise="ch188-ex03">

**188.3** 对 $A=\operatorname{diag}(3,0)$ 与 $Z=\begin{pmatrix}1&2\\3&4\end{pmatrix}$，求到固定秩一切空间的正交投影和 Frobenius 距离。

</div>

<div data-mb-exercise="ch188-ex04">

**188.4** 取 $A=\operatorname{diag}(1,0,0)$、$Z=\operatorname{diag}(2,5,3)$，求到 $\mathcal T_A\mathcal D_2$ 的一个最近点和最小 Frobenius 距离。

</div>

<div data-mb-exercise="ch188-ex05">

**188.5** 证明对任意秩为 $k$ 的矩阵 $A$，如果允许矩阵秩上界为 $\min(m,n)$，则其切锥等于整个矩阵空间，并解释这与 (188.2) 的低秩块限制为何一致。

</div>
