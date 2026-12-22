# 第九章　粗矩阵省掉一些边，怎样知道收敛不会变慢太多

精确粗化得到 Schur 补，但粗矩阵越算越密时，每次解粗方程都要付出代价。一种选择是近似求解，另一种是少保留部分粗边；同样，理想延拓也可以换成更稀疏的延拓。本章用能量比较分别量出三个近似的代价。关键不是删了多少条边，而是被删的作用能否由还在的边以有限代价承担。

## 9.1 先分离两块线性系统的近似

沿用上一章的分块 $D,B,S$，并记
$$
J=\begin{pmatrix}I&-D^{-1}B\\0&I\end{pmatrix},\qquad
J^{\mathsf T}AJ=\operatorname{diag}(D,S).
\tag{9.1}
$$
第二式就是 (8.2) 的矩阵形式。写 $U\preceq V$ 表示 $x^{\mathsf T}Ux\le x^{\mathsf T}Vx$ 对每个向量成立。令正定矩阵 $\widetilde D,\widetilde S$ 分别近似 $D,S$，组装逆型预条件器
$$
\mathcal B=J\operatorname{diag}(\widetilde D^{-1},\widetilde S^{-1})J^{\mathsf T}.
\tag{9.2}
$$

**命题 9.1（精确延拓时，两块谱分开）。** 若 $\alpha_DD\preceq\widetilde D\preceq\beta_DD$，$\alpha_SS\preceq\widetilde S\preceq\beta_SS$，其中下界常数均为正，则 $\mathcal BA$ 的特征值落在
$$
\left[
\min\{1/\beta_D,1/\beta_S\},
\max\{1/\alpha_D,1/\alpha_S\}
\right].
\tag{9.3}
$$
所以对称预条件矩阵 $\mathcal B^{1/2}A\mathcal B^{1/2}$ 的谱条件数受这个区间的端点比控制。

**证明。** 由 (9.1)，$J^{-1}\mathcal BAJ=\operatorname{diag}(\widetilde D^{-1}D,\widetilde S^{-1}S)$。对每块，$\widetilde D^{-1}D$ 与 $\widetilde D^{-1/2}D\widetilde D^{-1/2}$ 相似，其 Rayleigh 商在 $1/\beta_D$ 和 $1/\alpha_D$ 间；粗块同理。最后 $\mathcal BA$ 与对称预条件矩阵相似。这个结论只评估块近似，不把精确延拓的计算成本藏在条件数中。

## 9.2 近似延拓的误差要用两边的能量量

假设把延拓换为 $\widetilde P y=Py+\binom{Ey}{0}$，记 $\widetilde J=J\begin{pmatrix}I&E\\0&I\end{pmatrix}$。由场的正交分解，
$$
\widetilde P^{\mathsf T}A\widetilde P=S+E^{\mathsf T}DE .
$$
可见能量代价是对细误差用 $D$ 计量，再和粗值的 $S$ 能量比较。定义 $\epsilon=\|D^{1/2}E S^{-1/2}\|_2$。以固定普通欧几里得误差 $\|E\|_2$ 替代它，可能错过粗块中能量特别小的方向。

**定理 9.2（延拓与块近似可以分别控制）。** 将 (9.2) 中的 $J$ 改成 $\widetilde J$，并取 $\alpha=\min(\alpha_D,\alpha_S)$、$\beta=\max(\beta_D,\beta_S)$。得到的对称预条件矩阵条件数至多为 $(\beta/\alpha)(1+\epsilon)^4$。若两块都精确，则条件数恰为 $\lambda_+(\epsilon)^2$，其中
$$
\lambda_+(s)=1+\frac{s^2}{2}+\frac{s}{2}\sqrt{s^2+4}.
\tag{9.4}
$$

**证明。** 写 $M=\operatorname{diag}(D,S)$，则 $\widetilde J^{\mathsf T}A\widetilde J$ 用 $M^{-1/2}$ 左右归一后，就是 $L^{\mathsf T}L$，其中
$$
L=\begin{pmatrix}I&D^{1/2}E S^{-1/2}\\0&I\end{pmatrix}.
$$
上三角的非对角部分平方为零，因此 $\|L\|_2,\|L^{-1}\|_2\le1+\epsilon$。故 $\widetilde J^{\mathsf T}A\widetilde J$ 介于 $(1+\epsilon)^{-2}M$ 和 $(1+\epsilon)^2M$。结合 $\alpha M\preceq\operatorname{diag}(\widetilde D,\widetilde S)\preceq\beta M$，按预条件后的广义 Rayleigh 商得到端点比 $(\beta/\alpha)(1+\epsilon)^4$。

若两块精确，对 $D^{1/2}ES^{-1/2}$ 作奇异值分解，在每一对奇异向量轴上的 $L$ 块为 $\begin{pmatrix}1&s\\0&1\end{pmatrix}$。所以 $L^{\mathsf T}L$ 的该块迹为 $2+s^2$、行列式为一，特征值是 $\lambda_+(s)$ 与其倒数。剩余未配对方向的特征值为一。$\lambda_+$ 随 $s\ge0$ 递增，最大奇异值为 $\epsilon$，得所述精确条件数。这个代数分离说明，准确解稀疏粗系统也不能弥补任意大的延拓能量误差。

## 9.3 给删掉的边找一条留在图里的路

由第八章，可把 $S$ 当作接地导电图。取同一顶点集，删去部分边但保持保留图接地连通，记其矩阵为 $\widetilde S$，保留边权不变。对每条被删边 $e=\{i,j\}$，在保留图选一条不重复边的路径 $P_e$ 来连接端点，令
$$
\Gamma=\max_{\text{保留边 }r}
 \sum_{\substack{e\text{ 被删}\\r\in P_e}}
     w_e\sum_{s\in P_e}\frac1{w_s}.
\tag{9.5}
$$
路径也可以经过公共地，但地上值必须一直固定为零。

**命题 9.3（路径证书）。** 上述选路给出 $\widetilde S\preceq S\preceq(1+\Gamma)\widetilde S$。

**证明。** 去边不用比较就有第一重不等式。对每条删边，在路径上把势差望远镜求和；按边权作 Cauchy–Schwarz，
$$
w_e(x_i-x_j)^2
\le w_e\left(\sum_{s\in P_e}w_s^{-1}\right)
          \sum_{s\in P_e}w_s(\Delta_s x)^2 .
$$
按保留边把所有删边的上界重新归集，每个保留能量项的额外倍数至多 $\Gamma$。再加原来未删除的能量，得到第二重不等式。

例如细块和延拓都精确、只以这种方式换粗块时，(9.3) 可给条件数至多 $1+\Gamma$。这并不保证任何删边都高效：绕路的边若很软，或太多路径同时压在一条边上，证书就会变大。关于路径/拥塞方法可进一步读 [Boman 与 Hendrickson](https://doi.org/10.1137/S0895479801390637)。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 令 $A=\begin{pmatrix}4&-2\\-2&5\end{pmatrix}$，把第一坐标当细点。以精确延拓但取 $\widetilde D=8,\widetilde S=2$，求预条件谱和条件数。核对 (9.3) 是否取到两端。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 同上例保持 $D,S$ 精确，却以 $(1,1)^{\mathsf T}$ 为粗延拓向量。求能量误差 $\epsilon$、两个特征值和条件数。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 三个相邻点之间保留两条单位权边 $1$–$2$、$2$–$3$，点 $2$ 以正权接地。删去连接 $1$、$3$ 的权为 $w>0$ 的边。求这份路径证书，并找一个向量使能量上界取等。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 保留单位权四点链 $1$–$2$–$3$–$4$，点一接地。删去权重都为 $\varepsilon>0$ 的两条弦 $1$–$3$、$2$–$4$。沿链选路，求 $\Gamma$；解释精确细块和延拓下它对谱条件数的约束。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 令 $A=\operatorname{diag}(1,\delta^2)$，$0<\delta<1$，第一坐标是细点；用精确的块 $D,S$，把延拓的细分量由零改为 $\sqrt\delta$。证明误差的普通绝对值趋零却不能给出一致有界的预条件谱条件数。

</div>
