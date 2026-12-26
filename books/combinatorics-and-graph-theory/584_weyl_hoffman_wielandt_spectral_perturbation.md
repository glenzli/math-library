# 第五百八十四章　Weyl 扰动界、Hoffman–Wielandt 不等式与 Mirsky 奇异值控制：矩阵误差怎样传到排序后的谱？

数值计算中，矩阵的元素可能受测量噪声或舍入误差影响，而许多图的谱指标、秩估计和低秩逼近方法最终依赖排序特征值或奇异值。不能因为矩阵变化很小就假设它的每个特征向量也保持稳定，重复特征值尤其可能使特征基大幅改变。不过排序后的谱值具有明确的稳定界：算子范数误差限制每一个特征值的移动，Frobenius 误差则限制所有谱值移动的平方和。本章给出实对称特征值的两种扰动证明，并利用前面已经建立的奇异值迹不等式，证明一般实矩阵奇异值向量的相应稳定性。全部结论都避免要求两矩阵具有同一组特征向量。

## 584.1 实对称矩阵的极小极大

设 $A$ 为 $n\times n$ 实对称矩阵，其特征值按不增序为 $\lambda_i(A)$。与奇异值的极小极大类似，
$$
 \lambda_j(A)=
 \min_{\dim S=n-j+1}
 \max_{\substack{x\in S\\\|x\|=1}}x^{\mathsf T}Ax. \tag{584.1}
$$
证明可直接在特征基下进行：选择由第 $j$ 到第 $n$ 个特征向量张成的子空间，它的单位二次型最大值为 $\lambda_j(A)$；任意同维子空间必与由前 $j$ 个特征向量张成的空间非平凡相交，交空间内单位向量的二次型至少为 $\lambda_j(A)$。所以取最小得到等号。这个证明对负特征值也适用。

式（584.1）直接蕴含 Loewner 单调性：若 $A\preceq B$，则每个单位向量满足 $x^{\mathsf T}Ax\le x^{\mathsf T}Bx$，故比较相同子空间上的最大值再取最小，给 $\lambda_j(A)\le\lambda_j(B)$。此处不需 $A,B$ 可交换。

## 584.2 Weyl 单项扰动界

对于实对称扰动 $E$，它的二次型对单位向量处于 $\lambda_n(E)$ 与 $\lambda_1(E)$ 之间。

**定理 584.1（有序特征值的加性扰动界）**　对于实对称 $A,E$ 与每个 $j$，
$$
 \lambda_j(A)+\lambda_n(E)
 \le\lambda_j(A+E)
 \le\lambda_j(A)+\lambda_1(E).
$$
特别地，令 $\|E\|_{\mathrm{op}}=\max_i|\lambda_i(E)|$ 为欧氏算子范数，则
$$
 |\lambda_j(A+E)-\lambda_j(A)|\le\|E\|_{\mathrm{op}}. \tag{584.2}
$$

**证明**　由谱分解，$\lambda_n(E)I\preceq E\preceq\lambda_1(E)I$，于是
$$
 A+\lambda_n(E)I\preceq A+E\preceq A+\lambda_1(E)I.
$$
对每个排序特征值使用式（584.1）的单调性；加标量单位矩阵将所有特征值平移相同的量，得到双侧不等式。两端扰动量的绝对值均不超过 $\|E\|_{\mathrm{op}}$，所以式（584.2）成立。证毕。

例如邻接矩阵因增删一条无向边而改变的矩阵 $E$ 在对应两个不同顶点位置上分别为 $+1$（加边）或 $-1$（删边），其他元素全零。它在该两顶点坐标平面上的特征值为 $1,-1$，其余为零，所以每一个排序邻接特征值的改变绝对值至多为 1。这种控制不要求扰动前后图保持正则性。

## 584.3 对称谱的平方和扰动

上一章的 von Neumann 迹不等式用非负奇异值控制任意矩阵迹内积。实对称矩阵还有保留特征值符号的版本：
$$
 \operatorname{tr}(AB)\le\sum_{i=1}^n\lambda_i(A)\lambda_i(B). \tag{584.3}
$$
证明是取两矩阵的正交特征分解 $A=U\operatorname{diag}(a)U^{\mathsf T}$、$B=V\operatorname{diag}(b)V^{\mathsf T}$，其中 $a,b$ 都排序不增。写 $C=U^{\mathsf T}V$，则迹内积为 $\sum_{ij}a_i b_j c_{ij}^2$。系数 $(c_{ij}^2)$ 是双随机矩阵，将 $b$ 混合成 $z$，使 $b\succeq z$。由同序重排不等式，$\sum_i a_i z_i\le\sum_i a_i z_i^\downarrow$。即便 $a$ 有负项，也可用离散分部求和：
$$
 \sum_i a_i(b_i-z_i^\downarrow)
 =\sum_{k=1}^{n-1}(a_k-a_{k+1})(S_k(b)-S_k(z))
       +a_n(S_n(b)-S_n(z))\ge0.
$$
因为最后总量差为零，前面所有差均非负，所以式（584.3）成立。

**定理 584.2（实对称 Hoffman–Wielandt 不等式）**　实对称矩阵 $A,B$ 的排序谱满足
$$
 \sum_i(\lambda_i(A)-\lambda_i(B))^2
 \le\|A-B\|_F^2. \tag{584.4}
$$

**证明**　迹恒等式和式（584.3）给
$$
 \begin{aligned}
 \|A-B\|_F^2
 &=\operatorname{tr}(A^2)+\operatorname{tr}(B^2)-2\operatorname{tr}(AB)\\
 &\ge\sum_i\lambda_i(A)^2+\sum_i\lambda_i(B)^2
       -2\sum_i\lambda_i(A)\lambda_i(B)\\
 &=\sum_i(\lambda_i(A)-\lambda_i(B))^2.
 \end{aligned}
$$
证毕。

如果两矩阵在共同特征基下已有相同的谱排序，则取等。但若它们可交换而谱排序不同，等号就未必成立。例如两个仅将特征值的位置互换的不同对角矩阵，排序谱可能完全一样，而 Frobenius 差非零。这里证明的是实对称情形，关于一般复正规矩阵的特征值匹配还需要处理复数谱的排列，不能把实数不增排序方式直接推广过去。

## 584.4 一般矩阵的奇异值扰动

对同形状任意实矩阵 $A,B\in\mathbb R^{m\times n}$，记 $r=\min(m,n)$。

**定理 584.3（一般实矩阵奇异值的算子与平方扰动界）**　对每个 $j\le r$，
$$
 |\sigma_j(A)-\sigma_j(B)|\le\|A-B\|_{\mathrm{op}}. \tag{584.5}
$$
并且
$$
 \sum_{i=1}^r(\sigma_i(A)-\sigma_i(B))^2
 \le\|A-B\|_F^2. \tag{584.6}
$$

**证明**　对任何单位向量 $x$，
$$
 \|Ax\|\le\|Bx\|+\|(A-B)x\|\le\|Bx\|+\|A-B\|_{\mathrm{op}}.
$$
在式（583.1）中的每个子空间内取最大值，再取最小值，得 $\sigma_j(A)\le \sigma_j(B)+\|A-B\|_{\mathrm{op}}$；交换 $A,B$ 得反向，证明式（584.5）。

对平方误差，使用 Frobenius 的内积展开以及 von Neumann 迹不等式，
$$
 \begin{aligned}
 \|A-B\|_F^2
 &=\sum_i\sigma_i(A)^2+\sum_i\sigma_i(B)^2-2\langle A,B\rangle\\
 &\ge \sum_i\sigma_i(A)^2+\sum_i\sigma_i(B)^2-2\sum_i\sigma_i(A)\sigma_i(B)\\
 &=\sum_i(\sigma_i(A)-\sigma_i(B))^2.
 \end{aligned}
$$
证毕。

上式第二个结论也是奇异值的 Mirsky 扰动界在 Frobenius 范数下的表达。两类界的侧重点不同：算子范数约束每个奇异值移动的最大幅度，Frobenius 范数约束所有奇异值移动的累计平方量。譬如若已知 $A$ 的第 $k+1$ 个奇异值为 0，且测量到的 $\widetilde A$ 与 $A$ 的算子范数差至多 $\delta$，则 $\sigma_{k+1}(\widetilde A)\le\delta$；但它不必严格为零，所以不能仅凭很小的扰动数值就断言测量矩阵的真实秩未增加。

## 584.5 习题

<div data-mb-exercise="ch584-ex01">

某实对称矩阵特征值为 $(6,3,0,-2)$，给它加上谱在 $[-1,2]$ 内的实对称扰动。用定理 584.1 给出每个新排序特征值所在的保证区间。

</div>

<div data-mb-exercise="ch584-ex02">

取 $A=\operatorname{diag}(5,1)$、$B=\operatorname{diag}(4,3)$。计算两矩阵的排序特征值平方差和及 Frobenius 差平方，检查式（584.4）是否取等。

</div>

<div data-mb-exercise="ch584-ex03">

取两个实对称矩阵 $A=\operatorname{diag}(2,0)$、$B=\operatorname{diag}(0,2)$。计算它们的排序谱平方差和、Frobenius 差平方及算子范数差，并说明哪一类扰动界在本例中严格。

</div>

<div data-mb-exercise="ch584-ex04">

若矩阵 $A$ 的奇异值为 $(5,3,0)$、且 $\|A-B\|_{\mathrm{op}}\le1/2$，给出 $B$ 的三个奇异值的保证区间。推导任何秩至多 1 的矩阵逼近 $B$ 时的算子误差下界。

</div>

<div data-mb-exercise="ch584-ex05">

若两个实矩阵的 Frobenius 差不超过 2，各有三个排序奇异值。证明它们不可能同时有两个对应奇异值的变化绝对值都严格超过 $\sqrt2$。

</div>
