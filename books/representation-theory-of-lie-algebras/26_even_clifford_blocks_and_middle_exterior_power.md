# 第二十六章　偶数维的外幂怎样分入四块半自旋同态

奇数维正交空间里，顶次 Clifford 乘积在自旋模上是标量，所以互补次数给的是同一块端同态。到了偶数维，顶次乘积不再是标量：它能在两份半自旋模上取相反的值。于是要区分从哪一份出发、到哪一份结束。低于中间的外幂与其互补项仍配成一对，中间次数却要在同一个外幂里找到两个不同的半块。

## 26.1　用迹检验所有 Clifford 单项式独立

沿用第二十四章的 $\dim V=2n$、$S=\bigwedge U$、对称形式 $b$ 与 Clifford 算子 $\gamma$，设 $n\ge2$，并令 $S^+$、$S^-$ 分别为偶、奇部分。取 $b$-正交归一基 $w_1,\ldots,w_{2n}$，即 $b(w_i,w_j)=\delta_{ij}$。记 $\Gamma_J$ 为按递增顺序乘起来的 $\gamma(w_j)$（$j\in J$），空集给单位。每个因子的平方为 $I_S/2$，不同因子反交换。

**引理 26.1（偶数维的端同态基）。** 全部 $\Gamma_J$ 构成 $\operatorname{End}(S)$ 的一组基。正次数的基元素都无迹。

**证明。** 对非空 $J$，若 $|J|$ 偶，取 $i\in J$；若 $|J|$ 奇，取 $i\notin J$，后者存在因为总维数 $2n$ 为偶。用可逆的 $\gamma(w_i)$ 共轭 $\Gamma_J$，前一种需穿过 $|J|-1$ 个其他因子，后一种需穿过 $|J|$ 个，均产生负号。迹在共轭下不变，故 $\operatorname{tr}\Gamma_J=0$。对不同的 $J,K$，$\Gamma_J\Gamma_K^{-1}$ 是非零标量倍的 $\Gamma_{J\triangle K}$，所以迹仍为零；对 $J=K$ 则是单位，其迹是 $2^n$。这让我们在任一线性关系中右乘 $\Gamma_K^{-1}$ 再取迹，抽出 $K$ 的系数。元素个数 $2^{2n}$ 等于端同态维数，遂为一组基。$\square$

记 $q_j:\bigwedge^j V\to\operatorname{End}(S)$ 为第二十五章的反对称 Clifford 乘积。它在这组正交基的外积上直接等于 $\Gamma_J$，而式 (24.3) 与 Leibniz 规则表明它等变。因此所有次数的 $q_j$ 合起来给出等变向量空间同构，先不区分四个半自旋同态块。

## 26.2　右乘体积算子读起点，共轭读奇偶差

设 $\Omega=\Gamma_{\{1,\ldots,2n\}}$。因反交换，
$$
\Omega^2=(-1)^n 2^{-2n} I_S,\qquad
C=i^n 2^n \Omega,\qquad C^2=I_S .
$$
这里 $i$ 在标量 $i^n$ 中是虚数单位。$C$ 与每个单因子 $\gamma(v)$ 反交换，所以与二次的自旋作用交换。令 $P$ 为 $S$ 上的奇偶算子，在 $S^\pm$ 上取 $\pm1$；$P$ 也与每个单因子反交换，而它与偶乘积 $C$ 交换，故 $CP$ 与所有端同态交换，由引理 26.1 必为标量，且 $(CP)^2=I$。翻转一根正交基向量可改变 $C$ 的符号；以下选定顺序与方向使 $C=P$。这是选择正交标架的定向，不是交换原先偶、奇半自旋模的定义。

把 $\operatorname{Hom}(S^\sigma,S^\tau)$ 看成在另一来源分量上取零的端同态，记 $\sigma,\tau\in\{+1,-1\}$。这个块等于同时满足
$$
AC=\sigma A,\qquad CAC=\tau\sigma A
\tag{26.1}
$$
的端同态：右乘先检测来源是哪个半自旋模，左右共轭检测起点与终点的奇偶性是否相同。在 $q_j(\bigwedge^j V)$ 上，共轭 $A\mapsto CAC$ 是乘 $(-1)^j$。因此在一对互补外幂中，只有与 $\tau\sigma$ 同奇偶的次数能够进入该块。

## 26.3　中间外幂必须先用一个规范化的星算子分开

定义线性的 Hodge 星
$$
*w_J=\epsilon(J,J^c)w_{J^c},
$$
其中 $\epsilon(J,J^c)$ 是将两组递增指标依次拼接后重新排成整体递增顺序的符号。这是由 $b$ 的复双线性延拓与所选体积形式定义的星，而不是依赖 Hermitian 形式的共轭线性算子。按乘积顺序计算，若 $|J|=j$，则
$$
q_j(w_J)C=i^n(-1)^{j(j-1)/2}2^{n-j}\,q_{2n-j}(*w_J).
\tag{26.2}
$$
确实，$\Omega=\epsilon(J,J^c)\Gamma_J\Gamma_{J^c}$，左乘 $\Gamma_J$ 时留下其平方，平方的标量就是 $(-1)^{j(j-1)/2}2^{-j}$。特别在 $j=n$ 次，右乘 $C$ 对应 $\star_c=i^{n^2}*$。因 $*^2=(-1)^{n^2}I$ 在中间次数成立，$\star_c^2=I$。它的两个本征空间记作 $(\bigwedge^n V)_{\sigma}$。

**定理 26.2（四个半自旋同态块）。** 对任意 $\sigma,\tau\in\{+1,-1\}$，有 $\mathfrak{so}(V,b)$ 模同构
$$
\operatorname{Hom}(S^\sigma,S^\tau)
\simeq
\bigoplus_{\substack{0\le j<n\\(-1)^j=\sigma\tau}}\bigwedge^j V
\ \oplus\
\begin{cases}
(\bigwedge^n V)_\sigma,&(-1)^n=\sigma\tau,\\
0,&(-1)^n\ne\sigma\tau.
\end{cases}
\tag{26.3}
$$

**证明。** 对 $j<n$，式 (26.2) 让右乘 $C$ 在 $q_j(\bigwedge^j V)$ 与 $q_{2n-j}(\bigwedge^{2n-j}V)$ 之间交换；因 $C^2=I$，其在这对空间上的 $\sigma$ 特征空间正是
$$
q_j(\xi)\frac{I+\sigma C}{2},\qquad \xi\in\bigwedge^j V .
$$
该映射单射，因为向次数 $j$ 的分量投影恢复 $q_j(\xi)/2$；反过来特征关系决定完整的互补分量，所以它满到这对空间的特征子空间。两互补次数具有同一奇偶性，故由 (26.1) 得相应目标条件。中间次数已经在自身内交换，由 (26.2) 恰要取 $\star_c$ 的 $\sigma$ 特征空间，再由共轭判定目标。右乘 $C$ 与交换子作用相容，所有映射都等变；不同次数对又来自引理 26.1 的直和，因此拼起来即得完整的块。$\square$

例如 $n=4$ 时，同一半自旋模的端同态各有 $1+28+35$ 个维度，分别来自 $\bigwedge^0 V$、$\bigwedge^2 V$、一份中间四次外幂。两个交叉块各为 $\bigwedge^1 V\oplus\bigwedge^3 V$，维数 $8+56$。中间两半等维，因为每对 $J,J^c$ 张出的平面在 $\star_c$ 下各有一条 $+1$ 线和一条 $-1$ 线。这里给的是块的明确外幂分解；没有把每个外幂分量的不可约性一并当成已证。半自旋及 Clifford 双侧作用的不同约定，可对照 [Angelo Vistoli, Notes on Clifford Algebras, Spin Groups and Triality](https://homepage.sns.it/vistoli/clifford.pdf)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 取 $n=2$，分别找出一个 Clifford 单因子共轭 $\Gamma_{\{1,2,3\}}$、$\Gamma_{\{1,2\}}$ 后使其变号。再验算 $\operatorname{tr}(\Gamma_{\{1,2\}}\Gamma_{\{2,3\}}^{-1})$。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 仍取 $n=2$。令 $w_{ab}=w_a\wedge w_b$，求 $w_{12}+w_{34}$ 与 $w_{12}-w_{34}$ 的 $\star_c$ 特征值，并说明相应 Clifford 算子分别在哪个半自旋同态块中。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 对 $n=3$ 写出全部四个块的外幂分解和维数。哪个中间三次外幂半块属于从 $S^-$ 到 $S^+$ 的映射？

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 令 $0<j<2n$ 为偶数。证明 $q_j(\xi)$ 限制到任何一个半自旋分量仍无迹；再说明为什么顶次 $j=2n$ 虽在整个 $S$ 上无迹，限制到单个分量时却不一定无迹。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 取 $n=2$，对 $q_1(u_1)$ 和 $q_1(\xi_1)$ 分别右乘 $(I+C)/2$。在外积基上写出两者的作用，核对来源、目标与两个像向量的符号。

</div>
