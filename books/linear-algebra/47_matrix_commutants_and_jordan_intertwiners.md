# 第四十七章　与给定矩阵交换的所有矩阵：从 Jordan 链逐块计算

第三十九章使用交换性寻找共同特征方向。不过，若只固定第一个矩阵 $A$，还有一个很自然的线性代数问题：究竟有多少矩阵能与它交换，它们的全部自由参数如何描述？对于对角矩阵，答案由重复特征值的分组决定；对于一般 Jordan 矩阵，则需要同时检查哪些方向可以进入另一条相同特征值的链，以及链长不同时还有多少自由度。本章先将矩阵交换问题转化为各 Jordan 块之间的线性方程，再证明每一对相同特征值的链恰贡献两条链长度最小值那么多的参数。这样可以直接由 Jordan 块尺寸计算整个交换子代数的维数。

## 47.1 固定矩阵与其交换子代数

固定 $A\in M_n(\mathbb C)$，$n\ge1$。定义
$$
\mathcal C(A)=\{X\in M_n(\mathbb C):AX=XA\}.
$$
因为交换条件关于 $X$ 是线性的，$\mathcal C(A)$ 是矩阵空间的线性子空间。如果 $X,Y$ 均与 $A$ 交换，
$$
A(XY)=(AX)Y=(XA)Y=X(AY)=XYA,
$$
所以它对乘法也封闭，且包含单位矩阵，因而是一个有限维带单位代数。我们称其为 $A$ 的交换子代数（commutant），这里不是指单个差值 $AX-XA$。

若 $A'=S^{-1}AS$，则映射 $X\mapsto S^{-1}XS$ 将 $\mathcal C(A)$ 同构到 $\mathcal C(A')$，因为
$$
A'(S^{-1}XS)-(S^{-1}XS)A'=S^{-1}(AX-XA)S.
$$
因此可选择方便的 Jordan 基计算，最后经相似变换恢复原来的矩阵集合。

**命题 47.1（特征值分组）。** 若 $A$ 可对角化，且不同特征值 $\lambda_1,\ldots,\lambda_s$ 的重数为 $m_1,\ldots,m_s$，则在特征基中
$$
\mathcal C(A)=\operatorname{diag}\bigl(M_{m_1}(\mathbb C),\ldots,M_{m_s}(\mathbb C)\bigr),\qquad
\dim\mathcal C(A)=\sum_{i=1}^s m_i^2.
$$

**证明。** 在依不同特征值分组的基中，$A=\operatorname{diag}(\lambda_1 I_{m_1},\dots,\lambda_s I_{m_s})$。将任意矩阵 $X$ 按相同的行列分组写成块 $X_{ij}\in\mathbb C^{m_i\times m_j}$，则交换条件等价于
$$
(\lambda_i-\lambda_j)X_{ij}=0\quad(1\le i,j\le s).
$$
若 $i\ne j$ 则差为非零标量，强迫该块为零；若 $i=j$ 则没有限制。任意对角块都可独立选择，维数因而逐块相加得 $\sum m_i^2$。$\square$

例如 $A=\operatorname{diag}(2,2,5)$ 时，交换的任意矩阵在前两个坐标中可作任意二维线性变换，但不能将前两个坐标与第三坐标混合。其自由度为 $2^2+1^2=5$。这与重特征值的整个特征空间在交换算子下不变的结论一致。

## 47.2 两条 Jordan 链之间的交换方程

对任意 $\lambda\in\mathbb C$ 和正整数 $a$，记 $J_a(\lambda)=\lambda I_a+N_a$ 为上超对角线为一的 Jordan 块。固定两个块长 $a,b$，考虑矩形矩阵 $Y\in\mathbb C^{a\times b}$ 满足
$$
J_a(\lambda)Y=YJ_b(\mu). \tag{47.1}
$$
若 $Y$ 非方阵仍可满足这个关系，它表示从长度 $b$ 的空间到长度 $a$ 的空间、与相应算子作用相容的线性映射，称为交织映射（intertwiner）。

**命题 47.2（不同特征值间无非零交织）。** 若 $\lambda\ne\mu$，则 (47.1) 的唯一解为 $Y=0$。

**证明。** 由 (47.1)，对任意多项式 $p$ 有 $p(J_a(\lambda))Y=Yp(J_b(\mu))$，按幂次归纳即可核对。取 $p(t)=(t-\mu)^b$，则右端为 $YN_b^b=0$。左端的方阵 $(J_a(\lambda)-\mu I)^b$ 可逆，因为 $J_a(\lambda)-\mu I$ 是上三角矩阵且全部对角元为 $\lambda-\mu\ne0$。所以 $Y=0$。$\square$

当 $\lambda=\mu$ 时，交换方程恰化成 $N_aY=YN_b$。取长度 $b$ 的标准链基 $(e_1,\ldots,e_b)$，其中 $N_be_1=0,N_be_j=e_{j-1}$ 当 $2\le j\le b$。尤其最后一个向量 $e_b$ 是循环生成向量，整个基由它的连续幂 $N_b^ke_b$ 产生。

**定理 47.3（同特征值的交织参数）。** 若 $\lambda=\mu$，则满足 (47.1) 的全部矩形矩阵组成一个维数为 $\min(a,b)$ 的空间。具体地，解与 $\ker N_a^b$ 中的向量 $v$ 一一对应，令
$$
Ye_j=N_a^{b-j}v\qquad(1\le j\le b).
$$

**证明。** 若 $N_aY=YN_b$，取 $v=Ye_b$，因为 $e_j=N_b^{b-j}e_b$，有 $Ye_j=N_a^{b-j}v$，且 $N_a^bv=YN_b^be_b=0$。因此解完全由一个属于 $\ker N_a^b$ 的向量决定。反之任给这样的 $v$，按所示列公式定义线性映射 $Y$。对 $j\ge2$，$N_aYe_j=N_a^{b-j+1}v=Ye_{j-1}$，与 $YN_be_j$ 相同；对 $j=1$，左边为 $N_a^bv=0$，右边也为零。故交织关系成立。这个对应线性且互逆。由于 $N_a$ 是一条长度为 $a$ 的标准链，$\ker N_a^b$ 恰由前 $\min(a,b)$ 个基向量张成，故维数为 $\min(a,b)$。$\square$

**例 47.4。** 从长度为二的链到长度为三的链，设 $\lambda=\mu=0$。$v=Ye_2$ 位于 $\ker N_3^2=\operatorname{span}(e_1,e_2)$，写 $v=(u,w,0)^{\mathsf T}$。此时 $Ye_1=N_3v=(w,0,0)^\mathsf T$，故所有交织矩阵恰是
$$
Y=\begin{pmatrix}w&u\\0&w\\0&0\end{pmatrix}.
$$
其中参数 $u,w$ 独立。这说明链长三并没有给出三个自由参数，较短的长度二限制了共同的交织方向。

## 47.3 由 Jordan 块尺寸计算交换子维数

设固定矩阵 $A$ 的 Jordan 分解中，对每个不同特征值 $\lambda$，共有 $k_\lambda$ 个 Jordan 块，长度依次为
$$
m_{\lambda,1},\ldots,m_{\lambda,k_\lambda}.
$$
这里 $\lambda$ 遍历 $A$ 的全部不同特征值；每个 $m_{\lambda,i}$ 是正整数，而总和为 $n$。在这个固定分块基中，交换矩阵 $X$ 的行块和列块均按完整 Jordan 块标记。

**定理 47.5（交换子维数公式）。** 有
$$
\dim_{\mathbb C}\mathcal C(A)=
\sum_{\lambda\in\sigma(A)}
\sum_{i=1}^{k_\lambda}\sum_{j=1}^{k_\lambda}
\min(m_{\lambda,i},m_{\lambda,j}). \tag{47.2}
$$

**证明。** 相似变换不改变交换子维数，故可假设 $A$ 本身就是按所列块组成的 Jordan 矩阵。任一交换矩阵 $X$ 的块 $X_{(\lambda,i),(\mu,j)}$，因 $AX=XA$，必须满足
$$
J_{m_{\lambda,i}}(\lambda)X_{(\lambda,i),(\mu,j)}
=X_{(\lambda,i),(\mu,j)}J_{m_{\mu,j}}(\mu).
$$
若 $\lambda\ne\mu$，命题 47.2 保证该块必零；若 $\lambda=\mu$，定理 47.3 给该块的自由参数空间维数为 $\min(m_{\lambda,i},m_{\lambda,j})$。这些块方程彼此独立（因为 $A$ 是块对角矩阵），所以分别从各解空间独立选择块，正好得到全部交换矩阵。维数相加即得 (47.2)。$\square$

公式还有一种按链长度分层的写法。对每个固定特征值 $\lambda$ 与每个正整数 $t$，令
$$
c_{\lambda,t}=\#\{i:1\le i\le k_\lambda,\ m_{\lambda,i}\ge t\}.
$$
因为 $\min(a,b)=\sum_{t\ge1}\boldsymbol1_{a\ge t}\boldsymbol1_{b\ge t}$，式 (47.2) 也可写为
$$
\dim\mathcal C(A)=\sum_\lambda\sum_{t\ge1}c_{\lambda,t}^2.
$$
每个 $\lambda$ 的非零层数有限；这个表达把“两个块各自活到哪一层”的共同贡献清晰分开。

例如同一特征值有长度 $(3,2,1)$ 的三条链，维数为 $\sum_t c_t^2=3^2+2^2+1^2=14$。这大于单一长度为六的链所给的六，也小于同一特征值六个一阶块所给的三十六。在相同特征值的多条链之间，可以沿交织映射产生更多交换自由度。下一章将说明，尽管交换子代数有这么多额外变换，其中与所有这些交换矩阵再次交换的部分却恰好是原矩阵的多项式代数。

## 习题

<div data-mb-exercise="ch47-ex01">

**47.1** 对 $A=\operatorname{diag}(1,2,2,5)$，写出全部与 $A$ 交换的矩阵的块结构，计算交换子代数维数，并给出一个与 $A$ 交换但不在标准基中对角的矩阵。

</div>

<div data-mb-exercise="ch47-ex02">

**47.2** 设 $N_3$ 与 $N_2$ 为标准幂零 Jordan 块。计算从长度三的链到长度二的链的全部交织矩阵，即求解 $N_2Y=YN_3$（$Y$ 为 $2\times3$ 阶），并核对自由参数数目。

</div>

<div data-mb-exercise="ch47-ex03">

**47.3** 证明不存在非零 $2\times3$ 矩阵 $Y$ 满足 $J_2(1)Y=YJ_3(2)$；给出一个直接使用多项式 $(t-2)^3$ 的证明。

</div>

<div data-mb-exercise="ch47-ex04">

**47.4** 假设某矩阵的特征值 $0$ 对应 Jordan 块长度 $3,2,1$，特征值 $4$ 对应块长度 $2,2$。用按层计数的公式计算交换子维数，并核对矩阵本身的阶数。

</div>

<div data-mb-exercise="ch47-ex05">

**47.5** 设 $A=J_2(0)\oplus J_1(0)$。按两个 Jordan 块固定的行列顺序写出全部交换矩阵的五参数表达式，并说明哪一块由长度二的链到长度一的链交织公式得到。

</div>
