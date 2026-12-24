# 第四十八章　双交换子定理：为什么与所有对称变换都交换就只剩矩阵多项式

上一章计算了与给定矩阵 $A$ 交换的全部矩阵。这个集合往往很大，例如重特征值可以允许一个完整的矩阵块任意变化，多个同特征值的 Jordan 链之间也能产生许多交织映射。现在反过来询问：哪些矩阵不仅与 $A$ 交换，而且与每一个已经与 $A$ 交换的矩阵都交换？有限维复矩阵的答案非常明确：恰是 $A$ 的多项式。本章从单条循环链的参数唯一性出发，借助同特征值不同链长之间的自然商映射证明这一双交换子定理，并说明它与最小多项式、循环向量及交换子代数的交换性有怎样的等价关系。

## 48.1 单条循环链上的交换变换

固定 $A\in M_n(\mathbb C)$（$n\ge1$），并记其交换子代数为 $\mathcal C(A)$。称非零向量 $v\in\mathbb C^n$ 为循环向量，若
$$
\{v,Av,\ldots,A^{n-1}v\}
$$
是一组基。也就是说整个空间都可以由 $v$ 的连续算子幂生成。

**引理 48.1（循环算子的交换子）。** 若 $A$ 有循环向量，则 $\mathcal C(A)=\mathbb C[A]$，其中 $\mathbb C[A]=\{p(A):p\in\mathbb C[t]\}$。而且每个交换矩阵都能唯一写为 $p(A)$，其中多项式次数小于 $n$（允许零多项式）。

**证明。** 设 $v$ 为循环向量。任取 $X\in\mathcal C(A)$，在循环基中可唯一表示
$$
Xv=c_0v+c_1Av+\cdots+c_{n-1}A^{n-1}v=p(A)v.
$$
因 $X$ 与 $A$ 交换，对每个固定的 $j\in\{0,\ldots,n-1\}$，
$$
X A^jv=A^jXv=A^jp(A)v=p(A)A^jv.
$$
两算子在一组基的每个向量上相同，故 $X=p(A)$。反之任意 $p(A)$ 显然与 $A$ 交换。若两个次数小于 $n$ 的多项式给同一算子，对 $v$ 应用其差为零；循环基线性无关，故全部系数差为零，唯一性成立。$\square$

特别地，单个 Jordan 块 $J_m(\lambda)$ 有循环向量 $e_m$，因为对 $N=J_m(\lambda)-\lambda I$，向量 $N^ke_m$（$0\le k<m$）是反序标准链基，而 $J_m(\lambda)$ 的幂与 $N$ 的幂相互作有限线性组合，张成空间相同。因此单块的交换子代数可以完全用幂零部分的多项式描述。

## 48.2 与所有交换矩阵交换的集合

定义 $A$ 的双交换子代数为
$$
\mathcal C^2(A)=\{X\in M_n(\mathbb C):XY=YX\text{ 对所有 }Y\in\mathcal C(A)\text{ 成立}\}.
$$
因为 $A$ 本身属于 $\mathcal C(A)$，有 $\mathcal C^2(A)\subseteq\mathcal C(A)$；而任意矩阵多项式 $p(A)$ 与每个 $Y\in\mathcal C(A)$ 交换，故
$$
\mathbb C[A]\subseteq\mathcal C^2(A)\subseteq\mathcal C(A).
$$
当 $A$ 有循环向量时，引理 48.1 已经迫使三者相等。下面将证明最左边的包含实际总是等号，即使 $A$ 没有循环向量。

**定理 48.2（单矩阵双交换子定理）。** 对任意有限阶复矩阵 $A$，
$$
\mathcal C^2(A)=\mathbb C[A].
$$

**证明。** 相似变换同时保持两个交换子代数和矩阵多项式代数，因此取 $A$ 为固定 Jordan 块对角形
$$
A=\bigoplus_{\lambda\in\sigma(A)}\bigoplus_{i=1}^{k_\lambda}J_{m_{\lambda,i}}(\lambda).
$$
固定 $X\in\mathcal C^2(A)$。对每个 Jordan 块，沿全部其他块投影掉的坐标投影 $P_{\lambda,i}$ 与块对角矩阵 $A$ 交换，故属于 $\mathcal C(A)$。因此 $X$ 与每个这样的投影交换。对任一属于某块的向量 $v$，$P_{\lambda,i}v=v$ 及 $XP_{\lambda,i}=P_{\lambda,i}X$ 给 $Xv=P_{\lambda,i}Xv$，故 $X$ 保持该块空间。于是 $X$ 自身沿原 Jordan 分块为块对角矩阵。

又因为 $A\in\mathcal C(A)$，$X$ 与 $A$ 交换；所以每个固定块上的限制 $X_{\lambda,i}$ 与对应的 $J_{m_{\lambda,i}}(\lambda)$ 交换。由单条循环链上的引理 48.1，该限制为幂零部分 $N_{m_{\lambda,i}}$ 的某个多项式：
$$
X_{\lambda,i}=p_{\lambda,i}(N_{m_{\lambda,i}}),\qquad
\deg p_{\lambda,i}<m_{\lambda,i}.
$$
只需证明同一特征值的这些多项式实际上来自同一个多项式的不同截断。

固定一个特征值 $\lambda$，在其所有块中选一块最大长度 $M=\max_i m_{\lambda,i}$，记其多项式为 $p(t)$。对另一个长度 $b\le M$ 的块，记多项式为 $q(t)$。将长度 $a$ 的 Jordan 链空间识别为 $\mathbb C[t]/(t^a)$，其中乘以 $t$ 正好代表标准幂零块（选择对应于最后一个链向量的循环生成元 $1$）。由于 $b\le M$，有自然满射
$$
Q:\mathbb C[t]/(t^M)\longrightarrow \mathbb C[t]/(t^b),
\qquad [h(t)]\longmapsto[h(t)] .
$$
它与乘 $t$ 的作用相容，自然也与两块中的 $\lambda I+N$ 作用相容。于是将 $Q$ 放在从最大块到目标块的单一非零矩形位置、其余块全放零，得到一个属于 $\mathcal C(A)$ 的矩阵。$X$ 与它交换，读取该矩形位置即
$$
q(N_b)Q=Qp(N_M).
$$
将此等式施加于最大链的生成元 $[1]$，得 $q(t)\equiv p(t)\pmod{t^b}$。由于目标块任意，固定特征值上的全部 $p_{\lambda,i}$ 都是同一个最大块多项式 $p_\lambda(t)$ 在相应长度处的截断。若两个块同为最大长度，模 $t^M$ 的等式同样迫使两多项式完全一致。

最后设 $M_\lambda=\max_i m_{\lambda,i}$。对不同的特征值 $\lambda$，多项式 $(z-\lambda)^{M_\lambda}$ 两两互素。由多项式中国剩余定理，存在一个多项式 $P(z)$ 满足
$$
P(z)\equiv p_\lambda(z-\lambda)\pmod{(z-\lambda)^{M_\lambda}}
\qquad(\lambda\in\sigma(A)).
$$
代入各个长度 $m_{\lambda,i}\le M_\lambda$ 的块 $J_{m_{\lambda,i}}(\lambda)$，因为超出该长度的幂零幂为零，得到
$$
P(J_{m_{\lambda,i}}(\lambda))=p_{\lambda,i}(N_{m_{\lambda,i}})
=X_{\lambda,i}.
$$
因此 $P(A)=X$。于是 $\mathcal C^2(A)\subseteq\mathbb C[A]$，与初始包含合并得定理。$\square$

证明中为每个固定特征值选出最大块，再经相同特征值下的链长度商映射进行比较。这比简单要求每个块上的多项式形式相同要精确：对于尺寸较小的块，真正可比较的是最大多项式在模对应幂零次数意义下的截断。

## 48.3 最小多项式给出双交换子的确切维数

记 $m_A(z)$ 是 $A$ 的首一最小多项式，即满足 $m_A(A)=0$ 的最小次数首一多项式。Jordan 标准形给
$$
m_A(z)=\prod_{\lambda\in\sigma(A)}(z-\lambda)^{M_\lambda},
\quad M_\lambda=\max_i m_{\lambda,i},
$$
因为对固定特征值的每一个 Jordan 块，幂零部分恰在等于该块长度处消失。

**推论 48.3。** 双交换子代数作为带单位代数同构于
$$
\mathcal C^2(A)\cong \mathbb C[z]/(m_A(z)),
\qquad
\dim \mathcal C^2(A)=\deg m_A=\sum_{\lambda}M_\lambda.
$$

**证明。** 评价映射 $\mathbb C[z]\to M_n(\mathbb C)$，$p\mapsto p(A)$，是带单位代数同态。其像为 $\mathbb C[A]=\mathcal C^2(A)$；核为最小多项式生成的主理想：任何 $p(A)=0$ 的多项式作除法 $p=q\,m_A+r$，其中 $\deg r<\deg m_A$，得 $r(A)=0$。若 $r\ne0$，除以首项系数得到更低次数首一零化多项式，违背最小性。因此 $r=0$，即核恰为 $(m_A)$。商代数同构随之成立；商中的余式 $1,z,\ldots,z^{\deg m_A-1}$ 给一组基，故得到维数。$\square$

例如两块 $J_2(0)\oplus J_1(0)$ 之最小多项式为 $z^2$，双交换子只有两维，即所有 $aI+bA$。上一章则算出这个矩阵的交换子代数有五维。这说明“与 $A$ 交换”通常远弱于“与所有与 $A$ 交换的矩阵交换”。

## 48.4 何时交换子代数本身也交换

**定理 48.4（循环性及其等价刻画）。** 对复矩阵 $A$，以下条件等价：

1. $A$ 有循环向量。
2. $\deg m_A=n$，其中 $m_A$ 为最小多项式。
3. 在 Jordan 标准形中，每个不同特征值恰有一个 Jordan 块。
4. $\dim\mathcal C(A)=n$。
5. $\mathcal C(A)$ 为交换代数。

**证明。** 若有循环向量 $v$，任何低于 $n$ 次的非零多项式不能零化 $A$，否则施加于 $v$ 会给循环基非平凡线性关系。由 Cayley–Hamilton 定理（或者 Jordan 形式的最小多项式公式），$\deg m_A\le n$，故 $1\Rightarrow2$。

Jordan 形式中
$$
n=\sum_{\lambda}\sum_{i=1}^{k_\lambda}m_{\lambda,i},
\qquad
\deg m_A=\sum_\lambda M_\lambda .
$$
每个 $\lambda$ 的最大块长等于该组全部块长之和，当且仅当该组只有一个块（所有块长正）。因此 $2\Leftrightarrow3$。

若每个特征值恰有一个 Jordan 块，令 $v$ 为各 Jordan 块循环生成向量的和。若多项式 $P$ 满足 $P(A)v=0$，逐块投影可知 $P(J_{M_\lambda}(\lambda))$ 零化该块的生成向量；因为生成向量循环，它便零化整个块，故 $(z-\lambda)^{M_\lambda}\mid P$ 对每个 $\lambda$ 成立。因此 $m_A\mid P$。由于 $\deg m_A=n$，不存在非零且次数低于 $n$ 的 $P$ 满足 $P(A)v=0$，所以 $v,Av,\ldots,A^{n-1}v$ 线性无关，组成一组基。这证明 $3\Rightarrow1$。

由上一章公式 (47.2)，其中 $i=j$ 的全部项之和恰为 $n$，其余同一特征值下不同块对的项均严格正。因此 $\dim\mathcal C(A)\ge n$；等号恰在每个特征值仅有一块时成立，得 $3\Leftrightarrow4$。

最后 $1\Rightarrow5$ 来自引理 48.1，因为矩阵多项式彼此交换。若 $\mathcal C(A)$ 是交换代数，则其中任何元素都与其中全部元素交换，故 $\mathcal C(A)\subseteq\mathcal C^2(A)$，另一包含始终成立。定理 48.2 及推论 48.3 给 $\dim\mathcal C(A)=\deg m_A\le n$；而刚证明的维数下界为 $n$，所以必须 $\deg m_A=n$，即 $5\Rightarrow2$。所有刻画得证。$\square$

这些条件没有要求 $A$ 可对角化。单一 Jordan 块即使不可对角化，仍有循环向量，其交换子代数也是交换的；反之一个可对角化矩阵若存在重特征值，则对应多个一阶 Jordan 块，其交换子代数便通常不交换。“共同对角化”与这里的“交换子代数本身交换”是不同层次的问题。

## 习题

<div data-mb-exercise="ch48-ex01">

**48.1** 令 $A=J_3(0)$。找一个循环向量，按引理 48.1 写出所有与 $A$ 交换的矩阵的三参数形式，并验证它们两两交换。

</div>

<div data-mb-exercise="ch48-ex02">

**48.2** 令 $A=J_2(0)\oplus J_1(0)$。计算 $m_A(z)$、交换子维数与双交换子维数，并写出双交换子的二参数矩阵形状。

</div>

<div data-mb-exercise="ch48-ex03">

**48.3** 令 $A=J_3(2)\oplus J_2(2)\oplus J_1(5)$。求最小多项式、交换子维数及双交换子维数；判断该矩阵是否具有循环向量，并给出同一特征值 $2$ 上两块多项式之间的截断相容要求。

</div>

<div data-mb-exercise="ch48-ex04">

**48.4** 对 $A=\operatorname{diag}(1,1,2)$，构造两个均与 $A$ 交换但彼此不交换的矩阵，并用双交换子定理描述全部再次与两者及任意其他交换矩阵交换的矩阵。

</div>

<div data-mb-exercise="ch48-ex05">

**48.5** 令 $A=J_2(0)\oplus J_1(3)$，按标准基将 $v$ 取为两个 Jordan 块的循环生成向量之和，即 $v=e_2+e_3$。计算 $v,Av,A^2v$，直接检验线性无关，并与定理 48.4 的五种等价刻画相互核对。

</div>
