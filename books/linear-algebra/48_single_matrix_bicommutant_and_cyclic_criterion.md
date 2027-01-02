# 第四十八章　双交换子定理：为什么与所有对称变换都交换就只剩矩阵多项式

前章刻画了矩阵 $A$ 的交换子代数。本章研究双交换子代数的结构：既与 $A$ 交换，又与每个和 $A$ 交换的矩阵交换的矩阵，恰好是 $A$ 的多项式。利用单个循环块的交换子多项式表示、同特征值 Jordan 块间的自然商映射及多项式中国剩余定理证明该结论，并建立循环向量、最小多项式次数与交换子代数维数及交换性的等价刻画。

## 48.1 单条循环链上的交换变换

固定 $A\in M_n(\mathbb C)$（$n\ge1$），并记其交换子代数为 $\mathcal C(A)$。称非零向量 $v\in\mathbb C^n$ 为循环向量，若
$$
\{v,Av,\ldots,A^{n-1}v\}
$$
是一组基。即整个空间由 $v$ 的各次算子幂作用所得向量张成。

**引理 48.1（循环算子的交换子）。** 若 $A$ 有循环向量，则 $\mathcal C(A)=\mathbb C[A]$，其中 $\mathbb C[A]=\{p(A):p\in\mathbb C[t]\}$。而且每个交换矩阵都能唯一写为 $p(A)$，其中多项式次数小于 $n$（允许零多项式）。

**证明。** 设 $v$ 为循环向量。任取 $X\in\mathcal C(A)$，在循环基中唯一表示为
$$
Xv=c_0v+c_1Av+\cdots+c_{n-1}A^{n-1}v=p(A)v.
$$
因 $X$ 与 $A$ 交换，对每个固定的 $j\in\{0,\ldots,n-1\}$，
$$
X A^jv=A^jXv=A^jp(A)v=p(A)A^jv.
$$
两算子在循环基上的取值相同，故 $X=p(A)$。反之，任意 $p(A)$ 与 $A$ 交换。若两个次数小于 $n$ 的多项式给同一算子，其差作用于 $v$ 得零向量；循环基线性无关，故对应系数均相等，唯一性成立。$\square$

特别地，单个 Jordan 块 $J_m(\lambda)$ 有循环向量 $e_m$，因为对 $N=J_m(\lambda)-\lambda I$，向量 $N^ke_m$（$0\le k<m$）构成逆序标准链基，而 $J_m(\lambda)$ 的幂与 $N$ 的幂可相互表示为线性组合，张成空间相同。因此单块的交换子代数可以完全用幂零部分的多项式描述。

## 48.2 与所有交换矩阵交换的集合

定义 $A$ 的双交换子代数为
$$
\mathcal C^2(A)=\{X\in M_n(\mathbb C):XY=YX\text{ 对所有 }Y\in\mathcal C(A)\text{ 成立}\}.
$$
因为 $A$ 本身属于 $\mathcal C(A)$，有 $\mathcal C^2(A)\subseteq\mathcal C(A)$；另一方面，任意矩阵多项式 $p(A)$ 与每个 $Y\in\mathcal C(A)$ 交换，故
$$
\mathbb C[A]\subseteq\mathcal C^2(A)\subseteq\mathcal C(A).
$$
当 $A$ 有循环向量时，引理 48.1 表明三者相等。以下证明即使 $A$ 没有循环向量，第一个包含关系仍为等式。

**定理 48.2（单矩阵双交换子定理）。** 对任意有限阶复矩阵 $A$，
$$
\mathcal C^2(A)=\mathbb C[A].
$$

**证明。** 相似变换在相应交换子代数、双交换子代数及矩阵多项式代数之间诱导代数同构，因此取 $A$ 为 Jordan 块对角矩阵
$$
A=\bigoplus_{\lambda\in\sigma(A)}\bigoplus_{i=1}^{k_\lambda}J_{m_{\lambda,i}}(\lambda).
$$
固定 $X\in\mathcal C^2(A)$。对每个 Jordan 块，以该块为值域、以其余块的直和为核的坐标投影 $P_{\lambda,i}$ 与块对角矩阵 $A$ 交换，故属于 $\mathcal C(A)$。因此 $X$ 与每个这样的投影交换。对任一属于某块的向量 $v$，$P_{\lambda,i}v=v$ 及 $XP_{\lambda,i}=P_{\lambda,i}X$ 推出 $Xv=P_{\lambda,i}Xv$，故 $X$ 保持该块空间。于是 $X$ 在原 Jordan 分块下为块对角矩阵。

又因为 $A\in\mathcal C(A)$，$X$ 与 $A$ 交换；所以每个固定块上的限制 $X_{\lambda,i}$ 与对应的 $J_{m_{\lambda,i}}(\lambda)$ 交换。由单条循环链上的引理 48.1，该限制为幂零部分 $N_{m_{\lambda,i}}$ 的某个多项式：
$$
X_{\lambda,i}=p_{\lambda,i}(N_{m_{\lambda,i}}),\qquad
\deg p_{\lambda,i}<m_{\lambda,i}.
$$
还须证明同一特征值的各块多项式均为同一多项式的相应截断。

固定一个特征值 $\lambda$，从相应 Jordan 块中选取一个最大块，其长度为 $M=\max_i m_{\lambda,i}$，记其多项式为 $p(t)$。对另一个长度 $b\le M$ 的块，记多项式为 $q(t)$。将长度为 $a$ 的 Jordan 链空间识别为 $\mathbb C[t]/(t^a)$，其中乘以 $t$ 的作用表示标准幂零块（选择对应于最后一个链向量的循环生成元 $1$）。由于 $b\le M$，有自然满射
$$
Q:\mathbb C[t]/(t^M)\longrightarrow \mathbb C[t]/(t^b),
\qquad [h(t)]\longmapsto[h(t)] .
$$
该满射与乘 $t$ 的作用相容，因而也与两块的 $\lambda I+N$ 作用相容。于是将 $Q$ 放在从最大块到目标块的单一非零矩形位置、其余矩形块均取零，得到一个属于 $\mathcal C(A)$ 的矩阵。$X$ 与它交换，考察该矩形块得到
$$
q(N_b)Q=Qp(N_M).
$$
令此等式作用于最大链的生成元 $[1]$，得 $q(t)\equiv p(t)\pmod{t^b}$。由于目标 Jordan 块任意，固定特征值上的全部 $p_{\lambda,i}$ 均为所选最大块多项式 $p_\lambda(t)$ 在相应长度处的截断。若两个块大小均等于最大块长，模 $t^M$ 的等式同样使两个多项式相等。

最后设 $M_\lambda=\max_i m_{\lambda,i}$。对不同的特征值 $\lambda$，多项式 $(z-\lambda)^{M_\lambda}$ 两两互素。由多项式中国剩余定理，存在一个多项式 $P(z)$ 满足
$$
P(z)\equiv p_\lambda(z-\lambda)\pmod{(z-\lambda)^{M_\lambda}}
\qquad(\lambda\in\sigma(A)).
$$
代入各个大小 $m_{\lambda,i}\le M_\lambda$ 的块 $J_{m_{\lambda,i}}(\lambda)$，由于不低于相应块长的幂零矩阵各次幂均为零，得到
$$
P(J_{m_{\lambda,i}}(\lambda))=p_{\lambda,i}(N_{m_{\lambda,i}})
=X_{\lambda,i}.
$$
因此 $P(A)=X$。于是 $\mathcal C^2(A)\subseteq\mathbb C[A]$，综合前述包含关系即得定理。$\square$

证明中为每个固定特征值选出最大块，再通过同特征值的块间自然商映射比较多项式。这里的相容条件并非要求不同块上多项式形式逐字相同；对于较小的块，相容关系由最大块多项式模相应幂零次数的截断决定。

## 48.3 最小多项式给出双交换子的确切维数

记 $m_A(z)$ 是 $A$ 的首一最小多项式，即满足 $m_A(A)=0$ 的最小次数首一多项式。Jordan 标准形给
$$
m_A(z)=\prod_{\lambda\in\sigma(A)}(z-\lambda)^{M_\lambda},
\quad M_\lambda=\max_i m_{\lambda,i},
$$
事实上，对任一多项式 $p$ 及 $m$ 阶块 $J_m(\lambda)=\lambda I+N_m$，将 $p(z)$ 按 $(z-\lambda)$ 的幂展开为 $p(z)=\sum_{j\ge0}c_j(z-\lambda)^j$，则 $p(J_m(\lambda))=\sum_{j=0}^{m-1}c_jN_m^j$。作用于循环生成向量 $e_m$，所得 $\sum_{j=0}^{m-1}c_j e_{m-j}$ 为零当且仅当所有这些系数为零。因此 $p(J_m(\lambda))=0$ 当且仅当 $(z-\lambda)^m\mid p(z)$。在各 Jordan 块上同时零化等价于对每个不同的 $\lambda$ 均有 $(z-\lambda)^{M_\lambda}\mid p(z)$；这些因子两两互素，故它们的乘积恰是首一最小零化多项式。

**推论 48.3。** 双交换子代数作为带单位代数同构于
$$
\mathcal C^2(A)\cong \mathbb C[z]/(m_A(z)),
\qquad
\dim \mathcal C^2(A)=\deg m_A=\sum_{\lambda}M_\lambda.
$$

**证明。** 求值映射 $\mathbb C[z]\to M_n(\mathbb C)$，$p\mapsto p(A)$，是带单位代数同态。其像为 $\mathbb C[A]=\mathcal C^2(A)$；核为最小多项式生成的主理想：任何 $p(A)=0$ 的多项式作除法 $p=q\,m_A+r$，其中 $\deg r<\deg m_A$，得 $r(A)=0$。若 $r\ne0$，除以首项系数得到更低次数首一零化多项式，违背最小性。因此 $r=0$，即核恰为 $(m_A)$。由代数同构定理得所述商代数同构；商中的余式 $1,z,\ldots,z^{\deg m_A-1}$ 构成一组基，故得到维数。$\square$

例如两块 $J_2(0)\oplus J_1(0)$ 之最小多项式为 $z^2$，双交换子只有两维，即所有 $aI+bA$。上一章则算出这个矩阵的交换子代数有五维。该例中与 $A$ 交换的条件严格弱于与所有和 $A$ 交换的矩阵交换的条件。

## 48.4 何时交换子代数本身也交换

**定理 48.4（循环性及其等价刻画）。** 对复矩阵 $A$，以下条件等价：

1. $A$ 有循环向量。
2. $\deg m_A=n$，其中 $m_A$ 为最小多项式。
3. 在 Jordan 标准形中，每个不同特征值恰有一个 Jordan 块。
4. $\dim\mathcal C(A)=n$。
5. $\mathcal C(A)$ 为交换代数。

**证明。** 若有循环向量 $v$，任何低于 $n$ 次的非零多项式不能零化 $A$，否则作用于 $v$ 即得到循环基的非平凡线性关系。由 Cayley–Hamilton 定理（或者 Jordan 形式的最小多项式公式），$\deg m_A\le n$，故 $1\Rightarrow2$。

Jordan 形式中
$$
n=\sum_{\lambda}\sum_{i=1}^{k_\lambda}m_{\lambda,i},
\qquad
\deg m_A=\sum_\lambda M_\lambda .
$$
每个 $\lambda$ 的最大块长等于该组全部块长之和，当且仅当该组只有一个块（各块大小均为正整数）。因此 $2\Leftrightarrow3$。

若每个特征值恰有一个 Jordan 块，令 $v$ 为各 Jordan 块循环生成向量的和。若多项式 $P$ 满足 $P(A)v=0$，取各块上的坐标投影得 $P(J_{M_\lambda}(\lambda))$ 使该块循环生成向量映为零；因为生成向量循环，且该多项式算子与 Jordan 块交换，故它零化整个块，因而 $(z-\lambda)^{M_\lambda}\mid P$ 对每个 $\lambda$ 成立。因此 $m_A\mid P$。由于 $\deg m_A=n$，不存在非零且次数低于 $n$ 的 $P$ 满足 $P(A)v=0$，所以 $v,Av,\ldots,A^{n-1}v$ 线性无关，构成一组基。这证明 $3\Rightarrow1$。

由上一章公式 (47.2)，其中 $i=j$ 的各项之和为 $n$，其他同一特征值下不同块的有序对对应项均严格为正。因此 $\dim\mathcal C(A)\ge n$；等号恰在每个特征值仅有一块时成立，得 $3\Leftrightarrow4$。

最后 $1\Rightarrow5$ 来自引理 48.1，因为矩阵多项式彼此交换。若 $\mathcal C(A)$ 是交换代数，则其中任何元素都与其中全部元素交换，故 $\mathcal C(A)\subseteq\mathcal C^2(A)$，反向包含关系已成立。定理 48.2 及推论 48.3 给 $\dim\mathcal C(A)=\deg m_A\le n$；而刚证明的维数下界为 $n$，所以必须 $\deg m_A=n$，即 $5\Rightarrow2$。五个条件等价。$\square$

这些条件没有要求 $A$ 可对角化。单个 Jordan 块即使不可对角化，仍有循环向量，其交换子代数也是交换的；反之一个可对角化矩阵若存在重特征值，则对应多个一阶 Jordan 块，由条件3与条件5的等价性，其交换子代数必非交换代数。同时对角化的存在性与交换子代数为交换代数是不同性质。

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
