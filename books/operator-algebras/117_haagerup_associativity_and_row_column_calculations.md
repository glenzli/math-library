# 第一百一十七章　Haagerup 张量的结合性与行列次序的实质差别

普通张量积允许任意加括号，而范数张量积只有在不同括号安排给出相同范数时，才能真正获得与多重乘法相符的结合性。本章直接从 Haagerup 范数的矩阵因子出发，证明三个空间的迭代张量范数均可化为同一个三因子的乘积下确界，并小心处理从代数张量积到完成张量积的步骤。随后计算有限维行空间与列空间的两种张量次序：其中一种产生矩阵算子范数，另一种产生迹范数。这不仅是抽象的非对称性，也给出一个可以随维数增长的明确数量差异。

## 117.1　多重因子与代数结合性

设 $E,F,G$ 是算子空间，矩形矩阵范数如前章。记代数张量的矩阵组合仍用 $\odot_m$。在 $M_{p,q}(E\odot F\odot G)$ 上考虑三因子量

$$
N_3(X)=\inf\big\{\|A\|\|B\|\|C\|:
X_{ij}=\sum_{k,\ell}a_{ik}\otimes b_{k\ell}\otimes c_{\ell j}\big\},
$$

其中 $A\in M_{p,r}(E),B\in M_{r,s}(F),C\in M_{s,q}(G)$，$r,s$ 为有限尺寸。表达集合非空，因为每个条目有限纯张量分解可通过独立的中间坐标实现。

**定理 117.1（代数 Haagerup 结合性）。** 将 $E\odot F$ 和 $F\odot G$ 赋以前章的矩阵 Haagerup 范数，但暂不完成。则矩形矩阵 $X$ 的两个迭代 Haagerup 范数皆等于 $N_3(X)$。

**证明。** 先看左括号 $(E\odot F)\odot G$。对任意三因子表示，设 $D=A\odot_m B$，则 $X=D\odot_m C$。由定义 $\|D\|_h\le\|A\|\|B\|$，所以左括号范数不超过 $\|A\|\|B\|\|C\|$，取下确界得不超过 $N_3$。

反向，任取左括号表示 $X=D\odot_m C$，其中 $D\in M_{p,s}(E\odot F)$。给 $\varepsilon>0$，按 $D$ 的 Haagerup 范数定义，选 $D=A\odot_m B$ 使 $\|A\|\|B\|\le\|D\|_h+\varepsilon$。因此三因子量 $N_3(X)\le(\|D\|_h+\varepsilon)\|C\|$，令 $\varepsilon\downarrow0$，再对所有左括号表示取下确界，即得反向。右括号完全相同，不过将 $B\odot_m C$ 先合成，再利用它的矩形 Haagerup 分解获得反向。故两范数相等。证毕。

这里所有因子矩阵都允许任意中间尺寸；若人为固定 $r,s$，上述第二次因子选取可能无法进行，结合性证明就不再适用。

## 117.2　密子空间与完成的微妙之处

张量的代数结合性不自动说明已经完成的两个括号也是等距的。尤其是第二次因子分解可以使用第一次完成后出现的元素，可能降低先前的下确界。因此需要以下密子空间引理。

**引理 117.2（密子空间的等距性）。** 设 $E_0\subset E$、$F_0\subset F$ 是范数稠密复线性子空间，赋以继承的矩阵范数。对每个矩形 $X\in M_{p,q}(E_0\odot F_0)$，用 $E_0,F_0$ 算出的 Haagerup 范数等于用 $E,F$ 算出的范数。

**证明。** 后者可以使用更多因子，因此不超过前者。反向，取任意在 $E,F$ 中的因子表示 $X=A\odot_m B$。所有 $A$ 的条目和一份原始有限纯张量表达中出现的 $E_0$ 元素张成有限维空间 $E_1\subset E$；类似得到 $F_1$。选择 $E_1\cap E_0$ 的一个基，并扩展为 $E_1$ 的基。对补充的每个基向量，用 $E_0$ 的向量任意精确地范数逼近；固定交中的基不动，从而得到线性映射 $P_\varepsilon:E_1\to E_0$，在交上恒等，且对每个固定向量 $a\in E_1$ 有 $P_\varepsilon(a)\to a$。同理构造 $Q_\varepsilon:F_1\to F_0$。

因代数张量积对向量子空间的嵌入保持单射（可通过延拓基或线性投影证明），$X=A\odot_m B$ 的等式也在 $E_1\odot F_1$ 中成立。施加 $P_\varepsilon\otimes Q_\varepsilon$，原始表达中所有因子固定不动，因此

$$
X=P_\varepsilon^{(p,r)}(A)\odot_m Q_\varepsilon^{(r,q)}(B)
$$

为 $E_0,F_0$ 中的精确因子分解，并非只逼近了 $X$。各矩阵条目趋向原条目，固定矩阵尺寸的范数也趋向原范数（由逐条目范数上界之和控制）。所以用 $E_0,F_0$ 计算的下确界不超过 $\|A\|\|B\|$。对大空间的任意因子取下确界即得。证毕。

**推论 117.3（完成结合性）。** 自然的代数换括号映射唯一延拓为完全等距满射

$$
(E\otimes_h F)\otimes_h G\ \cong\ E\otimes_h(F\otimes_h G).
$$

**证明。** 考察 $E\odot F$ 在 $E\otimes_h F$ 中稠密，且矩阵范数一致。引理 117.2 表明用 $(E\odot F),G$ 计算迭代范数与用完成后的 $E\otimes_h F,G$ 一致。另一个括号同理。由定理 117.1，两完成产品在共同代数三重张量上各矩阵层完全等距。公共子空间在两者中都范数稠密：例如任取左产品的一份有限和 $\sum_j d_j\otimes g_j$，用 $E\odot F$ 的元素 $d_j'$ 逼近每个 $d_j$，纯张量范数公式及三角不等式使整体误差不超过 $\sum_j\|d_j-d_j'\|\|g_j\|$。矩阵层稠密性由固定尺寸的条目范数控制。故换括号延拓为完全等距映射，且具有稠密闭值域，即满射。证毕。

这个证明精确地区分了密子空间与任意闭子空间；引理不宣称 Haagerup 范数在所有子空间嵌入下等距，只证明了这里完成所需的稠密情形。

## 117.3　一个次序产生算子范数

令 $C_d=\operatorname{span}\{E_{i1}:1\le i\le d\}$、$R_e=\operatorname{span}\{E_{1j}:1\le j\le e\}$ 为前章行列算子空间（分别置于 $M_d,M_e$）。记 $c_i=E_{i1}$、$r_j=E_{1j}$，将张量 $\sum_{ij}x_{ij}c_i\otimes r_j$ 识别为普通 $d\times e$ 矩阵 $x=[x_{ij}]$。

**定理 117.4（列乘行的标量层范数）。** 在上述识别下，$C_d\otimes_h R_e$ 的标量层范数等于矩阵算子范数 $\|x:\mathbb C^e\to\mathbb C^d\|$。

**证明。** 任取该张量的表示 $\sum_{k=1}^r u_k\otimes v_k$，$u_k=\sum_i a_{ik}c_i$、$v_k=\sum_j b_{kj}r_j$，则对应矩阵 $x=AB$，其中 $A$ 为各列 $a_{\cdot k}$ 组成的 $d\times r$ 矩阵，$B$ 为各行 $b_{k\cdot}$ 组成的 $r\times e$ 矩阵。行矩阵 $[u_1,\ldots,u_r]$ 的范数平方为 $\|\sum_ku_ku_k^*\|=\|AA^*\|$；列矩阵 $[v_1,\ldots,v_r]^T$ 的范数平方为 $\|\sum_k v_k^*v_k\|=\|B^*B\|$。因此该张量的 Haagerup 范数就是 $\inf_{x=AB}\|A\|\|B\|$。

任何此分解都满足 $\|x\|\le\|A\|\|B\|$；反向取 $r=e$、$A=x,B=I_e$，便达到等号。证毕。

这一计算在这里仅针对标量层，未断言迹范数所需的其他矩阵层结构；但标量层区别已经足以展示非对称性。

## 117.4　反过来产生迹范数

将 $R_d\otimes_h C_e$ 的元素 $\sum_{ij}x_{ij}r_i\otimes c_j$ 仍识别为矩阵 $x$。设 $\|x\|_1=\operatorname{Tr}((x^*x)^{1/2})$ 为矩形矩阵的迹范数，即奇异值之和；$\|x\|_2=(\operatorname{Tr}(x^*x))^{1/2}$ 为 Hilbert–Schmidt 范数。

**定理 117.5（行乘列的标量层范数）。** 在上述识别下，$R_d\otimes_h C_e$ 的标量层范数等于 $\|x\|_1$。

**证明。** 对 $\sum_{k=1}^r u_k\otimes v_k$，$u_k=\sum_i a_{ik}r_i$、$v_k=\sum_j b_{kj}c_j$，对应矩阵仍为 $x=AB$。但现在 $\sum_k u_ku_k^*=(\sum_{i,k}|a_{ik}|^2)E_{11}$，$\sum_k v_k^*v_k=(\sum_{k,j}|b_{kj}|^2)E_{11}$。因此行因子和列因子的范数分别为 $\|A\|_2,\|B\|_2$；即 $\|x\|_h=\inf_{x=AB}\|A\|_2\|B\|_2$。

对任意这样的分解，写 $x=U|x|$ 为矩形极分解，$U$ 为部分等距，且 $\operatorname{Tr}(U^*x)=\|x\|_1$。则用矩阵 Hilbert–Schmidt Cauchy–Schwarz，

$$
\|x\|_1=|\operatorname{Tr}(U^*AB)|
\le\|U^*A\|_2\|B\|_2
\le\|A\|_2\|B\|_2.
$$

第一不等式可直接将 $\operatorname{Tr}(U^*AB)$ 看作 $A^*U$ 与 $B$ 的 Hilbert–Schmidt 内积；尺寸分别为 $r\times e$，第二不等式来自 $\|U^*\|\le1$。反向取 $A=U|x|^{1/2},B=|x|^{1/2}$。因为 $U^*U$ 为 $|x|$ 的支撑投影，$\|A\|_2^2=\|B\|_2^2=\operatorname{Tr}(|x|)$，恰达到等号。证毕。

当 $d=e$，考察 $z=\sum_{i=1}^d c_i\otimes r_i$，对应单位矩阵所以范数为一。交换张量因子后为 $\sum_{i=1}^d r_i\otimes c_i$，其 Haagerup 范数为 $d$。交换映射在有限维当然有界，但其范数随维数可至少增长到 $d$。这说明结合性与交换性是两个完全不同的问题；Haagerup 张量有自然结合性，却不能一般视为关于交换因子的对称等距张量范数。

## 习题

[查看本章题解](SOLUTIONS.md#第一百一十七章)

<div data-mb-exercise="ch117-ex01">

**练习 117.1（三重纯张量）。** 对 $a\in E,b\in F,c\in G$，证明三因子量 $N_3(a\otimes b\otimes c)=\|a\|\|b\|\|c\|$。

</div>

<div data-mb-exercise="ch117-ex02">

**练习 117.2（矩形算子范数组合）。** 对 $x=\begin{pmatrix}1&2\\0&0\\0&0\end{pmatrix}\in M_{3,2}(\mathbb C)$，求其对应于 $C_3\otimes_h R_2$ 与 $R_3\otimes_h C_2$ 的两个范数，并解释两者为何相同。

</div>

<div data-mb-exercise="ch117-ex03">

**练习 117.3（非秩一的差异）。** 令 $x=\operatorname{diag}(3,1,0)\in M_3$，算其两种张量次序的 Haagerup 范数，给出后一种次序中实现最优迹范数的分解。

</div>

<div data-mb-exercise="ch117-ex04">

**练习 117.4（交换的精确标量层界）。** 证明交换因子的映射 $C_d\otimes_h R_e\to R_e\otimes_h C_d$ 在标量层的范数为 $\min(d,e)$，并在对应的矩阵意义下给出达到该值的例子。逆映射的范数是多少？

</div>

<div data-mb-exercise="ch117-ex05">

**练习 117.5（秩一表示重排的乘法）。** 对 $A=M_d$ 中 $E_{i1}$、$E_{1i}$，计算 $\mu(\sum_iE_{i1}\otimes E_{1i})$ 与 $\mu(\sum_i E_{1i}\otimes E_{i1})$，并与两种 Haagerup 范数比较。为何交换因子前后乘法的输出不同？

</div>
