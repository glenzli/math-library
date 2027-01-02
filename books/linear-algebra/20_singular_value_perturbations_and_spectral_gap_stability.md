# 第二十章　奇异值靠得住，奇异方向要看间隔

矩阵的奇异值对算子范数扰动具有 Lipschitz 稳定性，但对应奇异子空间的稳定性依赖目标奇异值与其余奇异值间的谱间隔。本章由奇异值的极小极大原理证明数值扰动界，并借助自伴扩张和 Sylvester 方程估计奇异子空间的变化。

## 20.1 误差大小直接控制奇异值

以下用 $\|\cdot\|_{\mathrm{op}}$ 表示欧氏算子范数。

**命题 20.1（奇异值的扰动界）。** 对大小相同的矩阵 $A,\widetilde A$，令 $\varepsilon=\|\widetilde A-A\|_{\mathrm{op}}$。对每个奇异值下标 $j$，
$$
|\sigma_j(\widetilde A)-\sigma_j(A)|\le\varepsilon .
\tag{20.1}
$$
因而若一个数值秩阈值 $\tau$ 与 $A$ 的全部奇异值相距严格超过 $\varepsilon$，严格超过 $\tau$ 的项数不会因这一扰动改变。

**证明。** 对每个单位向量 $x$，反三角不等式给 $\bigl|\|\widetilde A x\|_2-\|Ax\|_2\bigr|\le\varepsilon$。将这对上下界先在每个固定试探空间内取最小，再对所有同维空间取最大，由式（19.1）即得式（20.1）。阈值条件意味着每项的整个误差区间都在阈值的同一侧，故计数不变。

## 20.2 将左右方向合到一个自伴矩阵

若 $A:\mathbb F^n\to\mathbb F^m$，定义下列自伴分块矩阵：
$$
\mathcal H(A)=\begin{pmatrix}0&A\\ A^*&0\end{pmatrix}
\quad\text{作用在 }\mathbb F^m\oplus\mathbb F^n .
\tag{20.2}
$$

**命题 20.2（自伴扩张的谱）。** 若 $Av_i=\sigma_i u_i,\ A^*u_i=\sigma_i v_i$ 且 $\sigma_i>0$，则 $w_i^\pm=(u_i,\pm v_i)/\sqrt2$ 分别是 $\mathcal H(A)$ 的 $\pm\sigma_i$ 特征向量。其余方向是零特征空间 $\ker A^*\oplus\ker A$。特别地 $\|\mathcal H(E)\|_{\mathrm{op}}=\|E\|_{\mathrm{op}}$。

**证明。** 将两个分量代入分块矩阵，验证相应的特征方程。由左右奇异基的标准正交性，所列正、负特征向量构成标准正交组；零特征空间可由分块矩阵的核直接确定。对应非零特征值的标准正交向量有 $2\operatorname{rank}A$ 个，零特征空间维数为 $m+n-2\operatorname{rank}A$；两者之和等于空间维数，故该谱分解完备。将同一结论用于 $E$，最大绝对特征值就是 $\sigma_1(E)$，亦即它的算子范数。

## 20.3 谱间隔怎样挡住子空间转动

记 $p=\min(m,n)$，补约定 $\sigma_{p+1}(A)=0$。选 $1\le k\le p$，且
$$
g=\sigma_k(A)-\sigma_{k+1}(A)>0,\qquad \varepsilon<g.
$$
设 $P$ 为 $\mathcal H(A)$ 的前 $k$ 个正特征值（按非增次序计重数）对应的谱投影，$\widetilde W$ 的列为 $\mathcal H(\widetilde A)$ 的前 $k$ 个正单位特征向量。前者的选定谱块与其余谱分离，后者的边界特征值有重数时，可在相应特征空间中任选所需维数的子空间并取标准正交基。由命题 20.1，所选扰动奇异值均为正。对于任意这样的标准正交特征向量组，将一列写为 $w_i=(a_i,b_i)$，其正特征值为 $\sigma_i$，则 $\widetilde A b_i=\sigma_i a_i$、$\widetilde A^*a_i=\sigma_i b_i$，从而 $\|a_i\|^2=\|b_i\|^2=1/2$。若两列的特征值不同，$a_i,a_j$ 分别属于 $\widetilde A\widetilde A^*$ 的不同特征空间，$b_i,b_j$ 分别属于 $\widetilde A^*\widetilde A$ 的不同特征空间，故各自正交；若两列特征值相同，则由上述两个方程及伴随关系得 $\langle a_i,a_j\rangle=\langle b_i,b_j\rangle$，而正交的 $w_i,w_j$ 使两项之和为零，故各自亦正交。因此令 $\widetilde u_i=\sqrt2a_i$、$\widetilde v_i=\sqrt2b_i$ 即得成对的标准正交左右奇异向量。后文的 $\widetilde U,\widetilde V$ 均由这同一选择得到，所以 $\widetilde W=\begin{pmatrix}\widetilde U\\\widetilde V\end{pmatrix}/\sqrt2$。

**定理 20.3（跨谱间隔的子空间误差）。** 有
$$
\|(I-P)\widetilde W\|_{\mathrm{op}}\le\frac{\varepsilon}{g-\varepsilon}.
\tag{20.3}
$$
设 $P_{\mathrm L},P_{\mathrm R}$ 分别投影到 $A$ 的前 $k$ 维左、右奇异空间；用 $\widetilde U,\widetilde V$ 表示 $\widetilde A$ 对应的成对奇异向量列矩阵。则对任意 $z\in\mathbb F^k$，
$$
\bigl(\|(I-P_{\mathrm L})\widetilde U z\|^2+
\|(I-P_{\mathrm R})\widetilde V z\|^2\bigr)^{1/2}
\le \frac{\sqrt2\,\varepsilon}{g-\varepsilon}\,\|z\|.
\tag{20.4}
$$
若 $\varepsilon<g/2$，扰动矩阵的第 $k$ 个奇异值与下一条之间也有严格间隔，故两边比较的是明确划定的子空间。

**证明。** 命题 20.1 给 $\sigma_k(\widetilde A)\ge\sigma_k(A)-\varepsilon>0$，因而相应正特征向量存在。将 $H=\mathcal H(A)$ 限制到 $\operatorname{im}(I-P)$，记为 $D$。其最大特征值至多 $\sigma_{k+1}(A)$；若已选取全部正特征值对应的子空间，剩余谱只可能非正，同样适用。令 $\widetilde\Lambda$ 为前 $k$ 个扰动奇异值构成的对角阵，$X=(I-P)\widetilde W$，$F=(I-P)\mathcal H(\widetilde A-A)\widetilde W$。将扰动矩阵的特征方程正交投影至该补空间，得到
$$
X\widetilde\Lambda-DX=F.
\tag{20.5}
$$
置 $b=\sigma_{k+1}(A)$、$a=\sigma_k(\widetilde A)$。两者之间的间隔至少为 $g-\varepsilon>0$。对中点 $c=(a+b)/2$，直接微分
$$
Y(t)=e^{t(D-cI)}X e^{-t(\widetilde\Lambda-cI)}
$$
可得 $Y'(t)=-e^{t(D-cI)}F e^{-t(\widetilde\Lambda-cI)}$。两个指数的算子范数乘积至多 $e^{-(a-b)t}$，因此 $Y(t)\to0$。在非负实轴上积分可得 $X$ 的积分表示，范数不超过 $\|F\|_{\mathrm{op}}/(a-b)$。由命题 20.2，$\|F\|_{\mathrm{op}}\le\varepsilon$，故得到式（20.3）。

投影 $\operatorname{diag}(P_{\mathrm L},P_{\mathrm R})$ 的像包含 $\operatorname{im}P$，因为后者由 $(u_i,v_i)/\sqrt2$ 张成。到较大子空间的距离不超过到较小子空间的距离，对 $\widetilde W z=(\widetilde U z,\widetilde V z)/\sqrt2$ 应用即得式（20.4）。最后由式（20.1），扰动后的间隔不小于 $g-2\varepsilon$；若 $k=p$，末尾补记的奇异值仍为零，间隔亦满足此下界。

上述估计针对由一组相邻奇异值确定的整个奇异子空间，而非重特征值空间中任意选取的个别基向量。当相邻奇异值的间隔较小时，应将扰动范数与该间隔比较，才能判断子空间是否稳定。

## 习题

[本章习题解答](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 设 $A=\operatorname{diag}(5,2,0.3,0.1)$，扰动的算子范数不超过 $0.2$。说明在阈值一处数值秩不变；在阈值 $0.3$ 处给一个同样大小的扰动使数值秩改变。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 对 $A=\begin{pmatrix}3&0&0\\0&1&0\end{pmatrix}$，写出自伴扩张的全部特征值，给一组标准正交特征向量。说明矩形矩阵自伴扩张中的额外维数为什么对应零特征值。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 任取 $\delta>0$，令 $A=\operatorname{diag}(1+\delta,1)$、$\widetilde A=\operatorname{diag}(1,1+\delta)$。求奇异值变化、扰动范数、谱间隔及两个主方向的夹角。说明单独的小误差不能保证主要方向稳定。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 取 $A=\operatorname{diag}(4,1)$、$\widetilde A=A+\begin{pmatrix}0&1/2\\1/2&0\end{pmatrix}$。求两个第一左奇异方向夹角的正弦，并与式（20.4）给出的上界比较。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 保留 $P$ 与 $b=\sigma_{k+1}(A)$ 的记号。给定单位向量 $w$ 及实数 $\alpha>b$，证明 $\|(I-P)w\|\le\|\mathcal H(A)w-\alpha w\|/(\alpha-b)$。对 $A=\operatorname{diag}(5,2)$、$k=1$，取 $w=\sqrt3\,w_1^+/2+w_2^+/2$、$\alpha=5$，验证这一判据可以取等。

</div>
