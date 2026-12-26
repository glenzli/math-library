# 习题解答

## 第一章

[返回第一章习题](01_lattices_and_maximal_matrix_orders.md#习题)

<div data-mb-solution="answer-ord-01-scaled-lattice" data-mb-for="ord-01-scaled-lattice">

**1.1。** 取 $g=\operatorname{diag}(\pi^2,1)$，由共轭公式
$$
\mathcal O(L)=\begin{pmatrix}R&\pi^2R\\\pi^{-2}R&R\end{pmatrix}.
$$
作用在 $\pi^2 e_1$ 上时，第二坐标是 $\pi^2 a_{21}$，要求它在 $R$ 内，所以 $a_{21}$ 可以有 $\pi^2$ 的分母。作用在 $e_2$ 上时，第一坐标须在 $\pi^2R$，所以 $a_{12}$ 必须被 $\pi^2$ 整除。

</div>

<div data-mb-solution="answer-ord-01-full-lattice-not-order" data-mb-for="ord-01-full-lattice-not-order">

**1.2。** 两者分别以 $\pi^{-1}E_{ij}$ 或 $\pi E_{ij}$ 为 $R$-基，且在 $K$ 上张成全矩阵空间，故为满格。但 $\pi^{-1}E_{11}$ 的平方为 $\pi^{-2}E_{11}$，不在 $\pi^{-1}M_d(R)$ 内，所以前一个格不闭于乘法。后一个格虽闭于乘法，因为 $\pi^2R\subseteq\pi R$，却不含单位，故也不是整阶。

</div>

<div data-mb-solution="answer-ord-01-stable-two-lattices" data-mb-for="ord-01-stable-two-lattices">

**1.3。** 单位属于 $\mathcal B$，矩阵相乘时左下格仍由至少有一个因子在 $\pi R$ 的两项相加得到，因此乘积仍在 $\mathcal B$。四个矩阵单位中只把 $E_{21}$ 换成 $\pi E_{21}$，即得到一组 $R$-基，所以它是满格。$L=\mathcal B R^2=R^2$，因为 $\mathcal B\subset M_2(R)$ 且含单位。另取 $L'=R e_1\oplus\pi R e_2$，对 $A\in\mathcal B$，$Ae_1$ 的第二个坐标在 $\pi R$，$A(\pi e_2)$ 的第二个坐标也在 $\pi R$，两个第一坐标都在 $R$，所以 $AL'\subseteq L'$。这张格的两坐标刻度分别是 $0,1$，不同于标准格的共同刻度，故不位似。

</div>

<div data-mb-solution="answer-ord-01-nilpotent-entry" data-mb-for="ord-01-nilpotent-entry">

**1.4。** 取 $L=R e_1\oplus\pi R e_2$，例 1.4 给出 $\pi^{-1}E_{12}\in\mathcal O(L)$。若它与 $E_{21}$ 都属于一个整阶，乘积 $\pi^{-1}E_{11}$ 及所有正整数次幂都在该整阶内。这些次幂的 $(1,1)$ 格的赋值没有下界，违反有限生成格的分母界。因此不能共存。

</div>

<div data-mb-solution="answer-ord-01-diagonal-coset" data-mb-for="ord-01-diagonal-coset">

**1.5。** 取 $g=\operatorname{diag}(\pi^{a_1},\ldots,\pi^{a_d})$。共轭把第 $(i,j)$ 格的任意 $R$ 元素乘以 $\pi^{a_i-a_j}$，所以第 $(i,j)$ 格的允许集合是 $\pi^{a_i-a_j}R$。若 $b_i-a_i$ 恒为常数，各差不变。反过来，若两阶相同，固定 $j=1$ 比较第 $(i,1)$ 格，可得 $a_i-a_1=b_i-b_1$，因为不同整数指数定义不同的分式理想。因此 $b_i-a_i=b_1-a_1$。

</div>

## 第二章

[返回第二章习题](02_eichler_intersections_and_stable_lattices.md#习题)

<div data-mb-solution="answer-ord-02-index-five" data-mb-for="ord-02-index-five">

**2.1。** $\mathcal E_3=\left(\begin{smallmatrix}R&125R\\R&R\end{smallmatrix}\right)$，$\mathcal O_3=\left(\begin{smallmatrix}R&125R\\125^{-1}R&R\end{smallmatrix}\right)$。第一个加法商由右上角读模 $125$ 得到 $R/125R$。第二个加法商由左下角读 $\pi^3a_{21}$ 模 $125$，同样得到 $R/125R$。该商有三层模 $5$ 的余数，故两个大小都是 $5^3=125$。

</div>

<div data-mb-solution="answer-ord-02-two-scaled-off-diagonals" data-mb-for="ord-02-two-scaled-off-diagonals">

**2.2。** 乘积的右上角仍在 $\pi^2R$，左下角仍在 $\pi R$，对角格在 $R$。它含单位，且由 $E_{11},E_{22},\pi^2E_{12},\pi E_{21}$ 张成，是满格，故为整阶。被它保持的格因含两个坐标投影而分裂，取位似代表 $L_t$。$\pi^2E_{12}$ 作用在 $e_2$ 上给出 $\pi^2e_1$，故要求 $t\le2$；$\pi E_{21}$ 作用在 $\pi^te_1$ 上给出 $\pi^{t+1}e_2$，故要求 $t\ge-1$。反过来，这两个条件确保四个张成元都保持 $L_t$。所以恰有 $\mathcal O_{-1},\mathcal O_0,\mathcal O_1,\mathcal O_2$ 四个极大上整阶。

</div>

<div data-mb-solution="answer-ord-02-arbitrary-pair" data-mb-for="ord-02-arbitrary-pair">

**2.3。** 右上角须同时属于 $\pi^aR$ 与 $\pi^bR$，故是 $\pi^bR$。左下角须同时属于 $\pi^{-a}R$ 与 $\pi^{-b}R$，故是 $\pi^{-a}R$。令 $g=\operatorname{diag}(\pi^a,1)$，则共轭 $g^{-1}(\mathcal O_a\cap\mathcal O_b)g$ 的右上角变为 $\pi^{b-a}R$，左下角变为 $R$，故等于 $\mathcal E_{b-a}$。按定理 2.4 再共轭回去，全部极大上整阶为 $\mathcal O_t$，$a\le t\le b$。

</div>

<div data-mb-solution="answer-ord-02-stabilize-nondiagonal-lattice" data-mb-for="ord-02-stabilize-nondiagonal-lattice">

**2.4。** 令 $v=(1,\pi)^{\mathsf T}$，$w=e_2$。$w,v$ 的行列式是 $-1$，所以是 $L$ 的一组基。因为
$$
(\pi^2,0)^{\mathsf T}=\pi^2v-\pi^3w,
$$
有 $L'=Rv\oplus\pi^3 Rw$。按 $w,v$ 的次序写基，标准位置为 $L_3$，因此交共轭于 $\mathcal E_3$。由定理 2.4，它的极大上整阶有四个，标准指标分别为 $0,1,2,3$，在原基下由相同的基变换得到。

</div>

<div data-mb-solution="answer-ord-02-not-a-ring-quotient" data-mb-for="ord-02-not-a-ring-quotient">

**2.5。** $E_{22}\in\mathcal E_m$，$E_{12}\in\mathcal O_0$，但 $E_{12}E_{22}=E_{12}\notin\mathcal E_m$，因为其右上角 $1$ 不属于 $\pi^mR$。因此 $\mathcal E_m$ 甚至不是左理想，式 (2.3) 只在 $R$-模层面取商。由定理 2.4，极大上整阶总数为 $m+1$，恰有一个当且仅当 $m=0$。这时 $\mathcal E_0=\mathcal O_0$ 本身极大。

</div>
