# 第二章　用两个格的相对位置计算整阶交

保持一张格时，选择适配的基就可以把矩阵整阶写成标准形。现在同时要求保持两张格，两个适配基未必相同。在二维，可以先从其中一张格挑出一个对另一张格而言仍不可再除的向量，再用另一个坐标记录两张格相差多少层。这个整数不仅确定整阶的交，还能用来数出包含该交的所有极大整阶。

## 2.1 一个标准交及它的大小

沿用[第一章](01_lattices_and_maximal_matrix_orders.md)的 $R,K,\pi$，本章固定 $d=2$。令 $L_t=\pi^t R e_1\oplus R e_2$ 对 $t\in\mathbb Z$ 成立，记 $\mathcal O_t=\mathcal O(L_t)$。由第一章的共轭公式，
$$
\mathcal O_t=\begin{pmatrix}R&\pi^tR\\\pi^{-t}R&R\end{pmatrix}.
\tag{2.1}
$$

**定义 2.1（Eichler 整阶）。** 本章将 $M_2(K)$ 中两个极大整阶的交称为 **Eichler 整阶**，允许这两个极大整阶相同。对 $m\ge0$，记标准交为
$$
\mathcal E_m=\mathcal O_0\cap\mathcal O_m
=\begin{pmatrix}R&\pi^m R\\R&R\end{pmatrix}.
\tag{2.2}
$$
逐格相交得到右式。它包含单位且闭于乘法，也包含 $\pi^mM_2(R)$，因而仍是矩阵空间中的满格。它的有限生成性可直接从右式读取。

**命题 2.2（标准交的指数）。** 对每个 $m\ge0$，作为 $R$-模有
$$
\mathcal O_0/\mathcal E_m\cong R/\pi^m R,\qquad
\mathcal O_m/\mathcal E_m\cong R/\pi^m R.
\tag{2.3}
$$
若剩余域有 $q$ 个元素，两个加法商的大小都是 $q^m$。

**证明。** 在 $\mathcal O_0$ 中读出右上角再模 $\pi^m$，得到满 $R$-线性映射，其核是 $\mathcal E_m$。在 $\mathcal O_m$ 中，左下角在 $\pi^{-m}R$，取该格乘 $\pi^m$ 后模 $\pi^m$，得到另一个满映射。它的核恰是左下角在 $R$ 的矩阵，也就是 $\mathcal E_m$。因此式 (2.3) 成立。对 $m>0$，$R/\pi^m R$ 具有 $m$ 层过滤，依次看 $\pi^j R/\pi^{j+1}R$（$0\le j<m$），每层经乘 $\pi^j$ 同构于 $R/\pi R$，故大小为 $q^m$。$m=0$ 时商是零模，其大小为 $1$。这里没有把 $\mathcal E_m$ 当作 $\mathcal O_0$ 或 $\mathcal O_m$ 的双边理想。$\square$

## 2.2 同时整理两张格

**定理 2.3（二维格对的标准位置）。** 对 $K^2$ 中任意两张格 $L,L'$，在对它们施加同一个 $GL_2(K)$ 坐标变换、并允许分别取位似格后，可以将它们写成 $L_0,L_m$，其中 $m\ge0$。因此任一 Eichler 整阶共轭于某个 $\mathcal E_m$。

**证明。** 用 $L$ 的一组 $R$-基将 $L$ 写成 $R^2$。由分母界，乘以合适的 $\pi$ 幂可以将 $L'$ 置于 $R^2$ 内，并使它不包含于 $\pi R^2$。具体地，取在 $L'$ 的有限组生成元的所有非零坐标中出现的最小赋值 $a$，将 $L'$ 乘以 $\pi^{-a}$ 即可。于是 $L'$ 有一个至少一个坐标为单位的向量 $v$。若 $v$ 的第一坐标是单位，取 $w=e_2$；若第二坐标是单位，取 $w=e_1$。有序对 $w,v$ 的行列式为单位，所以它是一组 $R^2$ 的基。

按这组基投影到 $w$ 坐标，$L'$ 的像是一个非零理想，写成 $\pi^m R$，其中 $m\ge0$。它非零是因为 $L'$ 张成 $K^2$。选到一个投影恰为 $\pi^m$ 的向量，它形如 $\pi^m w+c v$，且 $c\in R$。减去 $cv$，可知 $\pi^m w\in L'$。同样，将任一 $L'$ 中向量的 $w$ 分量用 $\pi^m w$ 减去，得到 $R v$ 中的向量。因此 $L'=\pi^m R w\oplus R v$。把 $w,v$ 重新标为 $e_1,e_2$ 就得到 $L_m$。位似不改变自同态整阶，基变换只使整阶共轭，所以式 (2.2) 给出所有这样的交。$\square$

## 2.3 交中的哪些矩阵迫使稳定格长成对角形

**定理 2.4（全部极大上整阶）。** 包含 $\mathcal E_m$ 的极大整阶恰为 $\mathcal O_t$，其中整数 $t$ 满足 $0\le t\le m$。这些极大整阶两两不同。

**证明。** 根据定理 1.5，任一极大整阶是某张格的自同态整阶。所以题目等价于找出所有被 $\mathcal E_m$ 保持的格的位似类。$\mathcal E_m$ 含 $E_{11},E_{22}$，稳定格 $L$ 必在两个坐标轴上分裂。由第一章拆分格的论证，$L=\pi^aR e_1\oplus\pi^bR e_2$，其中 $a,b$ 为整数。

$\mathcal E_m$ 还包含 $E_{21}$，它将 $\pi^a e_1$ 送到 $\pi^a e_2$。为使后者在格内，须 $a\ge b$。同时 $\pi^m E_{12}$ 将 $\pi^b e_2$ 送到 $\pi^{b+m}e_1$，故须 $b+m\ge a$。反过来，这两个条件保证 $E_{21}$、$\pi^mE_{12}$ 和两个对角单位都保持格，而这四个元素张成 $\mathcal E_m$，所以它的每个矩阵都保持格。

将 $L$ 乘以 $\pi^{-b}$，得到位似格 $L_t$，其中 $t=a-b$。上述条件正好是 $0\le t\le m$。不同 $t$ 的右上角集合 $\pi^tR$ 不同，故其整阶两两不同。$\square$

**例 2.5（介于两个端点之间的一个整阶）。** 取 $R=\mathbb Z_{(3)}$，即有理数中约分后分母不被 $3$ 整除的环，$\pi=3$。$m=2$ 时，$\mathcal E_2$ 的右上角必须被 $9$ 整除，左下角只需在 $R$ 内。包含它的极大整阶为 $\mathcal O_0,\mathcal O_1,\mathcal O_2$。中间的 $\mathcal O_1$ 的右上角是 $3R$，左下角是 $3^{-1}R$，它不同于两个端点。式 (2.3) 还给出 $\mathcal O_0/\mathcal E_2$ 有 $3^2=9$ 个元素。

## 习题

[本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ord-02-index-five">

**2.1。** 取 $R=\mathbb Z_{(5)}$ 和 $m=3$。写出 $\mathcal E_3$ 与 $\mathcal O_3$ 的各格，并分别给出 $\mathcal O_0/\mathcal E_3$ 与 $\mathcal O_3/\mathcal E_3$ 的加法群大小和理由。

</div>

<div data-mb-exercise="ord-02-two-scaled-off-diagonals">

**2.2。** 设 $\mathcal D=\left(\begin{smallmatrix}R&\pi^2R\\\pi R&R\end{smallmatrix}\right)$。证明它是整阶，求包含它的所有极大整阶，直接写出对应 $L_t$ 对 $t$ 的限制。

</div>

<div data-mb-exercise="ord-02-arbitrary-pair">

**2.3。** 对整数 $a\le b$，求 $\mathcal O_a\cap\mathcal O_b$ 的两个非对角格。说明它与哪个 $\mathcal E_m$ 共轭，并列出包含它的所有 $\mathcal O_t$。

</div>

<div data-mb-exercise="ord-02-stabilize-nondiagonal-lattice">

**2.4。** 取 $L=R^2$ 并令 $L'$ 由 $(1,\pi)^{\mathsf T}$ 与 $(\pi^2,0)^{\mathsf T}$ 生成。用定理 2.3 的方法找一组基，写出在该基下 $L'$ 的对角形。由此求包含 $\mathcal O(L)\cap\mathcal O(L')$ 的极大整阶数目。

</div>

<div data-mb-exercise="ord-02-not-a-ring-quotient">

**2.5。** 若 $m>0$，证明 $\mathcal E_m$ 不是 $\mathcal O_0$ 中的双边理想。再用定理 2.4 给出包含 $\mathcal E_m$ 的极大整阶恰有一个时的充要条件。

</div>
