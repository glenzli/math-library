# 第一百二十章　Schatten 范数怎样用奇异值与迹配对来测量矩阵

算子范数只测量一个矩阵对单个单位向量所能造成的最大伸长，而迹范数把所有奇异值加在一起。介于这两者之间，还有由奇异值的各种幂次平均定义的一族范数。这些范数是非交换可积空间最具体的有限维模型，但要证明它们真的是范数，不能直接把矩阵当成一列可独立相加的奇异值，因为矩阵的相加会改变奇异向量和奇异值。本章从奇异值分解出发，建立 von Neumann 迹不等式，再用对偶范数公式导出三角不等式和理想性质。最后清楚区分普通未归一化迹与有限迹代数习惯使用的归一迹。

## 120.1　Schatten 范数的候选公式

设 $A\in M_n(\mathbb C)$，按非增次序记其奇异值

$$
s_1(A)\ge s_2(A)\ge\cdots\ge s_n(A)\ge0.
$$

它们是正矩阵 $|A|=(A^*A)^{1/2}$ 的特征值，计入重数和零特征值。奇异值分解写成 $A=U\operatorname{diag}(s_i(A))V^*$，其中 $U,V$ 幺正。对 $1\le p<\infty$ 定义

$$
\|A\|_p=\left(\sum_{i=1}^n s_i(A)^p\right)^{1/p}
=\big(\operatorname{Tr}(|A|^p)\big)^{1/p},
$$

并令 $\|A\|_\infty=s_1(A)=\|A:\mathbb C^n\to\mathbb C^n\|$。此处 $\operatorname{Tr}$ 为未归一化迹。这些量显然非负、齐次，且仅在 $A=0$ 时为零；三角不等式将在下节证明。

由于幺正夹乘不改变奇异值，$\|U_1AV_1\|_p=\|A\|_p$ 对任意幺正 $U_1,V_1$ 都成立。取共轭转置也不改变奇异值。特别地，$p=1$ 是迹范数，$p=2$ 为 Hilbert–Schmidt 范数：

$$
\|A\|_2^2=\operatorname{Tr}(A^*A)=\sum_{ij}|A_{ij}|^2.
$$

第 61 章与本章的迹范数在矩阵情形只差归一化常数；本章同时研究其他幂次的范数与全范围的两范数对偶。

## 120.2　von Neumann 迹不等式

**引理 120.1（双次随机权的重排界）。** 设 $s_1\ge\cdots\ge s_n\ge0$、$t_1\ge\cdots\ge t_n\ge0$，$c_{ij}\ge0$ 满足每行及每列的和均不超过一。则

$$
\sum_{ij}s_it_jc_{ij}\le\sum_i s_it_i.
$$

**证明。** 令 $s_{n+1}=t_{n+1}=0$，写 $s_i=\sum_{k\ge i}(s_k-s_{k+1})$、$t_j=\sum_{\ell\ge j}(t_\ell-t_{\ell+1})$。由于行和及列和的界，

$$
\sum_{i\le k,j\le\ell}c_{ij}\le \min(k,\ell).
$$

展开原式并利用全部差值非负，得到
$$
\begin{aligned}
\sum_{ij}s_it_jc_{ij}
&=\sum_{k,\ell}(s_k-s_{k+1})(t_\ell-t_{\ell+1})
\sum_{i\le k,j\le\ell}c_{ij}\\
&\le\sum_{k,\ell}(s_k-s_{k+1})(t_\ell-t_{\ell+1})\min(k,\ell)
=\sum_i s_it_i.
\end{aligned}
$$

最后一式是将 $\min(k,\ell)=\sum_i1_{\{i\le k,\ i\le\ell\}}$ 代入并还原两个差值和。证毕。

**定理 120.2（von Neumann 迹不等式）。** 对任意 $A,B\in M_n(\mathbb C)$，
$$
|\operatorname{Tr}(B^*A)|\le\sum_{i=1}^n s_i(A)s_i(B).
\tag{120.1}
$$

**证明。** 取两组奇异值分解
$$
A=\sum_i s_i u_i v_i^*,\qquad B=\sum_j t_j p_j q_j^*,
$$
其中各组左、右向量分别为正交归一基。展开迹配对，
$$
\operatorname{Tr}(B^*A)=\sum_{i,j}s_it_j(p_j^*u_i)(v_i^*q_j).
$$
取绝对值后不超过 $\sum_{ij}s_it_j c_{ij}$，其中
$c_{ij}=|\langle p_j,u_i\rangle|\,|\langle v_i,q_j\rangle|$。每行由标量 Cauchy–Schwarz 及正交基的 Parseval 等式得
$$
\sum_j c_{ij}\le
\left(\sum_j|\langle p_j,u_i\rangle|^2\right)^{1/2}
\left(\sum_j|\langle v_i,q_j\rangle|^2\right)^{1/2}=1.
$$
每列同理至多为一。由引理 120.1 即得所需界。证毕。

这说明在给定两组奇异值的情况下，若要最大化迹配对的绝对值，可以让它们具有共同的左、右奇异向量且奇异值按相同次序排列；此时公式中的界确实取到。任意两个矩阵不必具有这种排列。

## 120.3　对偶公式与 Schatten 范数

对 $1\le p\le\infty$，令 $q$ 为共轭指数，规定 $1/p+1/q=1$，$1/\infty=0$。

**定理 120.3（Schatten 对偶范数）。** 对任意 $A,B\in M_n(\mathbb C)$，
$$
|\operatorname{Tr}(B^*A)|\le\|A\|_p\|B\|_q,
\qquad
\|A\|_p=\sup_{\|B\|_q\le1}|\operatorname{Tr}(B^*A)|.
\tag{120.2}
$$
因此 $\|\cdot\|_p$ 为范数，$(M_n,\|\cdot\|_p)$ 的连续线性对偶经迹配对等距对应于 $(M_n,\|\cdot\|_q)$。

**证明。** 第一式由 (120.1) 后对奇异值列使用标量 Hölder 不等式。为证上确界等于候选范数，设 $A\ne0$ 且 $A=U\operatorname{diag}(s_i)V^*$。

当 $1<p<\infty$，取
$$
B=U\operatorname{diag}\left(\frac{s_i^{p-1}}{\|A\|_p^{p-1}}\right)V^*.
$$
由于 $(p-1)q=p$，$\sum_i s_i(B)^q=1$，故 $\|B\|_q=1$；而 $\operatorname{Tr}(B^*A)=\sum_i s_i^p/\|A\|_p^{p-1}=\|A\|_p$。当 $p=1$，取 $B=UV^*$，范数 $\|B\|_\infty=1$，迹配对为 $\sum_i s_i=\|A\|_1$。当 $p=\infty$，取 $B=UE_{11}V^*$，迹范数一、配对为 $s_1=\|A\|_\infty$。零矩阵平凡。由此得第二式。

应用第二式到 $A+C$，在每个 $\|B\|_q\le1$ 的对偶试探矩阵上使用三角不等式，得到 $\|A+C\|_p\le\|A\|_p+\|C\|_p$。非负、齐次和非退化性此前已说明，所以是范数。有限维空间上的任何线性泛函 $f$ 可唯一写成 $f(A)=\operatorname{Tr}(B^*A)$（逐个矩阵单位确定 $B$ 的系数），而交换 $p,q$ 后的同一对偶公式给其泛函范数为 $\|B\|_q$。注意 $B$ 对泛函的对应是共轭线性的，这里所说等距对偶按迹配对理解。证毕。

例如在 $p=1$ 上，若矩阵 $A$ 奇异，则其极分解的部分等距也能实现上确界；不需要把所有零奇异值的方向固定成某个唯一的幺正变换。这里上确界已经由有限维奇异值分解明确达到。

## 120.4　理想性质与维数常数

**命题 120.4（奇异值的乘法控制）。** 对 $X,Y\in M_n(\mathbb C)$，
$$
s_j(XY)\le \|X\|_\infty s_j(Y),\qquad s_j(YX)\le s_j(Y)\|X\|_\infty
\quad(1\le j\le n).
$$
因此
$$
\|XY\|_p\le\|X\|_\infty\|Y\|_p,\qquad
\|YX\|_p\le\|Y\|_p\|X\|_\infty.
$$

**证明。** 由于 $X^*X\le\|X\|_\infty^2 I$，有
$$
Y^*X^*XY\le\|X\|_\infty^2Y^*Y.
$$
对于正矩阵，按非增次序的第 $j$ 个特征值随算子序单调，这是有限维 Courant–Fischer 极小极大原理的直接推论：在任意维数固定的子空间内，二次型逐向量有序，其最大值及随后取最小值仍保持序。对该序不等式取第 $j$ 个特征值再取平方根，得到第一个奇异值界。由伴随不改变奇异值，将它应用于 $X^*Y^*=(YX)^*$ 得第二式。最后取 $p$ 次幂求和或最大值得范数界。证毕。

这说明 $p$ 可积性在乘以有界算子时保留，且界不依赖矩阵尺寸。反之，不同 $p$ 范数之间的比较通常有维数常数。对 $1\le p\le q\le\infty$，标量序列范数比较给
$$
\|A\|_q\le\|A\|_p\le n^{1/p-1/q}\|A\|_q.
$$
第一不等式可将奇异值列除以其 $p$ 范数，使每个分量不超过一；第二式由标量 Hölder（$q=\infty$ 时逐项估计）。秩为一且范数非零时第一式取等，$A=I_n$ 时第二式取等。若改用归一迹 $\tau=\operatorname{Tr}/n$，则有限 $p$ 的相应量为 $\|A\|_{p,\tau}=n^{-1/p}\|A\|_p$，于是 $\|A\|_{p,\tau}\le\|A\|_{q,\tau}$；对偶迹配对也应同步改成 $\tau(B^*A)$。这两个范数比较方向不同，不是矛盾，而是测度总质量改变了。

## 习题

[查看本章题解](SOLUTIONS.md#第一百二十章)

<div data-mb-exercise="ch120-ex01">

**练习 120.1（归一迹与不同幂次）。** 令 $A=\operatorname{diag}(4,2,0,0)$，计算 $\|A\|_1,\|A\|_2,\|A\|_\infty$ 以及归一迹对应的三个范数，验证各自的比较方向。

</div>

<div data-mb-exercise="ch120-ex02">

**练习 120.2（对偶试探矩阵）。** 令 $A=\begin{pmatrix}0&3\\1&0\end{pmatrix}$、$p=3$。求 $\|A\|_3$，并明确写出一个 $\|B\|_{3/2}=1$ 的矩阵使 $\operatorname{Tr}(B^*A)=\|A\|_3$。

</div>

<div data-mb-exercise="ch120-ex03">

**练习 120.3（迹重排的等号安排）。** 设 $s=(4,2,1),t=(3,2,0)$。求所有矩阵 $A,B$ 的奇异值分别为 $s,t$ 时 $|\operatorname{Tr}(B^*A)|$ 的最大可能值，并给出一个实现例和一个严格小于最大值的例。

</div>

<div data-mb-exercise="ch120-ex04">

**练习 120.4（部分等距的范数）。** 设 $P$ 为秩 $r$ 的正交投影，$1\le r\le n$，求其 Schatten 范数；验证 $\|AP\|_p\le\|A\|_p$，并给出非零 $A$ 使等号成立。

</div>

<div data-mb-exercise="ch120-ex05">

**练习 120.5（泛函读数与伴随约定）。** 构造线性泛函 $f(A)=2A_{12}-iA_{21}$ 于 $M_2$，写出 $f(A)=\operatorname{Tr}(B^*A)$ 的唯一 $B$，并分别求它作为迹范数、Hilbert–Schmidt 范数和算子范数空间上线性泛函的范数。

</div>
