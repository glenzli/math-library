# 第十八章　用极化算出张量幂的双中心化子

在同一个张量幂上，可以对每个位置用同一张矩阵，也可以交换位置。这两个操作显然可交换；真正的问题是，还有没有看不见的算子也与它们交换。把张量幂上的每个矩阵单位拆成各位置上的小矩阵单位以后，后一种对称性变成了普通的对称张量。用包含排除把对称张量写成纯次幂，再用插值将不可逆矩阵换成可逆矩阵，就能直接回答其中的一半；另一半由有限群的矩阵系数平均补齐。

## 18.1　一个中心化子由纯张量幂张成

设 $V=\mathbb C^d$，$d\ge1$，取 $r\ge1$，记 $W=V^{\otimes r}$。$g\in\operatorname{GL}(V)$ 在其上作用为 $g^{\otimes r}$；$\sigma\in\mathfrak S_r$ 的算子为
$$
P_\sigma(v_1\otimes\cdots\otimes v_r)
=v_{\sigma^{-1}(1)}\otimes\cdots\otimes v_{\sigma^{-1}(r)} .
$$
插入逆置换使 $P_\sigma P_\tau=P_{\sigma\tau}$。两种作用交换。记 $\mathscr A$ 为所有 $P_\sigma$ 的线性包，$\mathscr B$ 为所有 $g^{\otimes r}$ 的线性包；两者都含单位并在乘法下封闭。

有自然同构 $\operatorname{End}(V)^{\otimes r}\simeq\operatorname{End}(W)$，可用各位置的矩阵单位的张量作为两边对应的基。$P_\sigma$ 的共轭在左侧恰为置换张量位置，所以 $\operatorname{End}_{\mathscr A}(W)$ 对应到这些置换的不变张量。对任意 $r$ 个小矩阵 $A_1,\ldots,A_r$，有极化等式
$$
\sum_{S\subseteq\{1,\ldots,r\}}(-1)^{r-|S|}
 \left(\sum_{i\in S}A_i\right)^{\otimes r}
=\sum_{\sigma\in\mathfrak S_r}A_{\sigma(1)}\otimes\cdots\otimes A_{\sigma(r)} .
\tag{18.1}
$$
展开左边，一个标签序列若只用到了真子集 $J$，其系数为 $\sum_{S\supseteq J}(-1)^{r-|S|}=0$；若所有标签各至少出现一次，因为总长度是 $r$，每个恰出现一次，系数为一。故等式成立。任何不变张量可写为张量基的置换平均的线性组合，(18.1) 遂说明它们由 $A^{\otimes r}$ 张成，其中 $A$ 暂不必可逆。

再看 $t\mapsto(A+tI_V)^{\otimes r}$，是次数至多 $r$ 的矩阵值多项式。$\det(A+tI_V)$ 是首一多项式，只有有限个坏的 $t$。取 $r+1$ 个不同的好值作 Lagrange 插值，常数项 $A^{\otimes r}$ 就是这些可逆矩阵张量幂的线性组合。因此
$$
\operatorname{End}_{\mathscr A}(W)=\mathscr B.
\tag{18.2}
$$
这里不能把 $g^{\otimes r}$ 换成所选各位置都可独立变化的张量矩阵；后一种矩阵一般不与置换交换。

## 18.2　有限群怎样主宰另一半中心化子

**引理 18.1（有限群像的双中心化）。** 有限群 $G$ 在有限维复空间 $W$ 上作用，令 $\mathscr C$ 为群作用矩阵的线性包，则
$$
\operatorname{End}_{\operatorname{End}_{\mathscr C}(W)}(W)=\mathscr C .
$$

**证明。** 把任意正定 Hermitian 内积按 $G$ 平均，所得内积不变；正交补保持不变，因此 $W$ 可分解为不可约表示。按同构类收集，写 $W=\bigoplus_\lambda S_\lambda\otimes U_\lambda$，各 $S_\lambda$ 互不同构，$U_\lambda$ 为实际出现的重数空间。由 Schur 引理，
$$
\operatorname{End}_{\mathscr C}(W)
=\bigoplus_\lambda I_{S_\lambda}\otimes\operatorname{End}(U_\lambda).
$$
确实，相异的 $S_\lambda$ 之间没有非零态射，同类之间的态射是标量。由于右边包含每个分块投影，与它交换的算子必须逐块作用；在一个分块内，让它与 $U_\lambda$ 上所有矩阵单位交换，就迫使其为 $S_\lambda$ 上任意算子张上 $I_{U_\lambda}$。

最后实际找到群代数像中的每个这种矩阵单位。给 $S_\lambda$ 取正交基，记群作用矩阵为 $\rho_\lambda(g)$。对任意 $A:S_\lambda\to S_\mu$，平均
$$
\frac1{|G|}\sum_{g\in G}\rho_\mu(g)A\rho_\lambda(g)^{-1}
$$
是交织：异类时为零，同类时是迹为 $\operatorname{tr}A$ 的标量算子。令 $A$ 为一个矩阵单位，读其各位置，即知
$$
\frac{\dim S_\lambda}{|G|}\sum_{g\in G}
\overline{\rho_\lambda(g)_{ij}}\,\rho_\mu(g)
=\begin{cases}E_{ij},&\lambda=\mu,\\0,&\lambda\ne\mu.\end{cases}
$$
同一线性组合在 $W$ 上便给出指定分块的 $E_{ij}\otimes I_{U_\lambda}$、在其他分块为零。故所有所需矩阵都在 $\mathscr C$ 中，证毕。$\square$

**定理 18.2（Schur–Weyl 双中心化）。** $\mathscr A,\mathscr B$ 在 $\operatorname{End}(V^{\otimes r})$ 中互为中心化子。在分解
$$
V^{\otimes r}=\bigoplus_\lambda S_\lambda\otimes U_\lambda
\tag{18.3}
$$
中，$S_\lambda$ 是实际出现的互异 $\mathfrak S_r$ 不可约模，非零的 $U_\lambda$ 是两两不等价的 $\operatorname{GL}(V)$ 不可约模。

**证明。** (18.2) 已证第一方向。对有限群 $\mathfrak S_r$ 应用引理 18.1，得到反方向。由引理中的中心化子分解，$\operatorname{GL}(V)$ 的矩阵线性包在各 $U_\lambda$ 上是全矩阵代数，相互独立。因此其不变子空间只有零与全空间。又 $\mathscr B$ 含各重数块的投影，两个重数模之间若有群交织，则还要交织这些投影，只能为零。$\square$

这个说法不要求将整个 $\mathbb C[\mathfrak S_r]$ 嵌入 $\operatorname{End}(W)$。若 $d\ge r$，用 $e_1\otimes\cdots\otimes e_r$ 的置换轨道即可检验各置换算子线性独立；若 $d<r$，在前 $d+1$ 个位置交替求和会恒零，因为 $\bigwedge^{d+1}V=0$，但这串交错系数在群代数里不为零。经典框架可参见 [Etingof 等，Introduction to Representation Theory，第 5.18 节](https://math.mit.edu/~etingof/reprbook.pdf)。本章没有以此代替对全部最高权或 Young 图的进一步分类。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 将 (18.1) 在 $r=3$ 时写成显式包含排除式，核对一个含两个相同标签的三因子项和一个三个标签都不同的项的系数。为何不要求三个小矩阵两两交换？

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 取 $A=\operatorname{diag}(0,2)$，$r=2$。用 $t=1,2,3$ 的三个可逆矩阵插值得出 $A^{\otimes2}$，写出三个系数并用第一位置或任一对角项核对。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 在 $V=\mathbb C^2$ 的三次张量幂上，说明全部六个置换算子不是线性独立的，给出一个明确关系；再证明 $(12)$ 的像并非恒等。为什么前一个事实不否定双中心化？

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 令 $r=2,d\ge2$。由换位的两个投影得到 $W=\operatorname{Sym}^2 V\oplus\bigwedge^2 V$，用定理 18.2 写出与换位交换的代数的维数，并说明两个分量为什么分别不可约。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 证明 $\operatorname{tr}(g^{\otimes r}P_\sigma)$ 是各循环对应的 $\operatorname{tr}(g^\ell)$ 的乘积，$\ell$ 为该循环的长度。对 $r=3$、$\sigma=(12)$、$g=\operatorname{diag}(2,3)$ 算出数值。

</div>
