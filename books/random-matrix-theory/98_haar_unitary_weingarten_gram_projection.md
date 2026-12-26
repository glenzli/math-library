# 第九十八章　Haar 酉矩阵的高阶矩：不变张量的 Gram 投影

对 Haar 酉矩阵，单列方向在球面上均匀，因而某个条目的平方模或一个固定二次型的矩并不难计算。但高阶乘积中通常出现多个行、多个列及复杂的重复指标，直接研究列之间的联合密度会非常繁琐。更自然的方法是在张量空间上平均共轭作用：Haar 平均是到交换子空间的正交投影，而当张量次数不超过维数时，交换子空间恰由位置置换算子张成。投影的 Gram 矩阵逆便给出全部平衡条目矩的显式公式。

## 98.1　交换张量位置的全部线性自由度

设 $1\le k\le n$，$V=\mathbb C^n$、$\mathcal H=V^{\otimes k}$。对置换 $\sigma\in S_k$，定义酉算子
$$
P_\sigma(v_1\otimes\cdots\otimes v_k)
=v_{\sigma^{-1}(1)}\otimes\cdots\otimes v_{\sigma^{-1}(k)} .
$$
所以 $P_\sigma P_\tau=P_{\sigma\tau}$、$P_\sigma^*=P_{\sigma^{-1}}$，且每个 $P_\sigma$ 都与 $U^{\otimes k}$ 交换。

**引理 98.1（张量酉作用的交换子）。** 当 $k\le n$，所有与任意 $U^{\otimes k}$（$U\in U(n)$）交换的线性算子恰为诸 $P_\sigma$ 的线性组合，且这些置换算子线性无关。

**证明。** 设 $T$ 与所有 $U^{\otimes k}$ 交换。若 $K$ 为反 Hermitian 阵，$e^{tK}$ 为酉矩阵（$t\in\mathbb R$），对 $(e^{tK})^{\otimes k}$ 在 $t=0$ 求导，得 $T$ 与
$$
\mathscr L(K)=\sum_{j=1}^k I^{\otimes(j-1)}\otimes K\otimes I^{\otimes(k-j)}
$$
交换。反 Hermitian 矩阵的复线性张成是全部复矩阵（写成 Hermitian 与反 Hermitian 部即可），且 $\mathscr L$ 复线性，所以 $T$ 与 $\mathscr L(M)$ 对所有复矩阵 $M$ 交换，因而与 $e^{\mathscr L(M)}=(e^M)^{\otimes k}$ 交换（公式来自不同张量位置算子相互交换）。任意可逆复矩阵有极分解 $A=UP$，$U$ 酉、$P$ 正定并可写为 Hermitian 矩阵的指数，故 $T$ 也与每个 $A^{\otimes k}$ 交换。

令 $e_1,\ldots,e_n$ 为标准基，考察 $\zeta=e_1\otimes\cdots\otimes e_k$。对每个对角酉矩阵 $D=\operatorname{diag}(e^{i\theta_j})$，$D^{\otimes k}\zeta=e^{i\sum_{j=1}^k\theta_j}\zeta$。由交换性，$T\zeta$ 也具有这一特征角色。标准张量基 $e_{i_1}\otimes\cdots\otimes e_{i_k}$ 在对角酉作用下的角色由每个指标出现次数决定；因此只有 $1,\ldots,k$ 各出现一次的基向量可能在 $T\zeta$ 中有非零系数。故存在系数 $a_\sigma$ 使 $T\zeta=\sum_\sigma a_\sigma P_\sigma\zeta$。

任取线性无关的 $k$ 个向量 $v_1,\ldots,v_k$，因 $k\le n$，可选可逆矩阵 $A$ 将前 $k$ 个标准基送到这些向量。应用 $A^{\otimes k}$ 的交换性，得 $T(v_1\otimes\cdots\otimes v_k)=\sum_\sigma a_\sigma P_\sigma(v_1\otimes\cdots\otimes v_k)$。线性无关 $k$ 元组在所有 $k$ 元组中稠密（退化情形由适当小的满秩扰动近似），连续性将等式推广至任意纯张量，它们张成 $\mathcal H$，故得线性组合。各 $P_\sigma\zeta$ 为不同标准张量基，线性无关，因而诸算子亦线性无关。证毕。

这给出了本章所需的交换子结论，无需预先引入完整的张量表示分解理论。条件 $k\le n$ 在证明及线性无关性中都是实质条件；若 $k>n$，位置置换通常不再线性无关，本章使用的普通 Gram 逆公式不能直接应用。

## 98.2　Haar 平均是 Gram 投影

令 $U$ 按 $U(n)$ 的 Haar 概率分布。对任意 $T\in\operatorname{End}(\mathcal H)$，定义
$$
\mathcal E_k(T)=\mathbb E[U^{\otimes k}T(U^*)^{\otimes k}].
$$
End 空间的内积为 Hilbert–Schmidt 内积 $\langle S,T\rangle=\operatorname{Tr}(S^*T)$。

**命题 98.2（平均的正交投影）。** $\mathcal E_k$ 是到引理 98.1 的交换子空间的正交投影；该空间中基 $P_\sigma$ 的 Gram 矩阵为
$$
G_{\sigma,\tau}=\operatorname{Tr}(P_\sigma^*P_\tau)=n^{\#(\sigma^{-1}\tau)}.
\tag{98.1}
$$

**证明。** 左 Haar 不变性说明平均结果在任意固定酉共轭下不变，即处于交换子中；对交换子中的元素，积分不改变它。因此平均为幂等。又 Haar 测度在取逆 $U\mapsto U^*$ 下不变，且酉共轭是 Hilbert–Schmidt 空间的酉作用，故平均是自伴算子，所以是正交投影。对 Gram 值，$P_\sigma^*P_\tau=P_{\sigma^{-1}\tau}$。位置置换算子的迹等于被该置换固定的标准张量基数量，即每个置换循环中的指标必须相同、不同循环各可取 $n$ 种指标，给 (98.1)。证毕。

由引理 98.1 的线性无关性，$G$ 正定可逆。记 $W=G^{-1}$；这个矩阵就是本章的 Weingarten 系数。通过 Gram 投影解线性方程可得
$$
\mathcal E_k(T)=\sum_{\sigma,\tau\in S_k}
P_\sigma W_{\sigma,\tau}\operatorname{Tr}(P_\tau^* T).
\tag{98.2}
$$
确切地，投影后与每个 $P_\tau$ 的内积必须与原 $T$ 同值，故系数向量由 $G$ 作用得到相关内积，求逆即得上式。

## 98.3　全部平衡条目矩公式

**定理 98.3（Haar 酉条目 Weingarten 公式）。** 对 $n\ge k$ 以及多指标 $i,i',j,j'\in\{1,\ldots,n\}^k$，
$$
\mathbb E\left[\prod_{\alpha=1}^k U_{i_\alpha j_\alpha}
\prod_{\alpha=1}^k \overline{U_{i'_\alpha j'_\alpha}}\right]
=\sum_{\sigma,\tau\in S_k}W_{\sigma,\tau}
\prod_{\alpha=1}^k\delta_{i_\alpha,i'_{\sigma^{-1}(\alpha)}}
\prod_{\alpha=1}^k\delta_{j_\alpha,j'_{\tau^{-1}(\alpha)}}.
\tag{98.3}
$$
若未共轭条目数与共轭条目数不同，则乘积期待为零。

**证明。** 取标准张量基的秩一矩阵 $T=|e_j\rangle\langle e_{j'}|$，则平均的 $(i,i')$ 条目恰为左端。由 $P_\sigma$ 定义，其 $(i,i')$ 条目给第一组指标 Kronecker 因子；而 $\operatorname{Tr}(P_\tau^*T)=\langle e_{j'},P_\tau^*e_j\rangle$ 是同一类型置换矩阵条目的共轭（实数零或一），给第二组因子。代入 (98.2) 即得公式。不平衡情形下 Haar 律在 $U\mapsto e^{it}U$ 下不变；乘积会乘 $e^{it(p-q)}$，若 $p\ne q$ 可选该值不为一，迫使期待为零。证毕。

当 $k=1$，Gram 矩阵是 $(n)$，因此 $\mathbb EU_{ij}\bar U_{i'j'}=\delta_{ii'}\delta_{jj'}/n$。当 $k=2$、$n\ge2$，以恒等和换位为基，两矩阵分别为
$$
G=\begin{pmatrix}n^2&n\\n&n^2\end{pmatrix},\qquad
W=\begin{pmatrix}
1/(n^2-1)&-1/[n(n^2-1)]\\
-1/[n(n^2-1)]&1/(n^2-1)
\end{pmatrix}.
$$
负的非对角项说明正交约束造成的指标关联不能通过只匹配相同行列的独立高斯条目来代替。在下一章，我们将考察固定 $k$ 随 $n$ 增大的 Gram 逆数量级，并用它控制酉共轭后交替中心化矩阵的迹。

## 习题

[查看本章题解](SOLUTIONS.md#第九十八章)

<div data-mb-exercise="ch98-ex01">

**习题 98.1。** 对 $k=2$，证明位置换位算子 $P_{(12)}$ 的迹为 $n$，再求它与恒等算子的 Hilbert–Schmidt 范数和内积。

</div>

<div data-mb-exercise="ch98-ex02">

**习题 98.2。** 使用二阶 Gram 逆和 (98.3)，计算 $\mathbb E|U_{11}|^4$ 与 $\mathbb E|U_{11}|^2|U_{12}|^2$，其中 $n\ge2$。

</div>

<div data-mb-exercise="ch98-ex03">

**习题 98.3。** 对 $U(n)$ 且 $n\ge2$，利用 (98.3) 直接算出 $\mathbb E[U_{11}U_{22}\bar U_{12}\bar U_{21}]$，并解释它为何可以为负。

</div>

<div data-mb-exercise="ch98-ex04">

**习题 98.4。** 对 $k=3$，以循环类型为依据，分别求恒等、一个换位、一个三循环的 Gram 矩阵中与恒等位置相交的元素；计算该行元素之和。

</div>

<div data-mb-exercise="ch98-ex05">

**习题 98.5。** 对 $k>n$，证明完全反对称算子 $\sum_{\sigma\in S_k}\operatorname{sgn}(\sigma)P_\sigma$ 为零。说明这一事实如何表明引理 98.1 的置换算子线性无关性不能延伸至 $k>n$。

</div>
