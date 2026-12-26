# 第四十四章　怎样把完全正映射还原成表示后的压缩

矩阵信道可以借助 Kraus 算子实现为一次表示和压缩，但任意 $C^*$ 代数没有矩阵单位，也未必事先给了便于操作的 Hilbert 空间模型。本章直接用映射给出的矩阵正性定义内积，从输入代数造出所需的表示。这个构造还指出压缩何时没有丢失乘法，以及怎样剔除从未参与过压缩的向量方向。

## 44.1　用矩阵正性为张量赋内积

设 $\mathcal A$ 是非零含幺 $C^*$ 代数，$H$ 为复 Hilbert 空间，内积对第二变量线性。通过[第三十七章](37_abstract_cstar_positivity_and_gelfand_naimark.md)的等距含幺表示，可以把 $M_n(\mathcal A)$ 视为一个具体算子代数；其正性可等价地定义为形如 $X^*X$，所以不依赖所选的具体表示。

**定义 44.1（完全正映射）。** 复线性映射 $\Phi:\mathcal A\to\mathcal B(H)$ 称为完全正，若对每个整数 $n\ge1$，逐块映射
$$
\Phi^{(n)}:M_n(\mathcal A)\to M_n(\mathcal B(H)),\qquad
[a_{ij}]\mapsto[\Phi(a_{ij})]
$$
将正元送到正元。只要求 $n=1$ 时得到正映射。正映射保持伴随：对自伴元用正负部分解，像仍自伴，再对一般元素取实部与虚部即可。若 $\Phi(1)=I_H$，称它为含幺完全正映射。

**定理 44.2（Stinespring 膨胀）。** 复线性映射 $\Phi$ 完全正，当且仅当存在复 Hilbert 空间 $K$、含幺星表示 $\pi:\mathcal A\to\mathcal B(K)$ 和有界线性算子 $V:H\to K$，使
$$
\Phi(a)=V^*\pi(a)V\qquad(a\in\mathcal A).
\tag{44.1}
$$
可选取满足 $K=\overline{\operatorname{span}}\{\pi(a)V\xi:a\in\mathcal A,\ \xi\in H\}$ 的最小膨胀。任意两个最小膨胀之间有唯一保持 $V$ 并交织两个表示的酉同构。并且 $\|\Phi\|=\|V\|^2=\|\Phi(1)\|$；当 $\Phi$ 含幺时，$V$ 是等距嵌入。

**证明。** 若 $\Phi$ 有 (44.1) 的表示，$\pi$ 的逐块作用仍是星同态，所以保持矩阵正性。$[\Phi(a_{ij})]$ 是 $[\pi(a_{ij})]$ 用对角算子 $\operatorname{diag}(V,\ldots,V)$ 作的压缩，因而也保持矩阵正性。

反过来，先在代数张量积 $\mathcal A\odot H$ 上定义
$$
\left\langle\sum_i a_i\otimes\xi_i,\ \sum_j b_j\otimes\eta_j\right\rangle_\Phi
=\sum_{i,j}\langle\xi_i,\Phi(a_i^*b_j)\eta_j\rangle.
\tag{44.2}
$$
右侧对每份张量表示满足双线性识别所需的加法和标量关系，因而给出良定义的半双线性型。对角非负，因为 $[a_i^*a_j]$ 是正元（可把 $a_1,\ldots,a_n$ 放在一个方阵的第一行，其余行取零），完全正性使其像在 $H^n$ 上为正。由极化和 Cauchy–Schwarz，零长度元素形成线性子空间且与全空间正交。商去这部分、完备化得 $K$。

对 $c\in\mathcal A$，先让它左乘每个代数因子。对同一组 $a_i$，矩阵
$$
\left[a_i^*(\|c\|^2 1-c^*c)a_j\right]_{i,j}
$$
为正：给中间的正元取平方根 $d$，则它是由行 $(da_1,\ldots,da_n)$ 得到的平方。完全正性作用后，(44.2) 中左乘 $c$ 的新长度平方至多是原来长度平方的 $\|c\|^2$ 倍。因此左乘保持零空间、下降为有界算子 $\pi(c)$。乘法和单位直接保留；把左乘从内积第二边移到第一边时，(44.2) 让 $c$ 换成 $c^*$，所以 $\pi(c)^*=\pi(c^*)$。

令 $V\xi=[1\otimes\xi]$，则 $\|V\xi\|^2=\langle\xi,\Phi(1)\xi\rangle$，所以 $V$ 有界，且 $V^*V=\Phi(1)$。由 (44.2)，$\langle V\xi,\pi(a)V\eta\rangle=\langle\xi,\Phi(a)\eta\rangle$；故有 (44.1)。因为 $\pi(a)V\xi=[a\otimes\xi]$，这个构造已经最小。若 $(\pi',K',V')$ 是另一最小膨胀，把 $\sum_i\pi(a_i)V\xi_i$ 送到 $\sum_i\pi'(a_i)V'\xi_i$。两边的内积都由 (44.2) 给出，故零向量关系相同，映射是良定义的等距线性映射。由两边稠密性，它延拓为酉同构，交织性质和唯一性也在这批生成向量上确认。最后，$\|\Phi(a)\|\le\|V\|^2\|a\|$ 来自 $\pi$ 的收缩性，而 $\Phi(1)=V^*V$ 取到这个范数上界。若 $\Phi(1)=I_H$，则 $V^*V=I_H$，这就是等距性。零映射的最小 $K$ 为零空间，所有式子仍成立。

## 44.2　压缩误差的两个平方

**命题 44.3（乘法域）。** 若 $\Phi$ 含幺且完全正，选取 (44.1)，令 $P=VV^*$。对 $a\in\mathcal A$，以下三个条件等价：

1. $\Phi(a^*a)=\Phi(a)^*\Phi(a)$ 且 $\Phi(aa^*)=\Phi(a)\Phi(a)^*$。
2. $\pi(a)$ 与 $P$ 交换。
3. 对每个 $b\in\mathcal A$，$\Phi(ab)=\Phi(a)\Phi(b)$ 且 $\Phi(ba)=\Phi(b)\Phi(a)$。

满足这些条件的元素组成一个含幺闭星子代数，称为 $\Phi$ 的乘法域。

**证明。** 由 $V^*V=I_H$，$P$ 是投影。展开右侧得到
$$
\Phi(a^*a)-\Phi(a)^*\Phi(a)
=\bigl((I_K-P)\pi(a)V\bigr)^*
 \bigl((I_K-P)\pi(a)V\bigr)\ge0.
\tag{44.3}
$$
另一条差用 $a^*$ 替换 $a$；两条都为零，当且仅当 $\pi(a)$、$\pi(a^*)$ 都把 $VH$ 送入 $VH$。因为它们互为伴随，这又当且仅当 $VH$ 及其正交补都由 $\pi(a)$ 保持，即 $\pi(a)$ 与 $P$ 交换。若交换，则在 $V^*\pi(a)\pi(b)V$ 与 $V^*\pi(b)\pi(a)V$ 中可在两个因子之间插入 $P$ 而不改变结果，从而得到 3。若有 3，取 $b=a^*$，再用保持伴随推出 1。交换于 $P$ 的算子组成含幺闭星子代数，故其在连续星同态 $\pi$ 下的原像也是。这把[第十章](10_schwarz_defect_multiplicative_domain_and_fixed_algebra.md)的矩阵判据推广到任意含幺 $C^*$ 代数上。

例如，对 $H=\ell^2(\mathbb N_0)$ 上的右移 $S$，取 $\Phi(a)=S^*aS$，输入为 $\mathcal B(H)$，取 $\pi$ 为恒等表示、$V=S$ 即满足定理且含幺。$P=SS^*$ 是去掉首坐标的投影，乘法域恰是相对于 $\mathbb C e_0\oplus(\mathbb C e_0)^\perp$ 的块对角算子。右移自身不是块对角，但 (44.3) 对 $a=S$ 是等号，因为 $S$ 保持 $VH$；对 $a=S^*$ 并非等号，因为 $S^*e_1=e_0\notin VH$。所以只核对一种平方次序不够。

## 习题

[查看本章题解](SOLUTIONS.md#第四十四章)

<div data-mb-exercise="ch44-ex01">

**练习 44.1（标量正泛函和 GNS）。** 设 $\varphi:\mathcal A\to\mathbb C$ 是态。对正矩阵 $[a_{ij}]$ 及标量列 $u$，先验证 $u^*[a_{ij}]u$ 是 $\mathcal A$ 的正元，再证明 $\varphi$ 完全正。把 $H=\mathbb C$ 代入 (44.2)，说明这时的最小膨胀与 GNS 的循环表示如何对应。

</div>

<div data-mb-exercise="ch44-ex02">

**练习 44.2（对角保留映射用了两个副本）。** 在 $M_2(\mathbb C)$ 中取 $P_i=E_{ii}$，令 $\Phi(a)=P_1aP_1+P_2aP_2$。以 $K=\mathbb C^2\oplus\mathbb C^2$、$\pi(a)=a\oplus a$、$V\xi=(P_1\xi,P_2\xi)$ 写出最小膨胀，并确定 $\Phi$ 的乘法域。

</div>

<div data-mb-exercise="ch44-ex03">

**练习 44.3（密度矩阵的秩决定最小维数）。** 设 $D\in M_n(\mathbb C)$ 是秩为 $r$ 的密度矩阵，$\varphi(a)=\operatorname{Tr}(Da)$。选择 $D$ 的正特征值 $\lambda_j$ 及其正交单位特征向量 $u_j$，用 $r$ 个 $\mathbb C^n$ 的直和实现最小膨胀，并证明其维数恰为 $nr$。

</div>

<div data-mb-exercise="ch44-ex04">

**练习 44.4（只用二阶正性推出一条 Schwarz 界）。** 设 $\Phi$ 含幺，且只已知 $\Phi^{(2)}$ 保持正性。证明 $\Phi$ 保持伴随，并直接从
$$
\begin{pmatrix}a^*a&a^*\\a&1\end{pmatrix}\ge0
$$
推出 $\Phi(a^*a)\ge\Phi(a)^*\Phi(a)$。不用 Stinespring 定理。

</div>

<div data-mb-exercise="ch44-ex05">

**练习 44.5（没有含幺时的范数因子）。** 若 $\Phi$ 完全正但未必含幺，由 (44.1) 证明
$$
\Phi(a)^*\Phi(a)\le\|\Phi(1)\|\Phi(a^*a).
$$
在 $M_2(\mathbb C)$ 中取 $D=\operatorname{diag}(2,1)$、$\Phi(a)=DaD$，求 $\|\Phi\|$，并说明此不等式能否直接删掉 $\|\Phi(1)\|$。

</div>
