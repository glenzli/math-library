# 第一百七十五章　平方函数与逆函数的算子凸性

标量凸函数满足 Jensen 不等式。由谱分解定义 Hermitian 矩阵上的函数后，可进一步考察矩阵值 Jensen 不等式在 Löwner 序下是否成立。由于矩阵乘法不具有交换律，一般不能直接由标量凸性推出这个矩阵不等式。本章证明平方函数和逆函数的算子凸性，并利用正交压缩导出相应的矩阵 Jensen 不等式。

## 175.1 算子凸性与谱迹凸性

对于实区间 $I$ 上的实函数 $f$，若对任意同阶有限维 Hermitian 矩阵 $A,B$（谱均包含于 $I$）及任意 $0\le t\le1$，均有
$$
f(tA+(1-t)B)\preceq tf(A)+(1-t)f(B),
\tag{175.1}
$$
则称 $f$ 在 $I$ 上算子凸。将不等式反向则称算子凹。这里 $f(A)$ 通过 Hermitian 谱分解定义，Löwner 序比较矩阵差是否半正定。

若函数算子凸，对其矩阵不等式取迹即可得到 $\operatorname{tr}f$ 的凸性。但第173章已经证明任意标量凸函数的谱迹函数都凸，该结果并不蕴含 (175.1)。因此算子凸性是比标量凸性及谱迹凸性更强的性质。

## 175.2 平方函数的算子凸性与压缩不等式

**定理 175.1（平方函数的算子凸性）。** 平方函数 $f(s)=s^2$ 在整个实线上算子凸。对任意同阶 Hermitian 矩阵 $A,B$ 及 $0\le t\le1$，
$$
tA^2+(1-t)B^2-(tA+(1-t)B)^2
=t(1-t)(A-B)^2\succeq0.
\tag{175.2}
$$

**证明。** 展开左边的平方时保留乘法次序不同的 $AB$ 与 $BA$：
$$
(tA+(1-t)B)^2=t^2A^2+(1-t)^2B^2+t(1-t)(AB+BA).
$$
整理得到等式 (175.2)。因 $A-B$ Hermitian，对任意向量 $x$，
$$
x^*(A-B)^2x=\|(A-B)x\|^2\ge0.
$$
又 $t(1-t)\ge0$，故半正定序成立。$\square$

对矩形等距嵌入 $V\in\mathbb C^{n\times k}$、$V^*V=I_k$，矩阵 $V^*AV$ 称为相应的压缩矩阵。平方函数还满足下列压缩不等式。

**命题 175.2（平方的压缩不等式）。** 对任意 Hermitian $A$ 与上述 $V$，
$$
(V^*AV)^2\preceq V^*A^2V.
\tag{175.3}
$$
取等当且仅当 $A(\operatorname{Ran}V)\subseteq\operatorname{Ran}V$。

**证明。** 记 $\Pi=VV^*$ 为到 $\operatorname{Ran}V$ 的正交投影，则
$$
V^*A^2V-(V^*AV)^2
=V^*A(I-\Pi)AV
=((I-\Pi)AV)^*((I-\Pi)AV)\succeq0,
$$
最后一个等号利用投影 $I-\Pi$ 自伴且幂等。该半正定差为零当且仅当 $(I-\Pi)AV=0$，即 $AV$ 的各列均位于 $V$ 的值域。$\square$

式 (175.3) 的半正定差由 $A$ 在压缩子空间到其正交补的分量决定。

## 175.3 逆矩阵的压缩不等式

**定理 175.3（逆矩阵的压缩不等式）。** 若 $A$ Hermitian 正定、$V^*V=I_k$，则
$$
(V^*AV)^{-1}\preceq V^*A^{-1}V.
\tag{175.4}
$$
等号成立当且仅当 $\operatorname{Ran}V$ 为 $A$ 的不变子空间。

**证明。** 若 $k=n$，$V$ 酉，等号由酉合同与求逆的关系成立，且整个空间不变。若 $k<n$，将 $V$ 的列扩充为一组正交归一基，取 $W\in\mathbb C^{n\times(n-k)}$ 使 $U=(V,W)$ 酉。分块写
$$
U^*AU=
\begin{pmatrix}
B&C\\C^*&D
\end{pmatrix},
\quad B=V^*AV,\quad C=V^*AW,\quad D=W^*AW.
$$
由整体矩阵正定，两个主对角块 $B,D$ 正定。由第37章 Schur 补分块求逆公式，$U^*A^{-1}U$ 的左上块为
$$
(B-CD^{-1}C^*)^{-1}.
$$
整体矩阵的正定性保证 Schur 补 $S=B-CD^{-1}C^*$ 正定。又 $CD^{-1}C^*\succeq0$，所以 $0\prec S\preceq B$。由逆矩阵反序性（第23章），
$$
B^{-1}\preceq S^{-1}=V^*A^{-1}V,
$$
即得所需不等式。

若两边取等，则 $B^{-1}=S^{-1}$，对两边求逆得 $S=B$，因此 $CD^{-1}C^*=0$，等价于 $CD^{-1/2}=0$，再因 $D$ 可逆而 $C=0$。由于 $A$ 自伴，$C=0$ 等价于 $W^*AV=C^*=0$，即 $A$ 保持 $V$ 的值域不变。反向同理。$\square$

整体矩阵求逆后再作压缩，所得结果依赖非零耦合块 $C$ 产生的 Schur 补修正，而直接对压缩矩阵求逆不包含此修正。

## 175.4 多矩阵的压缩 Jensen 不等式

设 $A_1,\ldots,A_m$ 为 Hermitian 矩阵，各 $A_j$ 允许具有不同阶数。令 $V_j$ 为从同一 $k$ 维空间到 $A_j$ 所在空间的线性映射，满足
$$
\sum_{j=1}^m V_j^*V_j=I_k.
$$
由 $A_j$ 构造分块对角矩阵 $\mathcal A=\operatorname{diag}(A_1,\ldots,A_m)$，并将 $V_j$ 按块列排列成矩阵 $\mathcal V$。则 $\mathcal V^*\mathcal V=I_k$，且 $\mathcal V^*\mathcal A\mathcal V=\sum_jV_j^*A_jV_j$。

**推论 175.4（平方与逆的多矩阵 Jensen 不等式）。** 对以上数据，
$$
\left(\sum_jV_j^*A_jV_j\right)^2
\preceq\sum_jV_j^*A_j^2V_j.
\tag{175.5}
$$
若各 $A_j$ 正定，则
$$
\left(\sum_j V_j^*A_jV_j\right)^{-1}
\preceq\sum_jV_j^*A_j^{-1}V_j.
\tag{175.6}
$$

**证明。** 将命题175.2和定理175.3分别应用于 $\mathcal A,\mathcal V$。若各块正定，则 $\mathcal A$ 正定，且其在等距嵌入 $\mathcal V$ 下的压缩也正定，故左侧的逆存在。再利用分块对角矩阵平方和逆均可逐块计算，即得公式。由上述两个压缩不等式的取等判据，两式中任一式（在各自假设下）取等当且仅当 $\operatorname{Ran}\mathcal V$ 是 $\mathcal A$ 的不变子空间。由于 $\mathcal V^*\mathcal V=I_k$，这又等价于存在矩阵 $M$ 使 $\mathcal A\mathcal V=\mathcal V M$，即 $A_jV_j=V_jM$ 对所有 $j$ 成立；此时左乘 $\mathcal V^*$ 得 $M=\sum_jV_j^*A_jV_j$。$\square$

特别地，对同阶正定矩阵 $A,B$，选择 $V_1=\sqrt t I$、$V_2=\sqrt{1-t}I$，式 (175.6) 给出
$$
(tA+(1-t)B)^{-1}
\preceq tA^{-1}+(1-t)B^{-1},
\tag{175.7}
$$
所以逆函数在正实数区间上为算子凸函数。若 $0<t<1$，取等当且仅当 $A=B$：定理175.3的取等条件要求 $\operatorname{Ran}\mathcal V$ 对 $\operatorname{diag}(A,B)$ 不变，即对每个 $x$ 存在 $y$ 使 $\sqrt t Ax=\sqrt t y$ 且 $\sqrt{1-t}Bx=\sqrt{1-t}y$，由于两个系数均非零，这等价于 $Ax=Bx$ 对每个 $x$ 成立。

等号成立当且仅当 $A=B$，并不意味着 $A\ne B$ 时右端与左端之差正定。例如两矩阵在某个共同不变子空间上的限制相同、仅在其余方向上不同，此差可为非零奇异半正定矩阵。

## 习题

<div data-mb-exercise="ch175-ex01">

**175.1** 取 $A=\begin{pmatrix}2&1\\1&3\end{pmatrix}$、$V=e_1$，计算 $(V^*AV)^2$ 与 $V^*A^2V$，验证平方压缩不等式和取等条件。

</div>

<div data-mb-exercise="ch175-ex02">

**175.2** 对上一题的 $A,V$，计算 $(V^*AV)^{-1}$ 与 $V^*A^{-1}V$，验证逆矩阵压缩不等式。

</div>

<div data-mb-exercise="ch175-ex03">

**175.3** 取 $A=\operatorname{diag}(1,2)$、$B=\operatorname{diag}(1,4)$ 与 $t=1/2$，计算 (175.7) 两边之差，说明 $A\ne B$ 时差矩阵仍可能奇异。

</div>

<div data-mb-exercise="ch175-ex04">

**175.4** 设任意同型 Hermitian 矩阵 $A,B$，直接计算 $t=1/2$ 时 (175.2) 的差，并证明这一矩阵为零当且仅当 $A=B$。

</div>

<div data-mb-exercise="ch175-ex05">

**175.5** 令 $A_1=2$、$A_2=8$ 为正定的一阶矩阵，$V_1=\sqrt{1/4}$、$V_2=\sqrt{3/4}$。计算 (175.5) 与 (175.6) 的两边，从而验证平方函数与逆函数的加权 Jensen 不等式。

</div>
