# 第八十四章　Drazin 逆与群逆

矩阵不可逆时，普通逆并不存在，但这并不表示任何方向上的逆操作都失去意义。在上一章的分解中，稳定像上的限制算子仍然可以正常求逆，而稳定核中的幂零传播不能逆转。因此一个自然选择是仅在可逆部分使用普通逆、在另一部分置零。这一做法给出 Drazin 逆，它不仅有清楚的几何意义，还可以用一组纯代数恒等式唯一刻画。最后将它与已有的正交最小二乘型伪逆比较，以区分两种逆的目标。

## 84.1 在稳定像上求逆

设 $A$ 是有限维实或复线性算子，稳定指数为 $k$，Fitting 分解记为
$$
V=K\oplus W,\qquad K=\ker A^k,\quad W=\operatorname{im} A^k.
$$
定义线性算子 $D$ 如下：在 $K$ 上令 $D=0$，在 $W$ 上令 $D=(A|_W)^{-1}$。因为两项直和，这确实唯一确定 $D$ 在全空间上的作用，称之为 $A$ 的 Drazin 逆，记 $A^D$。

在适配基下若
$$
A=\begin{pmatrix}N&0\\0&B\end{pmatrix},
$$
则
$$
A^D=\begin{pmatrix}0&0\\0&B^{-1}\end{pmatrix},\qquad
AA^D=A^DA=\begin{pmatrix}0&0\\0&I_W\end{pmatrix}.
$$
第二式右侧恰是上一章的稳定像投影 $E$；因此 $I-AA^D$ 投影到稳定核。若 $A$ 可逆，稳定指数为零，此时 $A^D=A^{-1}$。若 $A$ 幂零，稳定像为零，所以 $A^D=0$。

## 84.2 代数特征与唯一性

**定理 84.1。** 对给定 $A$ 与其稳定指数 $k$，Drazin 逆是唯一满足三条等式的算子 $D$：
$$
AD=DA,\qquad DAD=D,\qquad A^{k+1}D=A^k.
\tag{84.1}
$$

**证明。** 存在性可在 Fitting 分解下逐块检验：在幂零块上 $D=0,N^k=0$，所以三式都成立；在可逆块上 $D=B^{-1}$，三式也直接成立。

再设 $X$ 满足三式。由 $AX=XA$ 与上一章命题 83.3，$X$ 分别保持 $K,W$。在 $W$ 上，$A^{k+1}$ 可逆，第三式限制到 $W$ 给出
$$
X|_W=(A|_W)^{-(k+1)}(A|_W)^k=(A|_W)^{-1}.
$$
在 $K$ 上，由 $XAX=X$ 和交换性得到 $X=AX^2$。反复将右侧的一个 $X$ 代换成 $AX^2$ 并利用交换性，得到 $X=A^jX^{j+1}$ 对所有整数 $j\ge1$ 成立。若 $k\ge1$，取 $j=k$，因 $X$ 保持 $K$ 且 $A^k$ 在 $K$ 上为零，所以 $X|_K=0$。若 $k=0$，$K=0$，无需这一步。两个限制恰等于定义的 Drazin 逆，唯一性成立。$\square$

当 $k\ge1$ 时，不可能将第三条等式中的 $k$ 替换为任何更小的非负整数 $j$ 并同时满足。如果有 $A^{j+1}X=A^j$，则 $\operatorname{im} A^j\subseteq\operatorname{im} A^{j+1}$，反向包含总成立，从而 $\operatorname{rank} A^j=\operatorname{rank} A^{j+1}$，违背稳定指数的最小性。这说明 (84.1) 中的指数反映了算子真正的幂零长度。

## 84.3 多项式与可逆修正构造

若 $E$ 为稳定像投影，定义
$$
L=A+I-E.
$$
其在 $W$ 上就是 $A|_W$，可逆；在 $K$ 上为 $I_K+A|_K$，后者亦可逆：若 $N^k=0$ 且 $k\ge1$，则
$$
(I_K+N)^{-1}=\sum_{j=0}^{k-1}(-N)^j
$$
由有限几何级数直接验证。若 $K=0$，这一块省略。因此 $L$ 在全空间上可逆，且
$$
A^D=(A+I-E)^{-1}E.
\tag{84.2}
$$
因为右端先投影到 $W$，然后在该子空间应用 $A|_W$ 的逆，恰与定义一致。

实际上 $A^D$ 也是 $A$ 的多项式。沿用第八十三章的 $h(t)$，已知 $h(0)\ne0$，所以存在多项式 $s,r$ 满足
$$
s(t)t+r(t)h(t)=1.
$$
于是 $s(A)A$ 在 $W$ 上为恒等，$s(A)|_W=(A|_W)^{-1}$。因此 $A^D=s(A)E$，其中 $E$ 本身也是 $A$ 的多项式。特别地，任何与 $A$ 交换的算子都和 $A^D$ 交换，不论 $A$ 是否可对角化。

## 84.4 群逆是指数至多一的情形

算子 $G$ 称为 $A$ 的群逆（若存在），若
$$
AGA=A,\qquad GAG=G,\qquad AG=GA.
\tag{84.3}
$$
由交换性，第一式等价于 $A^2G=A$。

**命题 84.2。** 群逆存在当且仅当 $\operatorname{rank} A=\operatorname{rank} A^2$，即稳定指数不超过一；存在时它等于 Drazin 逆。

**证明。** 若存在群逆，$A=A^2G$ 表明 $\operatorname{im} A\subseteq\operatorname{im} A^2$，故相邻秩相等，稳定指数不超过一。若 $k=1$，(84.1) 即给出 (84.3)；若 $k=0$，普通逆满足 (84.3)。唯一性在 $k=1$ 时由定理 84.1 给出，在 $k=0$ 时由 $AGA=A$ 左右乘 $A^{-1}$ 得 $G=A^{-1}$。$\square$

例如若 $A^2=A$ 是幂等算子，则 $V=\ker A\oplus\operatorname{im} A$，$A$ 在像上就是恒等，在核上为零。因此 $A^D=A$，也是群逆。

## 84.5 与 Moore–Penrose 伪逆不是一回事

第九章的 Moore–Penrose 伪逆 $A^+$ 依据给定的正定内积来处理最小二乘和最小范数，并要求四条 Penrose 恒等式。Drazin 逆则只依据反复作用 $A$ 得到的稳定核与稳定像，通常不要求这些空间正交。

取实矩阵
$$
A=\begin{pmatrix}1&1\\0&0\end{pmatrix}.
$$
因 $A^2=A$，有 $A^D=A$。但关于标准欧氏内积，
$$
A^+=\frac12\begin{pmatrix}1&0\\1&0\end{pmatrix}.
$$
直接计算 $AA^+=\operatorname{diag}(1,0)$、$A^+A=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}$，两者均对称，且满足 $AA^+A=A,A^+AA^+=A^+$，故确是伪逆。两种逆明显不同。若原矩阵是可逆的，两种逆都等于普通逆；否则必须根据实际需要区分稳定子空间上的代数逆运算和欧氏最小二乘问题。

## 习题

<div data-mb-exercise="ch84-ex01">

**84.1** 令 $A=J_3(0)\oplus(2)$，求稳定指数及 Drazin 逆，并直接验证 (84.1) 的三条等式。

</div>

<div data-mb-exercise="ch84-ex02">

**84.2** 令 $A=\begin{pmatrix}0&1\\0&2\end{pmatrix}$。利用 Fitting 分解或 $A^2=2A$ 求 Drazin 逆，验证群逆的三个条件。

</div>

<div data-mb-exercise="ch84-ex03">

**84.3** 对 $A=\begin{pmatrix}1&1\\0&0\end{pmatrix}$，求 Drazin 逆及标准欧氏 Moore–Penrose 伪逆，逐一验证两个定义，并解释结果为何不同。

</div>

<div data-mb-exercise="ch84-ex04">

**84.4** 对非零二阶幂零 Jordan 块 $A=J_2(0)$，求 Drazin 逆和稳定指数，并直接证明它不存在群逆。

</div>

<div data-mb-exercise="ch84-ex05">

**84.5** 令 $A=J_2(0)\oplus(3)$，先计算稳定像投影 $E$，再利用 (84.2) 构造 Drazin 逆，最后在稳定核和稳定像上分别检查公式结果。

</div>
