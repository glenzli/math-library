# 第八十四章　Drazin 逆的代数刻画与群逆

基于 Fitting 分解，在稳定像上取限制算子的逆，并在稳定核上置零，可定义任意有限维线性算子的 Drazin 逆。本章建立其代数刻画与多项式构造，讨论群逆的存在条件，并区分 Drazin 逆与 Moore–Penrose 伪逆的定义及适用问题。

## 84.1 Drazin 逆的定义

设 $A$ 是有限维实或复线性算子，稳定指数为 $k$，Fitting 分解记为
$$
V=K\oplus W,\qquad K=\ker A^k,\quad W=\operatorname{im} A^k.
$$
定义线性算子 $D$：在 $K$ 上令 $D=0$，在 $W$ 上令 $D=(A|_W)^{-1}$。由直和分解唯一确定全空间上的 $D$，称为 $A$ 的 Drazin 逆，记 $A^D$。

在适配基下若
$$
A=\begin{pmatrix}N&0\\0&B\end{pmatrix},
$$
则
$$
A^D=\begin{pmatrix}0&0\\0&B^{-1}\end{pmatrix},\qquad
AA^D=A^DA=\begin{pmatrix}0&0\\0&I_W\end{pmatrix}.
$$
第二式右侧为上一章的稳定像投影 $E$；因此 $I-AA^D$ 投影到稳定核。若 $A$ 可逆，稳定指数为零，此时 $A^D=A^{-1}$。若 $A$ 为幂零算子，稳定像为零，所以 $A^D=0$。

## 84.2 代数刻画与唯一性

**定理 84.1（Drazin 逆的代数刻画）。** 对给定 $A$ 与其稳定指数 $k$，Drazin 逆是唯一满足三条等式的算子 $D$：
$$
AD=DA,\qquad DAD=D,\qquad A^{k+1}D=A^k.
\tag{84.1}
$$

**证明。** 存在性由 Fitting 分解逐块验证：若稳定核非零，则 $k\ge1$，在幂零块上 $D=0,N^k=0$，所以三式都成立；若稳定核为零，则省略此块。在可逆块上 $D=B^{-1}$，三式亦成立。

反之，设 $X$ 满足三式。由 $AX=XA$ 与上一章命题 83.3，$X$ 分别保持 $K,W$。在 $W$ 上，$A^{k+1}$ 可逆，由第三式在 $W$ 上的限制得
$$
X|_W=(A|_W)^{-(k+1)}(A|_W)^k=(A|_W)^{-1}.
$$
在 $K$ 上，由 $XAX=X$ 和交换性得到 $X=AX^2$。由此归纳得到 $X=A^jX^{j+1}$ 对所有整数 $j\ge1$ 成立：$j=1$ 即上述等式；由第 $j$ 步，利用交换性及 $X=AX^2$，有 $A^jX^{j+1}=A^jX^j(AX^2)=A^{j+1}X^{j+2}$。这些等式限制于 $K$ 上仍成立。若 $k\ge1$，取 $j=k$，因 $X$ 保持 $K$ 且 $A^k$ 在 $K$ 上为零，所以 $X|_K=0$。若 $k=0$，$K=0$，此情形无需另行验证。两个限制与 Drazin 逆的定义一致，故唯一性成立。$\square$

当 $k\ge1$ 时，第三条等式中的 $k$ 不能换为任意更小的非负整数 $j$ 仍使等式成立。如果有 $A^{j+1}X=A^j$，则 $\operatorname{im} A^j\subseteq\operatorname{im} A^{j+1}$，反向包含总成立，从而 $\operatorname{rank} A^j=\operatorname{rank} A^{j+1}$，违背稳定指数的最小性。因此 (84.1) 中的指数不能小于稳定指数。

## 84.3 多项式与可逆修正构造

若 $E$ 为稳定像投影，定义
$$
L=A+I-E.
$$
其在 $W$ 上的限制为 $A|_W$，可逆；在 $K$ 上为 $I_K+A|_K$，后者亦可逆：若 $N^k=0$ 且 $k\ge1$，则
$$
(I_K+N)^{-1}=\sum_{j=0}^{k-1}(-N)^j
$$
由有限几何级数即得。若 $K=0$，无需考虑此块。因此 $L$ 在全空间上可逆，且
$$
A^D=(A+I-E)^{-1}E.
\tag{84.2}
$$
右端表示先投影至 $W$，再在该子空间应用 $A|_W$ 的逆，故与定义一致。

此外 $A^D$ 也是 $A$ 的多项式。采用第八十三章中定义的 $h(t)$，由 $h(0)\ne0$，存在多项式 $s,r$ 满足
$$
s(t)t+r(t)h(t)=1.
$$
于是 $s(A)A$ 在 $W$ 上为恒等，$s(A)|_W=(A|_W)^{-1}$。因此 $A^D=s(A)E$，且 $E$ 也是 $A$ 的多项式。特别地，任何与 $A$ 交换的算子均与 $A^D$ 交换，不论 $A$ 是否可对角化。

## 84.4 群逆与稳定指数

称算子 $G$ 为 $A$ 的群逆，若
$$
AGA=A,\qquad GAG=G,\qquad AG=GA.
\tag{84.3}
$$
由交换性，第一式等价于 $A^2G=A$。

**命题 84.2（群逆的存在唯一性判据）。** 群逆存在当且仅当 $\operatorname{rank} A=\operatorname{rank} A^2$，即稳定指数不超过一；存在时它等于 Drazin 逆。

**证明。** 若存在群逆，$A=A^2G$ 给出 $\operatorname{im} A\subseteq\operatorname{im} A^2$，故相邻秩相等，稳定指数不超过一。若 $k=1$，(84.1) 即给出 (84.3)；若 $k=0$，通常的逆满足 (84.3)。唯一性在 $k=1$ 时由定理 84.1 给出，在 $k=0$ 时由 $AGA=A$ 左右乘 $A^{-1}$ 得 $G=A^{-1}$。$\square$

例如若 $A^2=A$ 是幂等算子，则 $V=\ker A\oplus\operatorname{im} A$，$A$ 在像上就是恒等，在核上为零。因此 $A^D=A$，也是群逆。

## 84.5 Drazin 逆与 Moore–Penrose 伪逆的比较

第九章的 Moore–Penrose 伪逆 $A^+$ 由给定正定内积下的最小二乘及最小范数问题刻画，并要求四条 Penrose 恒等式。Drazin 逆则由算子 $A$ 的稳定核与稳定像确定，不要求这些空间正交。

取实矩阵
$$
A=\begin{pmatrix}1&1\\0&0\end{pmatrix}.
$$
因 $A^2=A$，有 $A^D=A$。但关于标准欧氏内积，
$$
A^+=\frac12\begin{pmatrix}1&0\\1&0\end{pmatrix}.
$$
直接计算 $AA^+=\operatorname{diag}(1,0)$、$A^+A=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}$，两者均对称，且满足 $AA^+A=A,A^+AA^+=A^+$，故满足伪逆定义。两种逆不相等。若原矩阵是可逆的，两种逆都等于普通逆；非可逆情形下，应区分稳定子空间上的代数逆与正定内积下的最小二乘逆。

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
