# 第三十四章　只读一些列，怎样重建一个半正定矩阵

前几章讨论了用随机空间或加权抽样保持一个矩阵的值域和二次型。现在考虑原矩阵本身为半正定的情形。例如核函数在大量采样点上的 Gram 矩阵可能非常大，但每一个矩阵元素都能单独计算。如果想利用少量完整的列来逼近这个矩阵，最自然的要求不是只让近似值接近，而是同时保留半正定性、原来选中列上的精确值，并避免凭空增加矩阵的能量。本章展示如何从矩阵平方根上的正交投影重新理解 Nyström 公式，特别处理被选主子块的奇异情形，说明低秩近似为何可直接用于正则化系统的预处理。

## 34.1 公式中为什么会出现一个小矩阵的伪逆

设 $K\in\mathbb R^{n\times n}$ 为对称半正定矩阵，选一组互不相同的列指标 $J\subseteq\{1,\ldots,n\}$，将对应的标准基向量排成矩阵 $E\in\mathbb R^{n\times |J|}$。记
$$
 C=KE,\qquad W=E^TKE .
$$
定义 Nyström 列近似
$$
 N_J=CW^\dagger C^T .
$$
当被选主块 $W$ 正定时可以直接用逆矩阵；否则使用 Moore–Penrose 伪逆。注意这不是将任意列的正交投影简单左乘矩阵，因为那样通常不能保持对称。

**定理 34.1（平方根投影公式）。** 记 $P$ 为到 $\operatorname{ran}(K^{1/2}E)$ 的正交投影，则
$$
 N_J=K^{1/2}PK^{1/2},\qquad
 R_J:=K-N_J=K^{1/2}(I-P)K^{1/2}.
$$
特别地 $0\preceq N_J\preceq K$、$0\preceq R_J\preceq K$，并且
$$
 N_J E=KE,\qquad
 \operatorname{rank}N_J=\operatorname{rank}W .
$$

**证明。** 令 $F=K^{1/2}E$，则 $W=F^TF$、$C=K^{1/2}F$。对 $F$ 采用只保留正奇异值的奇异值分解，可得
$$
 F(F^TF)^\dagger F^T=P .
$$
代入定义即得到两个平方根公式；正交投影和其补投影均为半正定，因此得到矩阵序关系。又因为 $PF=F$，所以 $N_J E=K^{1/2}F=KE$。投影的值域包含于 $\operatorname{ran}K^{1/2}$，而 $K^{1/2}$ 在该空间上单射。取 $Q$ 为其像空间 $\operatorname{ran}F$ 的标准正交基矩阵，便有 $N_J=(K^{1/2}Q)(K^{1/2}Q)^T$，其秩等于 $\operatorname{rank}Q=\operatorname{rank}F=\operatorname{rank}W$。

这个结论解释了重复或线性相关的列为何没有增加近似秩。被选列与平方根矩阵的对应列之间具有相同的线性相关关系，但投影公式使用的是后者的欧氏几何。若新的列加入原有集合，投影空间只会增大，因此新残差在半正定序下不可能增大。

## 34.2 广义 Schur 补与插值的两个极值性质

通过同时重排行列编号，可将原矩阵写成
$$
 K=\begin{pmatrix}W&D^T\\D&T\end{pmatrix},
 \qquad C=\begin{pmatrix}W\\D\end{pmatrix}.
$$
此处 $W$ 可能奇异。由 $K\succeq0$ 可得 $\ker W\subseteq\ker D$：若 $Wz=0$，则对 $x=(z,0)^T$ 有 $x^TKx=0$，再由 $K^{1/2}x=0$ 得 $Kx=0$，故 $Dz=0$。

**命题 34.2（Schur 补残差）。** 即使 $W$ 奇异，也有
$$
 N_J=\begin{pmatrix}W&D^T\\D&DW^\dagger D^T\end{pmatrix},
 \qquad
 R_J=\begin{pmatrix}0&0\\0&T-DW^\dagger D^T\end{pmatrix}.
$$
其中右下角是半正定矩阵。并且在所有半正定、精确插值选中列的矩阵 $M$ 中，有 $N_J\preceq M$。

**证明。** 由于 $\ker W\subseteq\ker D$，$DW^\dagger W=D$。利用 $WW^\dagger W=W$ 展开 $CW^\dagger C^T$ 便得到两个分块式，残差的半正定性来自定理 34.1。另一半正定插值矩阵必能写成
$$
 M=\begin{pmatrix}W&D^T\\D&T_M\end{pmatrix}.
$$
对任意 $y$，在 $M$ 的二次型中代入向量 $(-W^\dagger D^Ty,y)^T$，就得到
$$
 y^T(T_M-DW^\dagger D^T)y\ge0.
$$
这说明 $M-N_J$ 只有右下块可能非零，而该块半正定，因此 $N_J\preceq M$。

还有一个不同的最大性结论。它是在规定近似矩阵的像，而不是规定插值列的条件下成立，因此并不与上面的最小性发生冲突。

**命题 34.3（固定像空间下的最大性）。** 若 $0\preceq M\preceq K$ 且 $\operatorname{ran}M\subseteq\operatorname{ran}C$，则 $M\preceq N_J$。

**证明。** 由 $M\preceq K$ 知 $\ker K\subseteq\ker M$，因此
$$
 H=(K^{1/2})^\dagger M(K^{1/2})^\dagger,\qquad
 M=K^{1/2}HK^{1/2},\qquad
 0\preceq H\preceq P_{\operatorname{ran}K}.
$$
而 $\operatorname{ran}M\subseteq\operatorname{ran}C$ 给 $\operatorname{ran}H\subseteq\operatorname{ran}((K^{1/2})^\dagger C)=\operatorname{ran}(K^{1/2}E)$。因此 $H=PHP$，且 $0\preceq H\preceq I$。对任意 $y$，有 $y^THy=(Py)^TH(Py)\le\|Py\|_2^2=y^TPy$，故 $H\preceq P$。作 $K^{1/2}$ 合同变换即得结论。

如果一个矩阵同时满足两组约束（精确插值、且在原矩阵以下并使用相同的像空间），它便只能是 Nyström 近似。

## 34.3 不必形成残差的迹与正则化求解

非负残差的谱范数与 Frobenius 范数都可以由它的迹控制：
$$
 \|R_J\|_2\le\|R_J\|_F\le\operatorname{tr}R_J.
$$
这是因为非负特征值的最大值、平方和平方根均不超过其和。如果已知 $K$ 的全部对角元，并令 $L=C(W^\dagger)^{1/2}$，则 $N_J=LL^T$ 且
$$
 \operatorname{tr}R_J
 =\sum_{i=1}^n K_{ii}-\sum_{i=1}^n\|L_{i,:}\|_2^2.
$$
计算这个迹不需要读取全部剩余矩阵元素。这使它成为一个确定性的误差证书，而不仅是低秩近似算法的经验终止指标。在浮点实现中，若因消去误差使该差值出现负数，应检查矩阵构造误差与舍入，不能将负数截成零再宣称残差准确为零。

**定理 34.4（岭系统的低秩预处理）。** 设 $\lambda>0$、$H=K+\lambda I$、$M=N_J+\lambda I$。则
$$
 I\preceq M^{-1/2}HM^{-1/2}
 \preceq\left(1+\frac{\|R_J\|_2}{\lambda}\right)I .
$$
故预处理后矩阵的谱条件数不超过 $1+\operatorname{tr}R_J/\lambda$。若 $N_J=LL^T$，预处理逆可用公式
$$
 M^{-1}=\lambda^{-1}
        \left(I-L(\lambda I+L^TL)^{-1}L^T\right)
$$
来作用于向量，因而内层求逆的维数只取决于低秩因子列数。

**证明。** 由 $H=M+R_J$ 与 $M\succeq\lambda I$，
$$
 0\preceq M^{-1/2}R_JM^{-1/2}
 \preceq\|R_J\|_2 M^{-1}
 \preceq\lambda^{-1}\|R_J\|_2 I.
$$
加上单位阵即给谱界，结合正定矩阵的条件数定义及迹上界即可。最后记 $D=(\lambda I+L^TL)^{-1}$，直接计算
$$
 (\lambda I+LL^T)(I-LDL^T)
 =\lambda I+L\bigl(I-(\lambda I+L^TL)D\bigr)L^T
 =\lambda I.
$$
由于 $M$ 可逆，两边乘以适当标量就得到逆矩阵公式。

在应用中，我们可以先选择若干列，提高近似质量直至迹证书达到设定容许值，然后用这份低秩因子构建预条件器。原问题仍然是完整矩阵上的方程；低秩预处理不等同于把原矩阵中其余项永久丢弃。

进一步阅读：Martinsson 与 Tropp 的 [Randomized Numerical Linear Algebra: Foundations and Algorithms](https://www.tropp.caltech.edu/books/MT20-Randomized-Numerical-arXiv-v3.pdf) 第 14 节，以及 Frangella、Tropp、Udell 的 [Randomized Nyström Preconditioning](https://tropp.caltech.edu/papers/FTU23-Randomized-Nystrom-SIMAX.pdf)。本章给出了列抽取、插值以及残差迹到确定性预处理界的论证。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　奇异主块并非错误。** 令 $K=\begin{pmatrix}1&1&1\\1&1&1\\1&1&2\end{pmatrix}$，选 $J=\{1,2\}$。证明 $K$ 半正定，计算 $W^\dagger$、$N_J$、$R_J$ 及近似秩。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　最小性与最大性不能互换。** 令 $K=\begin{pmatrix}2&1\\1&2\end{pmatrix}$，取 $J=\{1\}$。求 Nyström 近似；构造一个半正定插值矩阵严格大于它，另构造一个满足命题 34.3 条件却不插值的矩阵。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　何时增加列毫无改善。** 若向 $J$ 中加入指标 $i$，证明 $N_{J\cup\{i\}}=N_J$ 当且仅当 $(R_J)_{ii}=0$。再证明这等价于 $K$ 的第 $i$ 列含在已抽列的张成空间中。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　精确条件数和保守证书。** 设 $K=\operatorname{diag}(4,1,1/2)$，选择第一列作 Nyström 近似，取 $\lambda=1/4$。求预处理后三个特征值、实际条件数，以及定理 34.4 的迹条件数上界。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　不显式形成大逆。** 当 $L$ 只有一列非零向量 $u$ 时，从定理 34.4 的逆公式推出 $M^{-1}y$ 的表达式。分别讨论 $y\perp u$ 与 $y$ 平行于 $u$ 的情况，并解释正则项如何控制未被近似覆盖的方向。

</div>

[本章习题解答](SOLUTIONS.md#第三十四章)
