# 第二百三十三章 复 Schur 块重排、Sylvester 分离量与非正规谱空间

许多非正规特征值算法避免直接求条件性可能很差的特征向量矩阵，而先将原矩阵酉相似化成上三角的 Schur 形式。Schur 形式中，谱值由对角线表示，不变空间则由适当排列的前若干列表示。若要改变谱的顺序，需控制两个 Schur 块之间的矩阵分离量；两组特征值仅仅互异并不足以保证这一操作的数值条件良好。

## 233.1 Schur 形式与不变空间

任意复方阵 $A\in\mathbb C^{n\times n}$ 都有酉相似分解 $A=UTU^\ast$，其中 $U$ 酉、$T$ 上三角。证明可以按维数归纳：先选任意特征值及对应单位特征向量作为酉基的第一列，补成酉基后，相似矩阵的第一列在主对角元以下全为0。再对右下的较低维方阵做同样构造，并仅改变后续酉基，即得到上三角形式。三角矩阵的特征值就是对角元。

设已经得到一个块形式

$$
T=\begin{pmatrix}A_1&C\\0&A_2\end{pmatrix},
$$

其中 $A_1\in\mathbb C^{p\times p}$、$A_2\in\mathbb C^{q\times q}$，$p+q=n$。第一个坐标块是 $T$ 的不变子空间，所以 $U$ 的前 $p$ 列是原矩阵 $A$ 对应的不变子空间。但第二个坐标块在 $C\ne0$ 时一般不是不变子空间；它虽然提供第二组特征值，却不一定提供独立的特征向量或不变空间。因此，交换两个块不能简单将坐标块置换后就宣称得到仍为上三角的 Schur 形式。

## 233.2 Sylvester 分离量刻画块解的条件性

假设两块谱不相交：$\sigma(A_1)\cap\sigma(A_2)=\varnothing$。考虑线性算子

$$
\mathcal L(X)=A_1X-XA_2,\qquad X\in\mathbb C^{p\times q}.
$$

在任意矩阵上采用 Frobenius 范数。定义

$$
\operatorname{sep}(A_1,A_2)=
\min_{\|X\|_F=1}\|A_1X-XA_2\|_F.
$$

将矩阵按列向量化，$\operatorname{vec}(\mathcal L(X))=(I_q\otimes A_1-A_2^T\otimes I_p)\operatorname{vec}(X)$，其中向量化为范数保持的线性同构。所以这个分离量是该 $pq$ 阶矩阵的最小奇异值。

若两块谱不相交，则 $\mathcal L$ 可逆。证明可以先分别将 $A_1,A_2$ 酉相似成上三角形式，矩阵方程的 Frobenius 范数保持。对两个上三角矩阵，按列从左向右、每列从下向上求解 $A_1X-XA_2=F$：在分量 $(i,j)$ 中，未知量 $x_{ij}$ 的系数为 $(A_1)_{ii}-(A_2)_{jj}$，其它量均已由此前的求解次序确定，故存在唯一解。反过来若两谱相交，可选 $A_1$ 的右特征向量 $u$ 与 $A_2$ 对应的左特征向量 $v^\ast$，得到非零 $uv^\ast$ 落在 $\mathcal L$ 的核中。因此谱不交等价于分离量严格正。

若已认证 $\operatorname{sep}(A_1,A_2)\ge s>0$，近似解 $\widehat X$ 对原方程 $A_1X-XA_2=F$ 的残差界为 $r=\|A_1\widehat X-\widehat X A_2-F\|_F$，则

$$
\|\widehat X-X\|_F\le r/s.
$$

这是方程逆算子范数的精确尺度；如果两块都正规，则通过双方酉对角化可看出

$$
\operatorname{sep}(A_1,A_2)
=\min_{\lambda\in\sigma(A_1),\,\mu\in\sigma(A_2)}|\lambda-\mu|.
$$

对于非正规块，此等式通常失效。例如 $A_1=\begin{pmatrix}0&M\\0&0\end{pmatrix}$、$A_2=(1)$，$M>0$。谱集合距离始终为1，但方程算子是 $X\mapsto(A_1-I)X$，逆为 $\begin{pmatrix}-1&-M\\0&-1\end{pmatrix}$，其范数至少 $M$，故 $\operatorname{sep}\le1/M$。这个例子说明单独检查谱间隔不能认证 Schur 块重排精度。

## 233.3 用 Sylvester 方程恢复第二组不变空间

假设两谱不交，令 $X$ 为唯一解

$$
A_1X-XA_2=-C.
$$

则第二组谱对应的不变图空间可由矩阵 $\binom X{I_q}$ 表示，因为

$$
T\begin{pmatrix}X\\I_q\end{pmatrix}
=\begin{pmatrix}A_1X+C\\A_2\end{pmatrix}
=\begin{pmatrix}X\\I_q\end{pmatrix}A_2.
$$

取其薄 QR 分解 $\binom X{I_q}=Q_2R$，$Q_2^\ast Q_2=I_q$、$R$ 可逆。于是 $TQ_2=Q_2 R A_2 R^{-1}$。再将 $Q_2$ 补成酉基 $[Q_2,Q_c]$，便得到酉相似后的第一块为 $R A_2 R^{-1}$，下左块严格零。剩余块的特征值由整个行列式分解确定为原 $A_1$ 的特征值。若需要完全上三角化，只需分别对这些对角块作 Schur 分解，而不改变新块间的上三角关系。

此方法说明了为什么求解 Sylvester 方程可以实现精确算术下的 Schur 块重排。它不是直接置换原对角元素，而是重新建立代表目标不变空间的酉基。

## 233.4 近似图空间的原残差验收

若得到的是近似解 $\widehat X$，记原方程残差 $J=A_1\widehat X-\widehat X A_2+C$。定义近似图矩阵 $H=\binom{\widehat X}{I_q}$。则原代数关系变为

$$
TH-HA_2=\begin{pmatrix}J\\0\end{pmatrix}.
$$

设精确 QR 分解 $H=\widehat Q R$，其中 $\widehat Q^\ast\widehat Q=I_q$，$R$ 可逆。因为任意向量 $v$ 满足 $\|Hv\|_2^2=\|\widehat X v\|_2^2+\|v\|_2^2\ge\|v\|_2^2$，故 $\|R^{-1}\|_2\le1$。于是

$$
\|T\widehat Q-\widehat Q R A_2 R^{-1}\|_F
\le\|J\|_F.
$$

这说明在精确正交化下，重新排列得到的不变子空间残差可由原 Sylvester 残差上界控制。若再有可靠的分离量下界 $s$，则真实图系数误差不超过 $\|J\|_F/s$。注意残差本身与前向误差不是同一件事：即使残差较小，若分离量也很小，真实图系数仍可能高度不确定。实际 QR、乘法和线性求解还需计入各自已证误差。

## 习题

<div data-mb-exercise="ch233-ex01">

设 $T=\begin{pmatrix}1&6\\0&3\end{pmatrix}$。求实现第二个谱块不变图空间的标量 $X$，给出相应单位向量并核对特征关系。

</div>

<div data-mb-exercise="ch233-ex02">

取 $A_1=\operatorname{diag}(1,2)$、$A_2=\operatorname{diag}(4,6)$。求精确分离量。若 Sylvester 近似解的 Frobenius 残差为0.006，给解的误差界。

</div>

<div data-mb-exercise="ch233-ex03">

取 $A_1=\begin{pmatrix}0&100\\0&0\end{pmatrix}$、$A_2=(1)$。证明两谱距离为1但分离量至多0.01，并解释可否用谱距离替代分离量给原方程误差证书。

</div>

<div data-mb-exercise="ch233-ex04">

仍取题1的 $T$，若近似系数 $\widehat X=2.9$，计算原 Sylvester 残差和估计的前向图系数误差。用归一化后的图向量计算或界定不变空间的特征残差。

</div>

<div data-mb-exercise="ch233-ex05">

给出两个具有共同特征值的标量谱块 $A_1,A_2$ 及一个非零右端 $C$，使得用于重排的 Sylvester 方程无解。说明谱不交假设为什么不可省略。

</div>

[本章习题解答](SOLUTIONS.md#第二百三十三章)
