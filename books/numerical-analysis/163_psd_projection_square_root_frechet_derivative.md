# 第一百六十三章 半正定锥的投影与矩阵正部的导数

若未知量本身是一个对称矩阵，约束可能是它的所有二次型非负，而不是矩阵元素逐个非负。保持半正定性的投影因此要截断特征值，而非截断元素。求其线性化时也不能只考虑各特征值的移动：扰动还会在正负特征子空间之间产生耦合。幸运的是，只要谱与零分开，即使特征值重复，也可以避开逐根求特征向量导数，借助一个 Sylvester 方程得到整个矩阵的 Fréchet 导数。

## 163.1 最近的半正定矩阵

记 $\mathbb S^n$ 为实对称 $n\times n$ 矩阵组成的实线性空间（$n\ge1$），内积是 $\langle U,V\rangle=\operatorname{tr}(UV)$，范数为 Frobenius 范数 $\|\cdot\|_F$。矩阵作为 $\mathbb R^n$ 上线性算子的通常欧氏算子范数另记 $\|\cdot\|_2$。半正定锥 $\mathbb S_+^n=\{X\in\mathbb S^n:v^TXv\ge0,\ v\in\mathbb R^n\}$ 非空闭凸，因为它是这些关于 $X$ 的闭半空间的交。

若 $X,Y$ 均半正定，则 $\operatorname{tr}(XY)=\operatorname{tr}(X^{1/2}YX^{1/2})\ge0$，其中半正定平方根按对称谱分解构造，最后一个矩阵半正定。反过来，若 $X$ 对所有半正定矩阵的内积非负，测试 $Y=vv^T$ 就给 $v^TXv\ge0$，故半正定锥自对偶。

对任意 $A=Q\operatorname{diag}(\lambda_1,\ldots,\lambda_n)Q^T\in\mathbb S^n$（$Q$ 正交），定义正、负部

$$
A_+=Q\operatorname{diag}(\max(\lambda_i,0))Q^T,\qquad
A_-=Q\operatorname{diag}(\max(-\lambda_i,0))Q^T .
$$

两个定义不依赖于重复特征值所在子空间内的正交基，因为同一特征空间的系数相同。由谱分解有 $A=A_+-A_-$、$A_\pm$ 半正定、$A_+A_-=0$。对任意 $Y\in\mathbb S_+^n$，

$$
\langle A-A_+,Y-A_+\rangle=-\operatorname{tr}(A_-Y)\le0.
$$

这恰好是欧氏投影的最优性条件，因而 $P_{\mathbb S_+^n}(A)=A_+$。以下简单记为 $P(A)$。和其它闭凸集的投影一样，它是 $1$-Lipschitz 的（第147章的法向量内积证明适用于这个内积空间）。

例如 $A=\begin{pmatrix}1&2\\2&1\end{pmatrix}$ 的特征值是3与 $-1$，所以最近半正定矩阵为 $\frac32\begin{pmatrix}1&1\\1&1\end{pmatrix}$。原矩阵所有元素已经非负，却并不半正定。这说明元素正部运算与矩阵正部运算是两种不同的映射。

## 163.2 不需要求特征向量的微小转角

暂设 $A$ 的所有特征值非零，记 $g=\min_i|\lambda_i|>0$。定义 $C=(A^2)^{1/2}=|A|$ 为正定平方根；由特征值公式有 $P(A)=(A+C)/2$。考虑小的对称扰动 $H$，取 $\|H\|_2<g/2$，则 $A+H$ 仍可逆：对单位向量 $v$，$\|(A+H)v\|\ge g-\|H\|_2>g/2$。设 $B=((A+H)^2)^{1/2}$、$\Delta=B-C$。$B,C$ 的最小特征值分别至少为 $g/2,g$。

虽然矩阵不一定交换，却有精确恒等式

$$
B\Delta+\Delta C=B^2-C^2=AH+HA+H^2 .
$$

对任意实矩阵 $Z$，用 $B,C$ 各自正交特征基分别变换其行、列，$\|Z\|_F$ 不变，而方程 $BZ+ZC=W$ 变成每个元素乘相应两个正特征值之和。因此该方程唯一可解，逆的 Frobenius 算子范数至多 $1/(\lambda_{\min}(B)+\lambda_{\min}(C))\le2/(3g)$。由上式以及 $\|UV\|_F\le\|U\|_2\|V\|_F$、$\|VU\|_F\le\|U\|_2\|V\|_F$（分别对列或行向量求和），得 $\|\Delta\|_F=O(\|H\|_F)$，常数允许依赖于固定的 $A$。

将 $B=C+\Delta$ 代入平方恒等式，得到

$$
C\Delta+\Delta C=AH+HA+H^2-\Delta^2 .
$$

定义线性算子 $\mathcal T_C(Z)=CZ+ZC$，它在全体实矩阵上可逆且逆范数至多 $1/(2g)$。对称右端的解本身对称，因为转置后还是同一方程，而解唯一。令 $Y=\mathcal T_C^{-1}(AH+HA)$。由上式和 $\Delta$ 的范数界，有

$$
\|\Delta-Y\|_F\le
\frac{1}{2g}\bigl(\|H\|_F^2+\|\Delta\|_F^2\bigr)
=O(\|H\|_F^2).
$$

因此 $Y$ 是绝对值矩阵的一阶线性增量；推导没有选择某个特征向量在扰动后的连续分支。

## 163.3 导数的系数为什么仍在 $[0,1]$

**定理（谱不经过零时的矩阵正部导数）。** 在前节假设下，$P:\mathbb S^n\to\mathbb S^n$ 在 $A$ 可 Fréchet 微分。其导数 $\mathcal D_A$ 满足

$$
\mathcal D_A(H)=\tfrac12\bigl(H+\mathcal T_{|A|}^{-1}(AH+HA)\bigr).
$$

在 $A$ 的正交特征基中，若 $\widehat H=Q^THQ$，则

$$
(Q^T\mathcal D_A(H)Q)_{ij}
=d_{ij}\widehat H_{ij},\qquad
d_{ij}=\frac12\left(1+\frac{\lambda_i+\lambda_j}{|\lambda_i|+|\lambda_j|}\right).
$$

作为 $\mathbb S^n$ 上关于 Frobenius 内积的线性算子，$\mathcal D_A$ 自伴且 $0\preceq\mathcal D_A\preceq I$（这里的不等式是线性算子的二次型序）。

**证明。** 由 $P(A+H)=(A+H+B)/2$ 与前节余项，有 $P(A+H)-P(A)-\mathcal D_A(H)=O(\|H\|_F^2)$，所以所给线性算子确为导数。在 $Q$ 的基下，Sylvester 方程 $(|\lambda_i|+|\lambda_j|)Y_{ij}=(\lambda_i+\lambda_j)\widehat H_{ij}$，即得系数。分母非零且 $|\lambda_i+\lambda_j|\le|\lambda_i|+|\lambda_j|$，故 $0\le d_{ij}\le1$，且 $d_{ij}=d_{ji}$，映射保持对称矩阵。对任意 $H,H'$，

$$
\langle H',\mathcal D_A(H)\rangle=\sum_{i,j}d_{ij}\widehat H'_{ij}\widehat H_{ij}
=\langle\mathcal D_A(H'),H\rangle.
$$

取 $H'=H$ 即得二次型在0与 $\|H\|_F^2$ 之间。证毕。

若两特征值同正，$d_{ij}=1$；若同负，$d_{ij}=0$；若 $\lambda_i>0>\lambda_j$，$d_{ij}=\lambda_i/(\lambda_i-\lambda_j)$。正负子空间之间的扰动不会全部保留或全部舍去，而是取这个由两侧谱量决定的比例。

## 163.4 导数有统一界，曲率却没有

考虑 $A_\epsilon=\operatorname{diag}(\epsilon,-\epsilon)$（$\epsilon>0$），扰动 $sH$，其中

$$
H=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$

$A_\epsilon+sH$ 的平方恰等于 $(\epsilon^2+s^2)I$，故其正部精确为 $\bigl(A_\epsilon+sH+\sqrt{\epsilon^2+s^2}I\bigr)/2$。按导数系数，$\mathcal D_{A_\epsilon}(H)=H/2$。扣掉线性项，剩下

$$
P(A_\epsilon+sH)-P(A_\epsilon)-sH/2
=\tfrac12(\sqrt{\epsilon^2+s^2}-\epsilon)I .
$$

Frobenius 范数除以 $s^2$，当 $s\to0$ 时趋于 $\sqrt2/(4\epsilon)$。所以随谱逼近零，局部二阶余项的常数可以发散，尽管导数的 Frobenius 算子范数始终不超过1。不能把导数的统一谱界和二阶余量的统一控制视为同一件事；下一章需要专门处理真正等于零的特征子空间。

## 习题

<div data-mb-exercise="ch163-ex01">

计算第163.1节的矩阵的 $A_+$、$A_-$ 与投影距离，并核对 $A_+A_-=0$。为什么逐元素取正部没有解决此例的投影？

</div>

<div data-mb-exercise="ch163-ex02">

令 $C=\operatorname{diag}(1,3)$，求 Sylvester 方程 $CZ+ZC=\begin{pmatrix}4&8\\8&12\end{pmatrix}$ 的解。证明对任意右端，Frobenius 逆范数的最佳常数为 $1/2$。

</div>

<div data-mb-exercise="ch163-ex03">

对 $A=\operatorname{diag}(2,-1)$，给出 $\mathcal D_A(H)$ 对一般 $2\times2$ 对称 $H$ 的表达，并在纯非对角扰动 $H=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ 时说明线性化保留的比例。

</div>

<div data-mb-exercise="ch163-ex04">

在第163.4节的例子中，先证明 $\|P(A_\epsilon+sH)-P(A_\epsilon)-sH/2\|_F\le \sqrt2 s^2/(4\epsilon)$，再证明不能选一个与 $\epsilon>0$ 无关的统一二阶常数，即使只让 $s$ 充分接近0。

</div>

<div data-mb-exercise="ch163-ex05">

取 $A=\operatorname{diag}(1,1,-2)$。按前两个坐标和第三坐标分块，写出导数对一般 $H$ 的块公式，证明旋转正的二重特征子空间中的基不改变所得导数。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十三章)
