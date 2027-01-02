# 第一百八十三章　Douglas 因子分解、值域包含与半正定序

矩阵方程 $BC=A$ 可解当且仅当 $A$ 的每一列都属于 $B$ 的值域。在可解情形，可利用半正定序刻画最小谱范数因子 $C$ 的范数，无需 $B$ 可逆或满秩。本章用有限维的伪逆与正交投影证明值域包含、半正定序比较与因子分解的等价性，并讨论最小谱范数解与最小 Frobenius 范数解。

## 183.1 矩形矩阵的因子方程与伪逆解

设 $A\in\mathbb C^{m\times p}$、$B\in\mathbb C^{m\times q}$，其中 $m,p,q\ge1$。两矩阵的列数可以不同，但输出空间均为 $\mathbb C^m$。定义因子变量 $C\in\mathbb C^{q\times p}$。

由第9章的 Moore–Penrose 伪逆，$BB^+$ 为到 $\operatorname{im}B$ 的正交投影，$B^+B$ 为到 $(\ker B)^\perp$ 的正交投影。令
$$
C_0=B^+A.
\tag{183.1}
$$
若 $\operatorname{im}A\subseteq\operatorname{im}B$，则 $BC_0=BB^+A=A$。此外 $\operatorname{im}C_0\subseteq(\ker B)^\perp$，因为伪逆的值域正是这个正交补。

反之，若 $A=BC$，则任意 $Az=B(Cz)$ 属于 $\operatorname{im}B$，故值域包含条件必要。因此它等价于因子方程可解。解的全部形式为
$$
C=C_0+N,\qquad BN=0.
\tag{183.2}
$$
该表达式来自任意两解之差满足齐次方程。其中 $N$ 的各列属于 $\ker B$，而 $C_0$ 的列属于其正交补。

## 183.2 Douglas 因子分解与最小谱范数

以下矩阵范数采用 Euclidean 诱导谱范数 $\|\cdot\|_2$。序不等式中的矩阵 $AA^*,BB^*$ 均为 $m\times m$。

**定理 183.1（有限维 Douglas 因子分解）。** 下列三个条件等价：

1. $\operatorname{im}A\subseteq\operatorname{im}B$。
2. 存在实数 $\lambda\ge0$，使 $AA^*\preceq\lambda BB^*$。
3. 存在矩阵 $C$，使 $A=BC$。

在这些条件成立时，给定任意 $\lambda\ge0$，有
$$
AA^*\preceq\lambda BB^*
\quad\Longleftrightarrow\quad
\|C_0\|_2^2\le\lambda.
\tag{183.3}
$$
此外所有因子解中谱范数的最小值为 $\|C_0\|_2$。

**证明。** 第183.1节已证明条件1与条件3等价。若条件3成立，由 $CC^*\preceq\|C\|_2^2 I_q$ 及合同保持半正定序，
$$
AA^*=BCC^*B^*\preceq\|C\|_2^2 BB^*,
$$
即条件2成立。若条件2成立，任意 $x\in\ker B^*$ 满足
$$
0\le\|A^*x\|_2^2\le\lambda\|B^*x\|_2^2=0,
$$
故 $x\in\ker A^*$，即 $\ker B^*\subseteq\ker A^*$。取正交补，使用有限维恒等式 $(\ker B^*)^\perp=\operatorname{im}B$，得到 $\operatorname{im}A\subseteq\operatorname{im}B$。

若 $AA^*\preceq\lambda BB^*$，对两侧同时左乘 $B^+$、右乘 $(B^+)^*$，有
$$
C_0C_0^*\preceq\lambda B^+BB^*(B^+)^*
=\lambda(B^+B)\preceq\lambda I_q.
$$
结合 $B^+B$ 为正交投影及最大特征值与奇异值的关系，$\|C_0\|_2^2\le\lambda$。反向由 $A=BC_0$ 以及前面3推出2的估计即得。这证明了 (183.3)。

任意因子解 $C$ 都满足 $B^+BC=C_0$，而 $B^+B$ 为范数至多为1的正交投影，所以 $\|C_0\|_2\le\|C\|_2$。$C_0$ 本身为解，因此最小值由该解取得。$\square$

特别地，当 $AA^*\preceq BB^*$ 时，存在范数至多1的因子 $C_0$，即从 $\mathbb C^p$ 到 $\mathbb C^q$ 的收缩映射。反过来若存在收缩因子，则 $AA^*\preceq BB^*$。此结论无需 $B$ 为满射。

## 183.3 最优常数的变分形式

若 $\operatorname{im}A\subseteq\operatorname{im}B$ 且 $B\ne0$，定义
$$
\lambda_*=\sup_{x:\,B^*x\ne0}
\frac{\|A^*x\|_2^2}{\|B^*x\|_2^2}.
\tag{183.4}
$$
由值域包含，$B^*x=0$ 时也有 $A^*x=0$，所以变分式中排除的方向不构成额外的二次型约束。

**命题 183.2（最优半正定序常数的变分式）。** 在上述前提下，$\lambda_*=\|B^+A\|_2^2$，且上确界为最大值。若 $B=0$，则值域包含要求 $A=0$，此时最优半正定序常数定义为0。

**证明。** 半正定序 $AA^*\preceq\lambda BB^*$ 等价于对所有 $x$，$\|A^*x\|_2^2\le\lambda\|B^*x\|_2^2$。若 $B^*x=0$，该式自动成立；若非零，等价于比值不超过 $\lambda$。所以 (183.4) 是全部合法 $\lambda$ 的最小值，由 (183.3) 恰等于 $\|C_0\|_2^2$。

下面证明上确界可达。将 $x$ 在 $\operatorname{im} B$ 与 $\ker B^*$ 上作正交分解，可舍去后一分量，因为 $A^*$、$B^*$ 均在该分量上取零值。故只需在 $\operatorname{im}B$ 的单位球面上求最大值，分母在其上严格正（两个正交子空间的交为零空间），分子和分母均连续。由于 $B\ne0$，这个球面非空且紧，故最大值存在。$B=0$ 时结论由定义和 $A=0$ 立即得到。$\square$

## 183.4 谱范数和 Frobenius 范数的最小解

利用 (183.2) 可进一步得到
$$
C^*C=C_0^*C_0+N^*N
\tag{183.5}
$$
因为 $\operatorname{im}C_0\perp\operatorname{im}N$，所以 $C_0^*N$ 和 $N^*C_0$ 均为零。这再次证明 $\|C_0\|_2$ 最小，因为半正定增加不能降低最大特征值。对等式取迹得
$$
\|C\|_F^2=\|C_0\|_F^2+\|N\|_F^2,
$$
故 Frobenius 范数的最小解唯一，即 $N=0$。令 $\mu=\|C_0\|_2$。由 (183.5)，因子解 $C=C_0+N$（$BN=0$）达到最小谱范数，当且仅当 $C^*C\preceq\mu^2I_p$，即 $N^*N\preceq\mu^2I_p-C_0^*C_0$。这一条件连同 $BN=0$ 刻画了全部谱范数最小解；当 $\mu=0$ 时也有效。谱范数最小解一般不唯一。例如取 $B=(1,0)$、$A=(1,0)$，则
$$
C_0=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
C_s=\begin{pmatrix}1&0\\0&s\end{pmatrix}
$$
在任意 $|s|\le1$ 时都是谱范数为1的解，但只有 $s=0$ 时 Frobenius 范数最小。谱范数最小化与 Frobenius 范数最小化的最优解集合一般不同。

## 习题

<div data-mb-exercise="ch183-ex01">

**183.1** 取 $B=\operatorname{diag}(2,0)$、$A=\operatorname{diag}(1,0)$，求 $C_0$ 和最优非负常数 $\lambda$ 使 $AA^*\preceq\lambda BB^*$，再写出全部因子解。

</div>

<div data-mb-exercise="ch183-ex02">

**183.2** 令 $B=(1,0)^{\mathsf T}$、$A=(1,1)^{\mathsf T}$，说明为什么不存在任何有限非负常数 $\lambda$ 使 $AA^*\preceq \lambda BB^*$，并验证因子方程无解。

</div>

<div data-mb-exercise="ch183-ex03">

**183.3** 令 $B=\operatorname{diag}(3,1)$、$A=\operatorname{diag}(1,2)$，用式 (183.4) 求最优常数，并给出一个达到该最大比值的非零向量。

</div>

<div data-mb-exercise="ch183-ex04">

**183.4** 取 $B=(1,0)$、$A=(1,0)$。求全部谱范数最小解，比较其中的 Frobenius 范数，指出由伪逆构造的最小解。

</div>

<div data-mb-exercise="ch183-ex05">

**183.5** 证明在值域包含的前提下，所有满足 $\operatorname{im} C\subseteq(\ker B)^\perp$ 的因子解中只有一个，即 $C_0=B^+A$；并验证 $B=0$ 时的情形。

</div>
