# 第三章　实对称矩阵的谱、Jordan 标架与平方锥

矩阵 $\begin{pmatrix}1&1\\1&1\end{pmatrix}$ 的像是一条直线，核则是与它垂直的另一条。把矩阵除以 $2$ 得到向像空间的正交投影。在这个例子中，矩阵的平方、平方根和两个方向上的伸缩都可以从投影读出。一般实对称矩阵也有这样的描述，不过不同特征值对应的投影未必只有秩一。这一区别决定了哪些投影由矩阵唯一给出。

## 3.1 对称矩阵中的乘法与内积

令 $n\ge1$、$J=\operatorname{Sym}_n(\mathbb R)$，即实对称 $n$ 阶矩阵组成的实向量空间。由于 $(XY+YX)^{\mathsf T}=XY+YX$ 对对称 $X,Y$ 成立，$J$ 是 $M_n(\mathbb R)^+$ 的带单位 Jordan 子代数。单位是 $I_n$，Jordan 幂等于普通矩阵幂。最后一句由递归定义得到，因为 $X$ 与它的矩阵幂交换。

有限维带单位的实 Jordan 代数若带有正定内积，且其每个左乘算子 $L_X$ 都对该内积自伴，称为欧几里得 Jordan 代数。这里采用
$$
\langle X,Y\rangle=\operatorname{tr}(XY).
$$
因为矩阵对称，此式等于 $\sum_{i,j}X_{ij}Y_{ij}$，故正定。由迹的循环性，
$$
\langle X\circ Y,Z\rangle
=\tfrac12\operatorname{tr}((XY+YX)Z)
=\tfrac12\operatorname{tr}(Y(ZX+XZ))
=\langle Y,X\circ Z\rangle .
$$
所以 $J$ 满足上述定义。在这个内积下，第二章的 Peirce 分量也彼此正交，因为不同特征值的自伴算子特征向量正交。

## 3.2 从一个极值找出谱投影

**定理 3.1（实对称矩阵的谱分解）。** 对每个 $X\in J$，有不同的实数 $\lambda_1,\dots,\lambda_m$ 和非零正交投影 $P_1,\dots,P_m\in J$，使
$$
X=\sum_{i=1}^m\lambda_iP_i,\qquad
P_iP_j=0\ \ (i\ne j),\qquad \sum_{i=1}^mP_i=I_n .
$$
忽略排序后，配对 $(\lambda_i,P_i)$ 由 $X$ 唯一决定。对每个 $i$，
$$
P_i=\prod_{j\ne i}\frac{X-\lambda_j I_n}{\lambda_i-\lambda_j},
$$
其中同一矩阵的各多项式因子可用 Jordan 乘法或普通乘法。当 $m=1$ 时，空积为 $I_n$。

**证明。** 在实单位球面上最大化连续函数 $v\mapsto v^{\mathsf T}Xv$，紧性给出一个最大点 $v$。若 $w$ 是任意与 $v$ 垂直的单位向量，曲线 $\cos t\,v+\sin t\,w$ 在球面内。沿它在 $0$ 处求导，得 $2w^{\mathsf T}Xv=0$。故 $Xv$ 是 $v$ 的实标量倍数。如果 $n=1$，这一结论直接成立。由对称性，$v^\perp$ 受 $X$ 保持，因为对 $y\in v^\perp$ 有 $v^{\mathsf T}Xy=(Xv)^{\mathsf T}y=0$。将同一论证用于 $X|_{v^\perp}$，对维数归纳，得到一组正交归一的特征向量基。

按不同特征值合并向量，取 $P_i$ 为到对应特征空间的正交投影，可得全部等式。在这样的分解中，$X$ 在 $\operatorname{im}P_i$ 上按 $\lambda_i$ 作用。反过来，若 $Xv=\lambda_i v$，分解 $v=\sum_jP_jv$ 并比较各个分量，得到 $P_jv=0$ 对 $j\ne i$ 成立。因此 $\operatorname{im}P_i=\ker(X-\lambda_i I_n)$，正交投影只由该空间决定，证明了唯一性。最后，显示的乘积在每个特征空间上按标量评价。它在 $\lambda_i$ 上给 $1$，在其余特征值上给 $0$，故等于 $P_i$。

在本节的矩阵代数中，$P^2=P$ 的对称矩阵恰是正交投影。由定理 3.1，幂等意味着每个特征值满足 $\lambda^2=\lambda$，所以只能是 $0$ 或 $1$。反过来，向子空间的正交投影在像上是恒等，在正交补上是零，因而幂等。两个对称幂等元 $P,Q$ 的 Jordan 正交与普通乘积 $PQ=0$ 等价。确实，在按 $\operatorname{im}P$ 与 $\ker P$ 分块的正交基中，$P\circ Q$ 具有第二章例题 2.3 的形式。它等于零时，$Q$ 在像空间的方块及两个交叉方块都为零，于是 $PQ=0$。若 $PQ=0$，转置给 $QP=0$，从而 $P\circ Q=0$。

称非零幂等元是本原的，如果它不能写成两个非零正交幂等元的和。秩一投影本原，因为两个正交投影的像空间正交，和的秩是秩之和。秩至少为二的投影可把像空间正交拆成一条直线和其正交补，因此不是本原的。由两两正交的本原幂等元组成、且和为单位的有限族称为 Jordan 标架。取一组正交归一的特征向量，把每个 $P_i$ 按其空间的基细分为秩一投影，即得到适配于 $X$ 的标架。重复特征值时，这个细分可以依赖所选的基。例如 $I_2$ 对应整个 $\mathbb R^2$ 的投影是唯一的，而在任意一对正交直线上取投影都可以得到它的标架。

## 3.3 平方锥与矩阵压缩

称 $X\in J$ 半正定，如果 $v^{\mathsf T}Xv\ge0$ 对所有 $v\in\mathbb R^n$ 成立。记 $J_+$ 为这样的矩阵构成的集合。这个集合是闭凸锥，因为每个固定 $v$ 的条件是关于 $X$ 的闭线性不等式。称 $X$ 正定，如果对每个非零 $v$ 不等式严格成立。

**命题 3.2（哪些矩阵有对称平方根）。** $J_+=\{Y^2:Y\in J\}$，且每个 $X\in J_+$ 有唯一的半正定平方根。相对于 $\langle\ ,\ \rangle$，该锥自对偶，即
$$
J_+=\{X\in J:\langle X,Y\rangle\ge0\text{ 对所有 }Y\in J_+\}.
$$

**证明。** 若 $X=Y^2$，则 $v^{\mathsf T}Xv=\|Yv\|^2\ge0$。反过来，定理 3.1 的特征向量表明 $X\in J_+$ 等价于它的各特征值 $\lambda_i\ge0$。此时取 $S=\sum_i\sqrt{\lambda_i}P_i$，正交性给 $S^2=X$，各特征值又表明 $S\in J_+$。若 $R\in J_+$ 也满足 $R^2=X$，则 $R$ 与 $X$ 交换，所以 $R$ 保持 $X$ 的各个特征空间。在 $\lambda_i$ 空间上，$R$ 是半正定自伴算子，且平方为 $\lambda_i$ 倍恒等。它的所有特征值只能是 $\sqrt{\lambda_i}$，故在该空间上就是 $\sqrt{\lambda_i}$ 倍恒等。这给出唯一性。

若 $X,Y\in J_+$，把 $Y$ 按正交归一特征向量分解为 $\sum_j\mu_jv_jv_j^{\mathsf T}$，其中 $\mu_j\ge0$，则
$$
\langle X,Y\rangle=\sum_j\mu_jv_j^{\mathsf T}Xv_j\ge0 .
$$
反过来，若 $X$ 在右端集合中，对任意 $v$ 可取 $Y=vv^{\mathsf T}\in J_+$，从而 $v^{\mathsf T}Xv=\langle X,Y\rangle\ge0$。所以 $X\in J_+$，自对偶性得证。

**命题 3.3（二次算子在矩阵中是合同变换）。** 对 $X,Y\in J$，第二章定义的 $U_X=2L_X^2-L_{X^2}$ 满足 $U_XY=XYX$。它把 $J_+$ 映入 $J_+$。若 $X$ 可逆，则 $U_X$ 在 $J_+$ 上为双射，其逆是 $U_{X^{-1}}$。

**证明。** 展开对称乘积，
$$
2X\circ(X\circ Y)-X^2\circ Y
=\tfrac12(X^2Y+2XYX+YX^2)-\tfrac12(X^2Y+YX^2)=XYX.
$$
若 $Y\in J_+$，则 $v^{\mathsf T}XYXv=(Xv)^{\mathsf T}Y(Xv)\ge0$。当 $X$ 可逆时，$X^{-1}$ 也对称，且两次相反的合同变换复合为恒等。两者都保持半正定性，故限制后仍互逆。

**例题 3.4（奇异矩阵的平方根和压缩）。** 对章首的 $X=\begin{pmatrix}1&1\\1&1\end{pmatrix}$，向量 $(1,1)^{\mathsf T}$ 和 $(1,-1)^{\mathsf T}$ 分别有特征值 $2$ 与 $0$。谱投影为 $P=X/2$ 和 $I_2-P$，因此 $X$ 的半正定平方根为 $\sqrt{2}\,P=X/\sqrt{2}$。对半正定矩阵 $E_{11}$，计算得 $U_XE_{11}=X$。另一方面，$U_X(I_2-P)=0$，因为 $X(I_2-P)=0$。奇异的合同变换仍保留平方锥，却可能把一个非零投影压成零。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（三个不同的谱投影）。** 令 $X=\begin{pmatrix}2&1&0\\1&2&0\\0&0&-1\end{pmatrix}$。求特征值与正交谱投影，写出特征值 $1$ 的投影作为 $X$ 的多项式。用谱分解求 $X^2$，并判断 $X$、$X^2$ 各自是否半正定。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（秩二投影给出的三个分量）。** 在 $\operatorname{Sym}_4(\mathbb R)$ 取 $e=\operatorname{diag}(1,1,0,0)$。写出三个 Peirce 空间的形状及维数。对 $B=\begin{pmatrix}1&2\\0&1\end{pmatrix}$，令 $Y=\begin{pmatrix}0&B\\B^{\mathsf T}&0\end{pmatrix}$，计算 $Y^2$ 的两个端点分量。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（重复特征值上的平方根）。** 求 $X=\operatorname{diag}(4,4,1)$ 的所有实对称平方根，指出哪些根是半正定的。说明为什么在特征值 $4$ 的二维空间上不能只列与原坐标相同的对角根。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（有核的合同变换）。** 在 $\operatorname{Sym}_2(\mathbb R)$ 取 $X=\operatorname{diag}(2,0)$。求 $U_X$ 的像、核与它在平方锥上的像，并判断 $U_X(I_2)$ 是否为单位。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（何时共用一副标架）。** 给出实对称矩阵 $X,Y$ 可在同一个 Jordan 标架下表示为秩一投影的线性组合的充要条件，证明它等价于 $XY=YX$。取 $X=E_{11}$、$Y=E_{12}+E_{21}$，检验这个条件。

</div>
