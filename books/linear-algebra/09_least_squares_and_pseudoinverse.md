# 第九章　最小二乘与广义逆

在三个等间隔的时刻做读数。以中间时刻为零，三个时刻记作 $-1,0,1$，读数依次是 $1,2,2$。我们想用一条直线 $c+dt$ 描述读数随时间的变化。若直线穿过首尾两点，中间的预测值就应是两端读数的平均 $3/2$，并不是记录的 $2$。若改用前两点来定直线，最后一点的预测值又变成了 $3$。挑哪两点，答案就跟着变，而且总有一条记录没参与计算。

不妨保留全部读数，把每个预测误差平方后相加，再问哪条直线能使这个和最小。这样一来，直线不必穿过任何一个记录点，但每个点都参与了比较。这个办法还带来两个问题：最小值一定能取到吗？如果不同的参数能给出同样好的预测，有没有一种明确的办法从中选出一组？

## 9.1 在列空间里找最近点

在线性模型 $Ax$ 中，$x$ 是参数向量，$Ax$ 是预测向量，$b$ 是记录向量。即使 $Ax=b$ 无解，仍然可以比较每个 $Ax$ 与 $b$ 的距离。

**定义 9.1（最小二乘解）。** 设 $m,n$ 为正整数，$A\in\mathbb R^{m\times n}$，$b\in\mathbb R^m$。若 $x_0\in\mathbb R^n$ 满足
$$
\|Ax_0-b\|_2\le \|Ax-b\|_2
\qquad \text{对所有 }x\in\mathbb R^n,
$$
就称 $x_0$ 是 $Ax=b$ 的一个最小二乘解。称 $Ax_0$ 为拟合向量，$b-Ax_0$ 为残差。这里 $\|\cdot\|_2$ 是欧氏范数；最小化距离与最小化距离的平方给出同一解集，因为平方在非负数上严格递增。

直接在参数空间里找 $x$，会把两件事混在一起：先决定哪组预测最好，再决定用哪组参数来实现它。第一件事只涉及列空间 $S=\operatorname{im}A=\{Ax:x\in\mathbb R^n\}$，因为所有能实现的预测恰好都在这里。

**命题 9.2（最近点与全部最小二乘解）。** 对任意正整数 $m,n$、$A\in\mathbb R^{m\times n}$ 和 $b\in\mathbb R^m$，令 $p=P_Sb$ 为 $b$ 在列空间 $S=\operatorname{im}A$ 上的正交投影。最小二乘解集非空，恰为 $\{x\in\mathbb R^n:Ax=p\}$，最小残差范数为 $\|b-p\|_2$。若 $Ax_0=p$，则全部解为
$$
x_0+\ker A=\{x_0+h:h\in\mathbb R^n,\ Ah=0\}.
$$

**证明。** 前文“内积与正交分解”中的子空间正交分解适用于欧氏空间 $\mathbb R^m$ 的任意线性子空间 $S$：每个 $b\in\mathbb R^m$ 都唯一地写成 $b=p+q$，其中 $p\in S$，$q\in S^\perp$。因此对任意 $x\in\mathbb R^n$，$Ax-p$ 在 $S$ 中，与 $q$ 正交。展开平方，交叉项为零，得到
$$
\|Ax-b\|_2^2
=\|(Ax-p)-q\|_2^2
=\|Ax-p\|_2^2+\|q\|_2^2.
$$
右边至少是 $\|q\|_2^2$，且恰在 $Ax=p$ 时取到这个值。由于 $p\in\operatorname{im}A$，确实有某个 $x_0$ 使 $Ax_0=p$。最后，$Ax=p=Ax_0$ 等价于 $A(x-x_0)=0$，给出了所述解集。

这个分解发生在数据空间 $\mathbb R^m$ 中。调整参数只能改变 $Ax-p$，不能抵消垂直于整个列空间的 $q$。所以最好的拟合向量总是唯一的，参数却未必唯一。当 $b\in S$ 时，$q=0$，最小二乘解集就是原方程的解集。

## 9.2 把垂直条件写成法方程

求拟合时，不一定要先为列空间找一组正交基。只要残差垂直于 $A$ 的每一列，它就垂直于这些列的任何线性组合。列之间即使有线性关系，这个检验也仍然有效。

**命题 9.3（法方程）。** 设 $m,n$ 为正整数，$A\in\mathbb R^{m\times n}$，$b\in\mathbb R^m$。对任意 $x\in\mathbb R^n$，以下三条等价：

1. $x$ 是 $Ax=b$ 的最小二乘解；
2. $b-Ax\in(\operatorname{im}A)^\perp$；
3. $A^\mathsf{T}Ax=A^\mathsf{T}b$。

第三条中的方程称为**法方程**。它总有解，且 $\ker(A^\mathsf{T}A)=\ker A$。

**证明。** 因为 $Ax\in\operatorname{im}A$，条件 2 恰好说明 $b=Ax+(b-Ax)$ 是关于列空间的正交分解。由正交分解的唯一性，条件 2 等价于 $Ax=P_{\operatorname{im}A}b$，再由命题 9.2 得到它与条件 1 等价。

设 $a_j$ 是 $A$ 的第 $j$ 列。对任意 $y\in\mathbb R^m$，$A^\mathsf{T}y$ 的第 $j$ 项是 $a_j^\mathsf{T}y$。这些项全为零，当且仅当 $y$ 垂直于列空间。取 $y=b-Ax$，就得到条件 2 与条件 3 的等价性。命题 9.2 已保证最小二乘解存在，因此法方程也有解。最后，若 $A^\mathsf{T}Ah=0$，则
$$
0=h^\mathsf{T}A^\mathsf{T}Ah=\|Ah\|_2^2,
$$
所以 $Ah=0$。反过来，$Ah=0$ 直接推出 $A^\mathsf{T}Ah=0$。

由前文“行列式与可逆性”中的方阵判据，$A^\mathsf{T}A$ 可逆当且仅当它的零空间为 $\{0\}$，也就是 $A$ 的列线性无关。只有在这个条件下，才能用 $(A^\mathsf{T}A)^{-1}A^\mathsf{T}b$ 求解。不能求逆不等于没有解；它意味着法方程不能在相差一个零空间向量的参数之间作出选择。

**例 9.4（三次读数拟合一条直线）。** 对章首的读数，取
$$
A=\begin{pmatrix}1&-1\\1&0\\1&1\end{pmatrix},
\qquad b=\begin{pmatrix}1\\2\\2\end{pmatrix},
\qquad x=\begin{pmatrix}c\\d\end{pmatrix}.
$$
两列的内积为零，平方长度分别为 $3$ 和 $2$。由命题 9.3，只需求解
$$
\begin{pmatrix}3&0\\0&2\end{pmatrix}
\begin{pmatrix}c\\d\end{pmatrix}
=\begin{pmatrix}5\\1\end{pmatrix}.
$$
唯一解是 $c=5/3,\ d=1/2$。代回得到拟合向量和残差：
$$
Ax=\begin{pmatrix}7/6\\5/3\\13/6\end{pmatrix},
\qquad b-Ax=\frac16\begin{pmatrix}-1\\2\\-1\end{pmatrix}.
$$
残差和两列的内积都为零，也就验证了法方程。最小误差平方和为 $1/6$，比只用首尾两点定直线所得的 $1/4$ 更小。这条最好的直线没有穿过任何一个记录点。

## 9.3 用非零奇异值选出最短的参数

现在有两个先后不同的要求：先使残差的范数最小，再从达到这个最小值的参数中选出范数最小的一组。沿 $\ker A$ 改变参数，不会影响第一个要求，却会影响第二个。实矩阵的奇异值分解正好能把这些方向分开。

前文“奇异值分解与伸缩方向”中的实矩阵 SVD 适用于任意 $A\in\mathbb R^{m\times n}$，不要求方阵或满秩。设 $r=\operatorname{rank}A$。可以分别取 $\mathbb R^m$ 和 $\mathbb R^n$ 的正交归一基 $u_1,\ldots,u_m$ 和 $v_1,\ldots,v_n$，使
$$
A=\sum_{i=1}^r \sigma_i u_i v_i^\mathsf{T},
\qquad \sigma_i>0\quad(1\le i\le r).
$$
这里列出的只有非零奇异值。沿 $v_i$ 的单位输入在 $i\le r$ 时变成 $\sigma_i u_i$，在 $i>r$ 时变成零。

**定义 9.5（广义逆）。** 对任意正整数 $m,n$ 和 $A\in\mathbb R^{m\times n}$，取上述形式的一个实 SVD。称
$$
A^+=\sum_{i=1}^r \frac{1}{\sigma_i}v_i u_i^\mathsf{T}
\in\mathbb R^{n\times m}
$$
为 $A$ 的 Moore–Penrose 广义逆，也称伪逆。当 $r=0$ 时，空和是 $n\times m$ 的零矩阵。定义不依赖于所取的 SVD，这由下面的定理证明。

**定理 9.6（最小范数解与投影公式）。** 设 $m,n$ 为正整数，$A\in\mathbb R^{m\times n}$，$b\in\mathbb R^m$。在 $Ax=b$ 的全部最小二乘解中，欧氏范数最小的解唯一，且为 $x_*=A^+b$。在定义 9.5 的记号下，
$$
\begin{aligned}
AA^+&=\sum_{i=1}^r u_i u_i^\mathsf{T}=P_{\operatorname{im}A},\\
A^+A&=\sum_{i=1}^r v_i v_i^\mathsf{T}=P_{(\ker A)^\perp}.
\end{aligned}
$$
因此，拟合向量为 $AA^+b$，残差为 $(I_m-AA^+)b$；全部最小二乘解为
$$
\{\,A^+b+(I_n-A^+A)z:z\in\mathbb R^n\,\}.
$$
其中 $I_m,I_n$ 是相应尺寸的恒等矩阵。不同的实 SVD 给出同一个 $A^+$。

**证明。** 在两组正交归一基下写 $x=\sum_{i=1}^n \xi_i v_i$，$b=\sum_{i=1}^m\beta_i u_i$。从 SVD 得到
$$
Ax=\sum_{i=1}^r \sigma_i\xi_i u_i.
$$
因此列空间由 $u_1,\ldots,u_r$ 张成：上式给出一个包含关系，而 $u_i=Av_i/\sigma_i$ 给出另一个。于是 $\sum_{i=1}^r\beta_i u_i$ 在列空间里，且 $b$ 减去它后垂直于列空间，所以它就是 $P_{\operatorname{im}A}b$。由命题 9.2，$x$ 是最小二乘解，当且仅当 $\xi_i=\beta_i/\sigma_i$ 对所有 $1\le i\le r$ 成立，其余坐标任意。

对这些解，正交归一性给出
$$
\|x\|_2^2=\sum_{i=1}^r\frac{\beta_i^2}{\sigma_i^2}
+\sum_{i=r+1}^n \xi_i^2.
$$
第一项已经固定。第二项恰在所有自由坐标都为零时最小，因而唯一的最短解是 $\sum_{i=1}^r(\beta_i/\sigma_i)v_i=A^+b$。

将 $A$ 和 $A^+$ 的展开式相乘。不同下标的内积为零，相同下标的内积为一，留下的每一项中 $\sigma_i$ 与 $1/\sigma_i$ 相消。这就得到两条投影公式中的求和式。第一条保留 $u_1,\ldots,u_r$ 方向的分量。又由 $Ax$ 的展开式，$Ax=0$ 恰在前 $r$ 个右侧坐标全为零时成立，所以第二条保留的正是 $(\ker A)^\perp$ 中的分量。于是 $I_n-A^+A$ 的像空间是 $\ker A$，全部解的公式由命题 9.2 得到。最后，对每个 $b$，$A^+b$ 都由最小范数解的唯一性确定，所以无论选取哪一个 SVD，得到的矩阵都相同。

两个投影作用在不同的空间里。$AA^+$ 去掉数据中无法拟合的分量；$A^+A$ 去掉参数中不影响拟合的分量。特别地，如果已经求出某个最小二乘解 $x_0$，把它投到 $(\ker A)^\perp$ 就得到 $x_*$，因为由命题 9.2，$x_0-x_*\in\ker A$。若 $A$ 是可逆方阵，两个投影都是恒等矩阵，$A^+$ 就是通常的 $A^{-1}$。

## 9.4 方阵、欠定与零秩

**例 9.7（一个不可逆的 $2\times2$ 矩阵）。** 设
$$
A=\begin{pmatrix}1&1\\2&2\end{pmatrix},
\qquad b=\begin{pmatrix}3\\1\end{pmatrix}.
$$
$A$ 的两列都沿 $(1,2)^\mathsf{T}$，所以 $Ax=b$ 无解。把 $A$ 写成列向量 $(1,2)^\mathsf{T}$ 与行向量 $(1,1)$ 的乘积，再将两者归一化，得到一组只有一个非零奇异值的奇异值分解：
$$
u_1=\frac1{\sqrt5}\begin{pmatrix}1\\2\end{pmatrix},
\qquad v_1=\frac1{\sqrt2}\begin{pmatrix}1\\1\end{pmatrix},
\qquad \sigma_1=\sqrt{10}.
$$
由定义 9.5 和定理 9.6，
$$
A^+=\frac1{10}\begin{pmatrix}1&2\\1&2\end{pmatrix},
\qquad
AA^+=\frac15\begin{pmatrix}1&2\\2&4\end{pmatrix},
\qquad
A^+A=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$
所以 $x_*=(1/2,1/2)^\mathsf{T}$，拟合向量为 $(1,2)^\mathsf{T}$，残差是 $(2,-1)^\mathsf{T}$，最小残差范数为 $\sqrt5$。计算法方程也能核对拟合结果：两行都化为 $5(x_1+x_2)=5$，故全部解满足 $x_1+x_2=1$。把自由变量 $x_2$ 直接置零会得到一个最小二乘解 $(1,0)^\mathsf{T}$，但它的范数是 $1$，大于 $x_*$ 的范数 $1/\sqrt2$。可见，消元时方便的取法不一定给出最短的参数。

当 $m<n$ 时，方程组是欠定的。由于 $r\le m<n$，右奇异向量中至少有一个方向落在 $\ker A$ 内。由命题 9.2，无论给定什么 $b$，最小二乘解都不唯一，但定理 9.6 仍给出唯一的最小范数解。能否精确拟合则是另一回事：只有 $r=m$ 时，列空间才是整个 $\mathbb R^m$，因而每个 $b$ 都能精确拟合；若 $r<m$，落在列空间外的 $b$ 就只能近似拟合。

**例 9.8（欠定但能精确拟合）。** 取 $A=\begin{pmatrix}1&2\end{pmatrix}$，$b=(5)\in\mathbb R^1$。取 $u_1=(1)$，$v_1=(1,2)^\mathsf{T}/\sqrt5$，则 $A=\sqrt5\,u_1v_1^\mathsf{T}$。由定义 9.5，$A^+=(1,2)^\mathsf{T}/5$，所以最短解为 $(1,2)^\mathsf{T}$。直接解 $x_1+2x_2=5$，也可把所有解写成 $(1,2)^\mathsf{T}+t(-2,1)^\mathsf{T}$，其中 $t\in\mathbb R$。两项正交，故加上任何非零的自由项都会增大范数，却不会改变预测值 $5$。

零秩是所有参数方向都不起作用的情形。若 $r=0$，则 $A=0$，任意 $x$ 的拟合向量都是零，残差都是 $b$。因此每个 $x\in\mathbb R^n$ 都是最小二乘解，最小残差范数为 $\|b\|_2$，而只有 $x=0$ 的参数范数最小。此时 $A^+$ 和两个投影都是相应尺寸的零矩阵，公式无需对任何零奇异值取倒数。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 设
$$
A=\begin{pmatrix}1&0\\1&1\\0&1\end{pmatrix},
\qquad b=\begin{pmatrix}1\\2\\0\end{pmatrix}.
$$
用法方程求全部最小二乘解和最小残差范数，并检验所得残差是否垂直于 $A$ 的每一列。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 设
$$
A=\begin{pmatrix}1&-1&2\\0&0&0\end{pmatrix},
\qquad b=\begin{pmatrix}3\\-1\end{pmatrix}.
$$
找出 $A$ 的非零奇异值及对应的一对左右奇异向量，求 $A^+$、全部最小二乘解、其中的最小范数解，以及最小残差范数。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 设 $m,n$ 为正整数，$A\in\mathbb R^{m\times n}$，固定 $b\in\mathbb R^m$。证明：零向量是最小二乘解当且仅当 $b\in(\operatorname{im}A)^\perp$，此时解集恰为 $\ker A$。进一步证明：即使只对这个固定的 $b$，若每个 $x\in\mathbb R^n$ 都是最小二乘解，也必有 $A=0$；反过来也成立。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 设 $1\le m\le n$，$A\in\mathbb R^{m\times n}$ 且 $\operatorname{rank}A=m$。证明 $AA^\mathsf{T}$ 可逆，并证明
$$
A^+=A^\mathsf{T}(AA^\mathsf{T})^{-1}.
$$
提示：先检查右边乘以任意 $b\in\mathbb R^m$ 是否给出精确解，再检查这个解与 $\ker A$ 的位置关系。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 给定正整数 $m,n$ 和 $A\in\mathbb R^{m\times n}$。证明：矩阵 $G\in\mathbb R^{n\times m}$ 对每个 $b\in\mathbb R^m$ 都能给出一个最小二乘解 $Gb$，当且仅当存在 $H\in\mathbb R^{n\times m}$ 使
$$
G=A^++(I_n-A^+A)H.
$$
举出一个 $G\ne A^+$ 的例子，并找一个 $b$ 使 $Gb$ 虽是最小二乘解，却不是最小范数解。

</div>
