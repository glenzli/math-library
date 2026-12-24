# 第八十九章　正则矩阵束与射影广义特征值

第四十章在正定度量下研究了广义特征方程 $Ax=\lambda Bx$。若 $B$ 不可逆，就不再能把方程简单写成 $B^{-1}Ax=\lambda x$。然而这不意味着广义特征问题本身一定失效：例如只要某个线性组合 $A-cB$ 可逆，就仍然能借助一个普通矩阵研究整个问题。本章把普通的有限特征值与额外的射影无穷远特征值放在同一框架下，明确区分矩阵束的正则性和单个矩阵的可逆性。

## 89.1 矩阵束的正则条件

固定整数 $n\ge1$，令 $A,B\in\mathbb C^{n\times n}$。若原矩阵为实矩阵，也可以复化到这里讨论全部（包括非实）特征值。称参数矩阵
$$
L(\lambda)=A-\lambda B,\qquad \lambda\in\mathbb C,
$$
为矩阵束。记其行列式多项式
$$
d(\lambda)=\det(A-\lambda B).
$$
它的次数至多 $n$。若 $d$ 不恒为零，则称矩阵束正则；若 $d$ 恒为零，则称其为奇异矩阵束。正则性等价于存在某个复数 $c$ 使 $A-cB$ 可逆：一方面可逆意味着 $d(c)\ne0$；另一方面非零多项式只有有限个根，可避开这些根取 $c$。

请注意，正则性不要求 $A$ 或 $B$ 各自可逆。例如
$$
A=\begin{pmatrix}1&0\\0&0\end{pmatrix},\quad
B=\begin{pmatrix}0&0\\0&1\end{pmatrix}
$$
都不可逆，但 $d(\lambda)=-\lambda$ 不恒为零，故矩阵束正则。若换为 $B=\operatorname{diag}(2,0)$，则第二行始终为零，$d$ 恒为零。对这种奇异矩阵束，不能将每一个复数都当成一个具有通常代数重数的孤立特征值；本章的特征值重数讨论只针对正则矩阵束。

## 89.2 射影参数与无穷远

为了同时容纳有限和无穷远参数，引入一对不同时为零的数 $(\alpha,\beta)$，并把成比例的非零数对识别为同一个点，记为 $[\alpha:\beta]$。若 $\beta\ne0$，该点对应普通复数 $\lambda=\alpha/\beta$；若 $\beta=0$，所有这样的点等价于唯一的无穷远点 $[1:0]$。

定义齐次矩阵束与齐次行列式
$$
\beta A-\alpha B,\qquad
D(\alpha,\beta)=\det(\beta A-\alpha B).
\tag{89.1}
$$
当 $(\alpha,\beta)$ 同时乘以非零常数时，该矩阵只乘以同一个非零常数，奇异性不变，故可以把 $D(\alpha,\beta)=0$ 作为射影特征值条件。有限参数中，它等价于
$$
d(\lambda)=0\quad\Longleftrightarrow\quad
Ax=\lambda Bx\text{ 对某 }x\ne0\text{ 成立}.
$$
在无穷远点，条件就是 $\det B=0$，且对应特征向量满足 $Bx=0$。

**命题 89.1。** 假设矩阵束正则，$d(\lambda)$ 的实际次数为 $r$（$0\le r\le n$）。则有限特征值按多项式根的代数重数总共为 $r$，无穷远特征值的代数重数为 $n-r$。如果 $n=r$，就没有无穷远特征值。

**证明。** 有限部分的重数总和由复多项式基本定理给出。在无穷远附近改用坐标 $s=\beta/\alpha$，因为 $\alpha\ne0$，可用 $[1:s]$ 表示。那么无穷远的代数重数定义为 $s=0$ 处的 $\det(sA-B)$ 的零点重数。若 $d(\lambda)=\sum_{j=0}^{r}d_j\lambda^j$ 且 $d_r\ne0$，当 $s\ne0$ 时，
$$
\det(sA-B)=s^n d(1/s)=\sum_{j=0}^{r}d_j s^{n-j}.
$$
两侧均为多项式，所以该等式也在 $s=0$ 成立。最低非零幂次为 $n-r$，即无穷远重数。$\square$

尤其 $B$ 可逆时，最高次系数为 $(-1)^n\det B\ne0$，故 $r=n$、无穷远重数为零。若 $B$ 奇异，$r<n$；然而无穷远的代数重数不一定等于 $\dim\ker B$，后者是普通特征向量空间的维数。

## 89.3 选择一个可逆组合还原普通特征值

**定理 89.2（移位与倒数变换）。** 对正则矩阵束，选取 $c\in\mathbb C$ 使 $C=A-cB$ 可逆，定义
$$
T=C^{-1}B.
$$
则有限特征值 $\lambda$ 对应 $T$ 的非零特征值 $\mu$，关系为
$$
\mu=\frac1{\lambda-c},\qquad \lambda=c+\frac1\mu.
\tag{89.2}
$$
二者的特征空间相同，代数重数相同。无穷远特征值对应 $T$ 的零特征值，代数重数也相同。

**证明。** 首先 $c$ 不是有限特征值，因此 $\lambda-c\ne0$。有因式分解
$$
A-\lambda B=C\bigl(I-(\lambda-c)T\bigr).
\tag{89.3}
$$
左乘 $C^{-1}$，有限特征向量条件等价于 $Tx=(\lambda-c)^{-1}x$，故有限特征空间一致。在无穷远处，$Bx=0$ 等价于 $Tx=0$，由于 $C$ 可逆。

设 $\mu_1,\ldots,\mu_n$ 是 $T$ 按代数重数列出的普通特征值。用复上三角化或特征多项式可得
$$
d(\lambda)=\det C\prod_{i=1}^n\bigl(1-(\lambda-c)\mu_i\bigr).
\tag{89.4}
$$
若 $\mu_i=0$，该因子为常数 $1$；若非零，它恰贡献一个有限一次根 $\lambda=c+1/\mu_i$。不同非零 $\mu_i$ 给不同有限根，所以重复次数一致。非零特征值的总重数等于 $d$ 的次数，剩下的零特征值重数正是命题 89.1 的无穷远重数。$\square$

## 89.4 奇异的两个矩阵仍可具有完整射影谱

取
$$
A=\operatorname{diag}(2,1,3),\qquad
B=\operatorname{diag}(1,0,-1).
$$
$B$ 不可逆，但 $A$ 可逆，故可取 $c=0$。于是 $T=\operatorname{diag}(1/2,0,-1/3)$，其特征值分别对应有限值 $2,-3$ 和无穷远。代数重数分别都是一；对应特征向量可分别取 $e_1,e_3,e_2$。直接算行列式 $d(\lambda)=(2-\lambda)(3+\lambda)$，也得到两个有限根与一个无穷远根。这展示了选取可逆线性组合如何避免直接求 $B^{-1}$，又不会漏掉无穷远的部分。

## 习题

<div data-mb-exercise="ch89-ex01">

**89.1** 令 $A=\operatorname{diag}(1,2),B=\operatorname{diag}(1,0)$。计算矩阵束的行列式多项式，判断正则性，求有限与无穷远特征值的重数及对应特征空间。

</div>

<div data-mb-exercise="ch89-ex02">

**89.2** 令 $A=\begin{pmatrix}0&1\\0&0\end{pmatrix},B=I_2$。计算有限特征值的代数重数与特征空间，判断是否存在无穷远特征值，并比较两种维数。

</div>

<div data-mb-exercise="ch89-ex03">

**89.3** 令 $A=\operatorname{diag}(1,0),B=\operatorname{diag}(0,1)$。说明尽管二者都奇异，矩阵束仍正则，求其全部射影特征值及重数。

</div>

<div data-mb-exercise="ch89-ex04">

**89.4** 令 $A=\operatorname{diag}(1,0),B=\operatorname{diag}(2,0)$。判断是否为正则矩阵束，说明为何不能使用命题 89.1 计数代数重数。

</div>

<div data-mb-exercise="ch89-ex05">

**89.5** 令 $A=\operatorname{diag}(2,1,3),B=\operatorname{diag}(1,0,-1)$。取 $c=0$，计算 $T$ 并根据定理 89.2 求出全部射影特征值，再由直接行列式核对代数重数。

</div>
