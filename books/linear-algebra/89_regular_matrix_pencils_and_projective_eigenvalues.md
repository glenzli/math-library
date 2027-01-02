# 第八十九章　正则矩阵束的射影广义特征值与重数

第四十章研究正定度量下的广义特征方程 $Ax=\lambda Bx$。若 $B$ 不可逆，则不能化为 $B^{-1}Ax=\lambda x$。当某个线性组合 $A-cB$ 可逆时，仍可通过适当的参数变换化为普通特征值问题。本章定义矩阵束的正则性及射影特征值，并建立有限与无穷远特征值的重数公式。

## 89.1 矩阵束的正则条件

固定整数 $n\ge1$，令 $A,B\in\mathbb C^{n\times n}$。若原矩阵为实矩阵，可将标量域扩张至复数域，以研究全部复特征值。称参数矩阵
$$
L(\lambda)=A-\lambda B,\qquad \lambda\in\mathbb C,
$$
为矩阵束。定义行列式多项式
$$
d(\lambda)=\det(A-\lambda B).
$$
它的次数至多 $n$。若 $d$ 不恒为零，则称矩阵束正则；若 $d$ 恒为零，则称其为奇异矩阵束。正则性等价于存在某个复数 $c$ 使 $A-cB$ 可逆：由可逆性得 $d(c)\ne0$；反之，非零多项式只有有限个根，可取不为其根的 $c$。

正则性不要求 $A$ 或 $B$ 各自可逆。例如
$$
A=\begin{pmatrix}1&0\\0&0\end{pmatrix},\quad
B=\begin{pmatrix}0&0\\0&1\end{pmatrix}
$$
均不可逆，但 $d(\lambda)=-\lambda$ 不恒为零，故矩阵束正则。若改取 $B=\operatorname{diag}(2,0)$，则第二行始终为零，$d$ 恒为零。对这种奇异矩阵束，行列式恒为零，参数不再是孤立零点，无法按非零多项式的零点阶数定义代数重数；本章的特征值重数讨论只针对正则矩阵束。

## 89.2 射影特征值与无穷远点

为同时处理有限参数及无穷远参数，取一对不同时为零的数 $(\alpha,\beta)$，并将相差非零标量倍数的数对定义为同一射影点，记为 $[\alpha:\beta]$。若 $\beta\ne0$，该点对应普通复数 $\lambda=\alpha/\beta$；若 $\beta=0$，得到唯一的无穷远点 $[1:0]$。

定义齐次矩阵束与齐次行列式
$$
\beta A-\alpha B,\qquad
D(\alpha,\beta)=\det(\beta A-\alpha B).
\tag{89.1}
$$
当 $(\alpha,\beta)$ 同时乘以非零常数时，矩阵束值同乘该非零常数，奇异性不变，故可将 $D(\alpha,\beta)=0$ 定义为射影特征值条件。对于有限参数，它等价于
$$
d(\lambda)=0\quad\Longleftrightarrow\quad
Ax=\lambda Bx\text{ 对某 }x\ne0\text{ 成立}.
$$
在无穷远点，条件为 $\det B=0$，且对应特征向量是满足 $Bx=0$ 的非零向量；若 $B$ 可逆则无此特征值。

**命题 89.1（有限及无穷远的代数重数）。** 假设矩阵束正则，$d(\lambda)$ 的实际次数为 $r$（$0\le r\le n$）。则有限特征值按多项式零点代数重数计共有 $r$，无穷远特征值的代数重数为 $n-r$。若 $n=r$，就没有无穷远特征值。

**证明。** 由代数学基本定理可得有限零点的总重数。在无穷远点附近取局部坐标 $s=\beta/\alpha$，因为 $\alpha\ne0$，可用 $[1:s]$ 表示。无穷远特征值的代数重数定义为 $s=0$ 处的 $\det(sA-B)$ 的零点重数。若 $d(\lambda)=\sum_{j=0}^{r}d_j\lambda^j$ 且 $d_r\ne0$，当 $s\ne0$ 时，
$$
\det(sA-B)=s^n d(1/s)=\sum_{j=0}^{r}d_j s^{n-j}.
$$
两侧均为多项式，所以该等式也在 $s=0$ 成立。最低非零项的次数为 $n-r$，即无穷远重数。$\square$

由行列式对各列多线性可知 $d(\lambda)$ 的 $\lambda^n$ 项系数为 $(-1)^n\det B$。特别地，$B$ 可逆时该系数非零，故 $r=n$、无穷远重数为零；若 $B$ 奇异，则该系数为零，$r<n$；然而无穷远的代数重数不一定等于 $\dim\ker B$，后者为无穷远特征空间的维数。

## 89.3 可逆移位与倒数特征值变换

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

**证明。** 由假设 $c$ 不是有限特征值，因此 $\lambda-c\ne0$。作分解
$$
A-\lambda B=C\bigl(I-(\lambda-c)T\bigr).
\tag{89.3}
$$
左乘 $C^{-1}$，有限特征向量条件等价于 $Tx=(\lambda-c)^{-1}x$，故相应有限特征空间相同。在无穷远处，条件 $Bx=0$ 等价于 $Tx=0$，因为 $C$ 可逆。

设 $\mu_1,\ldots,\mu_n$ 是 $T$ 按代数重数列出的普通特征值。由复上三角化或特征多项式可得
$$
d(\lambda)=\det C\prod_{i=1}^n\bigl(1-(\lambda-c)\mu_i\bigr).
\tag{89.4}
$$
若 $\mu_i=0$，该因子为常数 $1$；若非零，它是具有一个有限单根的线性因子，其根为 $\lambda=c+1/\mu_i$。不同非零 $\mu_i$ 对应互异有限根，故代数重数相同。非零特征值的总重数等于 $d$ 的次数，剩下的零特征值重数正是命题 89.1 的无穷远重数。$\square$

## 89.4 具有不可逆第二系数矩阵的正则矩阵束实例

取
$$
A=\operatorname{diag}(2,1,3),\qquad
B=\operatorname{diag}(1,0,-1).
$$
$B$ 不可逆，但 $A$ 可逆，故可取 $c=0$。于是 $T=\operatorname{diag}(1/2,0,-1/3)$，由倒数变换得有限特征值 $2,-3$ 及无穷远特征值。代数重数分别都是一；对应特征向量可分别取 $e_1,e_3,e_2$。直接计算行列式 $d(\lambda)=(2-\lambda)(3+\lambda)$，也得到两个有限根与一个无穷远根。因此选取可逆线性组合无须计算 $B^{-1}$，并可同时确定有限与无穷远特征值。

## 习题

<div data-mb-exercise="ch89-ex01">

**89.1** 令 $A=\operatorname{diag}(1,2),B=\operatorname{diag}(1,0)$。计算矩阵束的行列式多项式，判断正则性，求有限与无穷远特征值的重数及对应特征空间。

</div>

<div data-mb-exercise="ch89-ex02">

**89.2** 令 $A=\begin{pmatrix}0&1\\0&0\end{pmatrix},B=I_2$。计算有限特征值的代数重数与特征空间，判断是否存在无穷远特征值，并比较有限特征值的代数重数与几何重数。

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
