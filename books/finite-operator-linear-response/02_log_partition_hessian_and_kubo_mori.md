# 第二章　配分函数的曲率与 Kubo–Mori 配对

第一章看到，非对角微扰的一阶配分函数变化可以为零，同一个微扰却能改变某个测量的平均值。现在把测量也当成一个独立的微扰方向：先沿一个方向改 Hamiltonian，再问另一个方向对应的平均值怎样变。两步合起来是对数配分函数的二阶变化。它要同时回答三个问题：两个方向能否对换，自己对自己的响应为何非负，哪些方向根本不会改变归一化后的状态。

整个能谱一起平移当然不会留下可见的响应。更有用的是反过来问：若已知密度矩阵的一阶变化，能恢复哪一种微扰？只要把整体平移这一自由度拿掉，这个问题有唯一答案；矩阵对数正是恢复答案的工具。

## 2.1 把测量和微扰放进同一个二阶导数

沿用第一章的 $\mathcal H_n$、矩阵指数和不归一化的迹。对 $A\in\mathcal H_n$ 定义
$$
F(A)=\log\operatorname{Tr}e^A,\qquad
\rho_A=\frac{e^A}{\operatorname{Tr}e^A},\qquad
\langle B\rangle_{\rho_A}=\operatorname{Tr}(\rho_A B).
$$
$A$ 是**放入指数的矩阵**；若物理模型中 $A=-\beta H$，微扰方向应同样转换到指数里。对任意自伴 $B$ 定义它在 $\rho_A$ 下的中心化量
$$
B^\circ=B-\langle B\rangle_{\rho_A}I.
$$
这个中心化使 $\operatorname{Tr}(\rho_A B^\circ)=0$，不要求 $\operatorname{Tr}B^\circ=0$。后者会在描述密度矩阵的变化时出现，不能把前后两种零迹条件混在一起。

对正定迹一的 $\rho$，定义
$$
\Omega_\rho(B)=\int_0^1\rho^{1-s}B\rho^s\,ds .
\tag{2.1}
$$
矩阵幂按谱定理定义；积分把不同位置的插入等权相加。写 $D\rho_A[B]$ 为沿 $B$ 的密度微分，写 $D^2F(A)[B,C]$ 为先看 $C$ 方向的一阶导数再沿 $B$ 求导。它就是第一章的静态系数，但现在把**微扰方向 $B$**与**测量方向 $C$**都写了出来。

**定理 2.1（对数配分函数的 Hessian）。** $F$ 在实向量空间 $\mathcal H_n$ 上二次连续可微。对任意 $B,C\in\mathcal H_n$，令 $\rho=\rho_A$，有
$$
DF(A)[B]=\langle B\rangle_\rho,\qquad
D\rho_A[B]=\Omega_\rho(B^\circ),\qquad
D^2F(A)[B,C]=\operatorname{Tr}\bigl(C^\circ\Omega_\rho(B^\circ)\bigr).
\tag{2.2}
$$
该 Hessian 是实对称双线性形式，并且
$$
0\le D^2F(A)[B,B]\le\operatorname{Tr}\bigl(\rho(B^\circ)^2\bigr).
\tag{2.3}
$$
左端取等当且仅当 $B$ 是标量矩阵；右端取等当且仅当 $B\rho=\rho B$。

**证明。** 第一章的矩阵指数方向导数随基点和方向连续：在有界的矩阵球上，指数级数由同一个可和的范数界控制；命题 1.2 的积分因此也连续。沿有限组实坐标的方向导数都是连续的，所以指数在 $\mathcal H_n$ 上连续可微。取迹、乘以正的配分函数的倒数、取对数，仍然是连续可微的运算。命题 1.6 直接给出 $DF(A)[B]=\langle B\rangle_\rho$。其梯度就是 $\rho_A$，已知连续可微，所以 $F$ 二次连续可微。

在命题 1.2 的积分里除以 $\operatorname{Tr}e^A$，得到 $\Omega_\rho(B)$，因为两段指数的归一化因子可以分别写为配分函数的 $1-s$ 次幂和 $s$ 次幂。又有 $\Omega_\rho(I)=\rho$，故命题 1.6 中归一化的修正项正好把 $B$ 换成 $B^\circ$。迹的循环性给出 $\operatorname{Tr}(\Omega_\rho(B^\circ))=\operatorname{Tr}(\rho B^\circ)=0$，所以取迹与 $C$ 配对时也可将 $C$ 换成 $C^\circ$。这给出式 (2.2)。

在 $\rho$ 的标准正交特征基中，记其特征值为 $p_1,\ldots,p_n>0$，定义正数的**对数平均**
$$
\ell(p,q)=\int_0^1 p^{1-s}q^s\,ds
=\begin{cases}
\dfrac{p-q}{\log p-\log q},&p\ne q,\\[5pt]
p,&p=q.
\end{cases}
\tag{2.4}
$$
它对称且为正。由式 (2.1)，$\Omega_\rho(B)_{ij}=\ell(p_i,p_j)b_{ij}$，于是
$$
D^2F(A)[B,C]=\sum_{i,j}\ell(p_i,p_j)\overline{c^\circ_{ij}}\,b^\circ_{ij}.
\tag{2.5}
$$
对角项是实数，非对角项成对共轭相加，故结果为实且对称。取 $C=B$，各项非负，且和为零当且仅当整个 $B^\circ$ 为零，也就是 $B$ 为标量矩阵。

由加权算术—几何平均不等式，$\ell(p,q)\le(p+q)/2$，当 $p\ne q$ 时严格（对 $0<s<1$ 逐点比较后积分）。而
$$
\operatorname{Tr}\bigl(\rho(B^\circ)^2\bigr)
=\sum_{i,j}\frac{p_i+p_j}{2}\,|b^\circ_{ij}|^2.
$$
因此右端等号要求 $p_i\ne p_j$ 的位置全为零，恰好等价于 $[B,\rho]=0$。若特征值重复，同一特征空间内的非对角元不影响这个等号条件。

从式 (2.5) 还可看出，$F$ 在去掉标量方向后严格凸。更具体地，若 $A_1-A_0$ 不是标量矩阵，线段 $A_0+t(A_1-A_0)$ 上的一元函数二阶导处处严格为正；若 $A_1-A_0=bI$，则 $F(A_0+tbI)=F(A_0)+tb$，状态沿线段保持不变。

## 2.2 从状态改变量倒推出指数微扰

设 $\mathcal H_n^0=\{U\in\mathcal H_n:\operatorname{Tr}U=0\}$。因为所有归一化状态迹均为一，任何微分 $U$ 都落在这里。反过来，对正定态 $\rho$，任一 $U\in\mathcal H_n^0$ 都是可行的一阶方向：$|t|$ 足够小时 $\rho+tU$ 仍正定且迹为一。问题只是，它由怎样的指数微扰造成？

**命题 2.2（矩阵对数给出逆微分）。** 对正定矩阵 $\rho$ 和自伴 $U$，令
$$
J_\rho(U)=D\log(\rho)[U]
=\int_0^\infty (\rho+sI)^{-1}U(\rho+sI)^{-1}\,ds .
\tag{2.6}
$$
$J_\rho$ 与 $\Omega_\rho$ 互为逆算子。若 $\rho=\rho_A$ 且 $U\in\mathcal H_n^0$，则 $B=J_\rho(U)$ 满足 $\langle B\rangle_\rho=0$、$D\rho_A[B]=U$。所有其他产生同一个 $U$ 的微扰恰为 $B+bI$，$b\in\mathbb R$。

**证明。** 标量恒等式
$$
\log x=\int_0^\infty\bigl((1+s)^{-1}-(x+s)^{-1}\bigr)\,ds,\qquad x>0
$$
可通过直接积分核对。将它用到 $\rho$ 的各特征值，再用两次逆矩阵的差恒等式，对足够小的自伴矩阵 $E$ 有
$$
\log(\rho+E)-\log\rho
=\int_0^\infty (\rho+sI)^{-1}E(\rho+E+sI)^{-1}\,ds.
$$
设 $\rho$ 的最小特征值为 $m>0$，当 $\|E\|\le m/2$ 时，$\rho+E$ 的最小特征值至少为 $m/2$。将上式减去式 (2.6) 对 $E$ 的线性项，再用逆矩阵的差公式，余项范数至多为
$$
\|E\|^2\int_0^\infty(m+s)^{-2}(m/2+s)^{-1}\,ds,
$$
积分有限。这证明了算子范数中的微分公式，而不只是固定方向上的差商。邻近基点的两段逆矩阵在每个 $s$ 处都连续，且乘积范数统一被 $(m/2+s)^{-2}$ 控制，因此式 (2.6) 的微分随正定基点连续。

在 $\rho$ 的特征基中，$J_\rho$ 的第 $(i,j)$ 个矩阵元因子是 $\int_0^\infty(p_i+s)^{-1}(p_j+s)^{-1}ds$。若 $p_i=p_j$，它是 $1/p_i$；否则由部分分式积分得到 $(\log p_i-\log p_j)/(p_i-p_j)$。两种情况都是 $1/\ell(p_i,p_j)$，故与 $\Omega_\rho$ 互为逆。最后，
$$
\operatorname{Tr}(\rho J_\rho(U))=\sum_i p_i\frac{u_{ii}}{p_i}
=\operatorname{Tr}U.
$$
于是迹零的 $U$ 对应一个 $\rho$-中心化的 $B=J_\rho(U)$。由式 (2.2) 得 $D\rho_A[B]=U$；任意另一解必须有相同的 $B^\circ$，因此只能相差一个标量矩阵。

## 2.3 一个同时含对角与非对角效应的例子

**例题 2.3。** 取 $A=\operatorname{diag}(\log2,0)$ 和 $B=\begin{pmatrix}1&1\\1&0\end{pmatrix}$。求 $\rho_A$、$D\rho_A[B]$、$D^2F(A)[B,B]$，并比较它与 $\operatorname{Tr}(\rho_A(B^\circ)^2)$。

**解。** $\rho_A=\operatorname{diag}(2/3,1/3)$，$\langle B\rangle_{\rho_A}=2/3$，所以
$$
B^\circ=\begin{pmatrix}1/3&1\\1&-2/3\end{pmatrix},\qquad
D\rho_A[B]=\begin{pmatrix}
2/9 & 1/(3\log 2)\\
1/(3\log 2) & -2/9
\end{pmatrix}.
$$
这是按式 (2.4) 逐元素相乘，两个非对角元用相同的对数平均。用式 (2.5)，对角部分贡献 $2/9$，非对角的两个位置共贡献 $2/(3\log2)$，故 Hessian 为 $2/9+2/(3\log2)$。通常的方差改用算术平均，对角贡献仍为 $2/9$，非对角贡献为 $1$，总计 $11/9$。这里 $B$ 不与 $\rho_A$ 交换，所以式 (2.3) 是严格不等式。

若只给出上述 $D\rho_A[B]$ 而不告诉原微扰，那么用命题 2.2 对每个位置除以相应的对数平均，正好恢复 $B^\circ$。没有任何一阶状态读数能恢复被归一化消掉的标量部分。这个配对与矩阵对数的联系可参见 [Petz 的原论文](https://doi.org/10.1063/1.530611)；本章只用有限维正定矩阵，不处理无界算子或时间演化。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1（均匀状态）。** 若 $A=aI$，用 $B-\operatorname{Tr}(B)I/n$ 写出 $D\rho_A[B]$ 与 Hessian。对任意 $U\in\mathcal H_n^0$，把对应的中心化微扰直接写出来。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2（有重特征值时的非对角元）。** 令 $\rho=\operatorname{diag}(1/2,1/4,1/4)$、$A=\log\rho$。令 $B$ 的对角元为 $(1,-1,0)$，并取 $b_{12}=b_{21}=b_{23}=b_{32}=1$，其余非对角元为零。算 $D^2F(A)[B,B]$ 与 $\operatorname{Tr}(\rho(B^\circ)^2)$。删去第 $1,2$ 之间的两个非对角元后，两者是否相等？

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3（两种中心化）。** 设 $\rho=\operatorname{diag}(2/3,1/3)$、$A=\log\rho$，给定
$$
U=\begin{pmatrix}1&\mathrm i\\-\mathrm i&-1\end{pmatrix}.
$$
求产生微分 $D\rho_A[B]=U$ 的 $\rho$-中心化 $B$，再求产生同一微分的普通迹零微扰。说明它们为何不需要相等。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4（有界区域上的定量凸性）。** 设 $A,B\in\mathcal H_n$、$\operatorname{Tr}B=0$，且 $\|A\|,\|A+B\|\le R$，这里 $\|\cdot\|$ 是算子范数。证明
$$
F(A+B)-F(A)-DF(A)[B]
\ge\frac{e^{-2R}}{2n}\|B\|_{\mathrm{HS}}^2,
$$
其中 $\|B\|_{\mathrm{HS}}^2=\operatorname{Tr}(B^2)$。提示：先证明沿线段上的 Gibbs 态的最小特征值不小于 $e^{-2R}/n$。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5（两个方向的交叉响应）。** 用式 (2.5) 证明
$$
|D^2F(A)[B,C]|^2\le D^2F(A)[B,B]\,D^2F(A)[C,C],
$$
并给出等号条件。在二能级对角的 $\rho_A$ 中，分别取 $B=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ 和 $C=\begin{pmatrix}0&\mathrm i\\-\mathrm i&0\end{pmatrix}$，核对二者各自有正的自响应，但交叉响应为零。

</div>
