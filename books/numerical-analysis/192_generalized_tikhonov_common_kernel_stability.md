# 第一百九十二章 一般二次惩罚 Tikhonov 的共同核、稳定性与偏差

普通 Tikhonov 惩罚的是向量本身的 Euclidean 范数，但在离散平滑、图结构或微分方程反问题里，可能更关心差分、粗糙度或残差的某些方向。这会使惩罚算子本身带有零空间，原矩形矩阵与惩罚矩阵各自都可能不满秩。需要精确区分共同零空间是否为零，才能得到唯一性、稳定性及选择特定解的机制。

## 192.1 共同核决定严格唯一性

设 $A\in\mathbb R^{m\times n}$、$L\in\mathbb R^{p\times n}$ 为线性矩阵，$b\in\mathbb R^m$，给定 $\lambda>0$，一般二次正则化问题为

$$
J_\lambda(x)=\tfrac12\|Ax-b\|_2^2+\tfrac{\lambda^2}2\|Lx\|_2^2 .
$$

把两部分堆叠成 $\mathcal A_\lambda x-(b^T,0)^T$，其中

$$
\mathcal A_\lambda=\begin{pmatrix}A\\\lambda L\end{pmatrix},
\qquad G_\lambda=\mathcal A_\lambda^T\mathcal A_\lambda=A^TA+\lambda^2L^TL .
$$

目标有最小点，因为有限维最小二乘总可以把右端正交投影到矩阵的闭像空间，再选择相应原变量。它的 Hessian $G_\lambda$ 半正定，且 $x^TG_\lambda x=\|Ax\|_2^2+\lambda^2\|Lx\|_2^2$。所以 $\ker G_\lambda=\ker A\cap\ker L$。如果共同核为 $\{0\}$，$G_\lambda$ 正定，极小点唯一，满足 $G_\lambda x_\lambda=A^Tb$。如果共同核非零，沿任意非零共同核方向移动时，两项范数完全不变，因此原极小点不唯一（任意两个极小点之差恰属于共同核）；可以另外限制到共同核的正交补来唯一选取最小范数的极小点。本章后续假定共同核为0。

若已认证堆叠矩阵 $\mathcal A_1$ 的最小奇异值平方下界 $\mu_1>0$，则

$$
x^TG_\lambda x\ge\min(1,\lambda^2)x^TG_1 x
\ge\min(1,\lambda^2)\mu_1\|x\|_2^2.
$$

故可用 $\mu_\lambda=\min(1,\lambda^2)\mu_1$ 作为统一正特征值下界，也可直接计算更紧的下界。对任意数值候选 $x$，令梯度残差 $r=G_\lambda x-A^Tb$，则

$$
\|x-x_\lambda\|_2\le\|r\|_2/\mu_\lambda.
$$

这里没有要求 $L$ 可逆；正确的逆性条件来自堆叠后的共同核，而非给 $L^TL$ 本身添加一个未经证实的正特征值下界。

## 192.2 哪个范数里的噪声放大仍有限

对噪声扰动 $h$、$\|h\|_2\le\delta$，记 $w=x_\lambda(b+h)-x_\lambda(b)$，有 $G_\lambda w=A^Th$。取与 $w$ 的内积，

$$
\|Aw\|_2^2+\lambda^2\|Lw\|_2^2=\langle h,Aw\rangle\le\delta\|Aw\|_2 .
$$

这一个能量恒等式就足以给出不同的稳定量。设 $a=\|Aw\|_2$，则 $a^2\le\delta a$，所以 $a\le\delta$；另一方面 $\lambda^2\|Lw\|_2^2\le\delta a-a^2\le\delta^2/4$（将平方配齐）。又总能量至多 $\delta a\le\delta^2$，由 $\mu_\lambda$ 得到

$$
\|Aw\|_2\le\delta,\qquad
\|Lw\|_2\le\frac{\delta}{2\lambda},\qquad
\|w\|_2\le\frac{\delta}{\sqrt{\mu_\lambda}} .
$$

因此普通 Tikhonov 的 $1/(2\lambda)$ 噪声因子在一般惩罚中自然对应惩罚范数 $\|Lw\|_2$，而非自动成为原变量 Euclidean 范数的稳定常数。对矩阵 $L$ 有核的情形，惩罚范数甚至不能单独识别核中的扰动，所以后面的 Euclidean 证书仍需要共同核与正谱下界。若 $L=I$，就恢复第190章的原变量噪声界。

## 192.3 参数趋零时选择最小惩罚的精确解

假设精确数据 $b\in\operatorname{ran}A$，仍假设共同核为0。在非空仿射集合 $\{x:Ax=b\}$ 中，选惩罚最小的向量

$$
x^L=\arg\min_{Ax=b}\|Lx\|_2^2 .
$$

此向量存在且唯一：固定一个可行点 $x_0$，将所有点写成 $x_0+z,z\in\ker A$。有限维最小二乘保证极小点存在，而 $L$ 限制在 $\ker A$ 上为单射（共同核为0），所以平方范数在该仿射空间上严格凸，唯一极小点成立。它不必等于普通最小 Euclidean 范数的解。

**命题（广义 Tikhonov 的零参数选择）。** 在上述假设下，当 $\lambda\downarrow0$，完整正则化解 $x_\lambda(b)$ 收敛到 $x^L$。

**证明。** 将可行的 $x^L$ 与极小点比较：

$$
\|Ax_\lambda-b\|_2^2+\lambda^2\|Lx_\lambda\|_2^2
\le\lambda^2\|Lx^L\|_2^2.
$$

因此 $\|Ax_\lambda-b\|_2\le\lambda\|Lx^L\|_2$、$\|Lx_\lambda\|_2\le\|Lx^L\|_2$。对 $0<\lambda\le1$，两者共同给 $\|Ax_\lambda\|_2$ 与 $\|Lx_\lambda\|_2$ 的统一上界，由堆叠矩阵 $\mathcal A_1$ 的正特征值下界可知 $x_\lambda$ 有界。任意 $\lambda_j\to0$ 的序列都可取收敛子列；由连续性，其聚点满足 $Ax=b,\|Lx\|_2\le\|Lx^L\|_2$，故聚点就是唯一的 $x^L$。否则存在一串远离 $x^L$ 的参数和有界候选，可取收敛子列而矛盾。故全体 $x_\lambda\to x^L$。证毕。

## 192.4 利用惩罚最小空间获得偏差二阶界

还可从一阶最优性中提取更明确的偏差条件。在仿射最小惩罚问题中，对任意 $z\in\ker A$，沿 $x^L+tz$ 的变分导数为0，故 $\langle L^TLx^L,z\rangle=0$。所以 $L^TLx^L\in(\ker A)^\perp=\operatorname{ran}A^T$，存在 $p$ 使

$$
L^TLx^L=A^Tp .
$$

令 $e=x_\lambda-x^L$，由于 $Ax^L=b$，

$$
G_\lambda e=-\lambda^2 A^Tp .
$$

与 $e$ 取内积，应用第192.2节同样的能量论证，得到

$$
\|Ae\|_2\le\lambda^2\|p\|_2,qquad
\|Le\|_2\le\lambda\|p\|_2/2.
$$

若仅用整个堆叠空间的统一界，能得到较弱的 Euclidean 误差。实际 $e$ 在一个更强的子空间里：令

$$
K=\{y:\langle Ly,Lz\rangle=0\ \text{对所有 }z\in\ker A\}.
$$

$x^L\in K$ 已由一阶最优性得到；$x_\lambda\in K$ 由 $G_\lambda x_\lambda=A^Tb$ 与任意 $z\in\ker A$ 取内积同样得到。因此 $e\in K$。若 $y\in K\cap\ker A$，在定义中取 $z=y$，推出 $Ly=0$，共同核为0故 $y=0$。于是 $A$ 在 $K$ 上单射。当 $K$ 维数正时，它限制在 $K$ 的单位球面上的范数最小值 $a_K$ 严格正（紧性与单射性），故

$$
\|x_\lambda-x^L\|_2\le\frac{\lambda^2\|p\|_2}{a_K}.
$$

如果 $K=\{0\}$，两个解均为0，偏差无需估计。该有限维二阶偏差依赖 $p$ 和限制算子的正下界 $a_K$，它们可能在病态矩阵族中恶化。对于实测系统，既要用完整正则化梯度残差认证数值求解误差，又要分别估计噪声与精确数据的正则化偏差，不能把共同核为零等同于所有误差常数都良好。

## 习题

<div data-mb-exercise="ch192-ex01">

取 $A=(1,0)$、$b=2$。先取 $L=(0,1)$，计算共同核和完整正则化解；再改用 $L=(1,0)$，求所有极小点并解释不唯一的方向。

</div>

<div data-mb-exercise="ch192-ex02">

对一维 $A=2,L=1,\lambda=2$ 的问题，求数据扰动 $h=\delta$（$\delta>0$）造成的完整解扰动，并核对第192.2节惩罚范数噪声界是否达到。

</div>

<div data-mb-exercise="ch192-ex03">

取 $A=(1,1)$、$L=\operatorname{diag}(1,2)$、$b=1$。求精确仿射最小惩罚解 $x^L$ 与普通最小 Euclidean 范数解，证明两者不同。

</div>

<div data-mb-exercise="ch192-ex04">

沿用第三题，求 $K$ 的显式线性方程、最小限制增益 $a_K$ 以及满足 $L^TLx^L=A^Tp$ 的标量 $p$，由此给完整正则化偏差的 Euclidean 范数二阶上界。

</div>

<div data-mb-exercise="ch192-ex05">

若认证 $\mathcal A_1$ 的最小奇异值平方至少0.25，取 $\lambda=0.2$，原正则化梯度残差范数不超过 $10^{-4}$，数据噪声范数不超过0.02。求 $\mu_\lambda$ 的可用下界、求解误差及 Euclidean 噪声放大界，并分别给数据噪声在 $L$ 范数下的稳定上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百九十二章)
