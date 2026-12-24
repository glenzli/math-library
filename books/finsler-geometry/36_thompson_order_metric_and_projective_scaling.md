# 第三十六章　不仅比较方向，还比较大小：有序锥中的 Thompson 距离

Hilbert 距离只看正射线，同一条射线上的两种缩放没有距离。但有时不能丢掉大小：两个正矩阵也许形状完全相同，其中一个却把所有方向都放大了两倍。这一章用同一个有序锥里的上下界同时记录形状和大小，得到 Thompson 距离。若后来决定忘掉大小，还可以对缩放参数做一次一维最优化，找回原来的射影距离。

## 36.1 一对双向不等式怎样变成距离

在维数至少一的有限维实向量空间中，取闭凸尖锥 $K$，即 $K\cap(-K)=\{0\}$，并假定内部非空。用 $x\le_K y$ 表示 $y-x\in K$，以下只比较内部点。令
$$
M(x/y)=\inf\{\lambda>0:x\le_K \lambda y\}.
$$
因 $y$ 在内部，$y-x/\lambda$ 对足够大的 $\lambda$ 属于 $K$，所以确实有可比较的倍数；因 $K$ 闭且尖，若可比较倍数趋于零，就会得到 $-x\in K$，与 $x\in\operatorname{int}K$ 矛盾。因而 $M$ 有限且严格正，最小倍数可取到。定义
$$
d_T(x,y)=\max\{\log M(x/y),\log M(y/x)\}.
\tag{36.1}
$$
等价地，$r=d_T(x,y)$ 是使 $e^{-r}x\le_K y\le_K e^r x$ 成立的最小非负数。确实，若 $M(x/y)M(y/x)<1$，将上界串联会得 $x\le_K\lambda x$ 且 $\lambda<1$，违背尖性，所以至少一个对数非负。若 $r=0$，两元素彼此小于等于，由尖性知相等。三角不等式来自把两对指数夹逼相乘，例如 $y\le_K e^r x$ 且 $z\le_K e^s y$ 时有 $z\le_K e^{r+s}x$，下界同理。

在正正交锥 $\mathbb R^n_{>0}$ 中，$M(x/y)=\max_i x_i/y_i$，于是 $d_T(x,y)=\|\log x-\log y\|_\infty$。每个坐标都取对数以后，Thompson 是实向量空间的最大范数距离；常数平移这次不再被折叠。

## 36.2 忘掉大小恰是最优缩放

按[本书 Hilbert 距离的半对数归一化](30_hilbert_projective_diameter_and_birkhoff_contraction.md)，在射线间用
$$
d_H([x],[y])=\tfrac12\log\bigl(M(x/y)M(y/x)\bigr).
$$
置 $a=\log M(x/y),\ b=\log M(y/x)$。比较 $x$ 与 $cy$ 时，两项变成 $a-\log c$ 和 $b+\log c$，一项随尺度增加下降，另一项上升；最大值在两项等高时最小。故
$$
\inf_{c>0}d_T(x,cy)=d_H([x],[y]),\qquad
c_{\rm opt}=\exp((a-b)/2).
\tag{36.2}
$$
在一条射线上，$d_T(rx,sx)=|\log r-\log s|$。因此忘掉总体尺度并不是 Thompson 本身的性质，而是对这个方向再作一次取商。

任一保序且正齐次一次的映射 $F$，只要将锥内点送到另一锥的内点，都不会扩大 Thompson 距离：把两条指数夹逼送过去，正齐次性保留同一个因子。而同一射线上，$F(rx)=rF(x)$ 仍给出等距，所以通常不能在保留尺度时得到全局严格收缩。这个限制与正矩阵在 Hilbert 射影距离下可以严格收缩并不冲突。

## 36.3 正定矩阵上的夹逼可由谱读取

取实对称矩阵的半正定锥，$X\le Y$ 表示 $Y-X$ 半正定。对正定 $X,Y$，用合同变换把 $X$ 化成单位阵，令 $W=X^{-1/2}YX^{-1/2}$。此时 $Y\le\lambda X$ 等价于 $W\le\lambda I$，也就是最大特征值不超过 $\lambda$。同样 $X\le\lambda Y$ 等价于 $\lambda\lambda_{\min}(W)\ge1$。于是
$$
d_T(X,Y)=\max_i|\log\lambda_i(W)|.
\tag{36.3}
$$
合同变换 $X\mapsto SXS^{\mathsf T}$（$S$ 可逆）保序且逆也保序，所以是等距变换。取逆虽反序但仍是等距：若 $\alpha X\le Y\le\beta X$，则 $\beta^{-1}X^{-1}\le Y^{-1}\le\alpha^{-1}X^{-1}$。这一反序性可将一侧矩阵用合同化为单位阵后，从特征值逐个取倒数看出。如此一来，(36.1) 的两个边界并不需要两套矩阵算法。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 在正正交锥取 $x=(1,2),y=(4,1)$。计算 $M(x/y),M(y/x),d_T,d_H$ 和最佳缩放 $c_{\rm opt}$。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 证明正齐次一次、保序的映射在任一条射线上不会把非零的 Thompson 距离严格缩小。如何与 Hilbert 的射影收缩相容？

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 固定一个半正定矩阵 $C$，证明 $X\mapsto X+C$ 虽然通常不齐次，但对 Thompson 距离仍非扩张。指出证明额外用到 $C$ 的哪条性质。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 取 $X=\operatorname{diag}(2,1)$、$Y=\begin{pmatrix}3&1\\1&2\end{pmatrix}$。不用假定二者交换，求 $d_T(X,Y)$，并比较逆矩阵对的距离。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 若 $F$ 保序且满足 $F(cx)=c^\alpha F(x)$（$c>0,\alpha\ge0$），证明其 Thompson Lipschitz 常数至多为 $\alpha$，再说明 $\alpha=0$ 的含义。

</div>

[查看本章题解](SOLUTIONS.md#第三十六章)
