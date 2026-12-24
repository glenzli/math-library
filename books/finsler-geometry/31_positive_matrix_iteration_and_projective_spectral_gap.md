# 第三十一章　射影收缩怎样同时给出幂迭代速度和谱隙

反复用正矩阵乘一个方向，再把坐标和归一，最后得到哪一条射线？如果只看普通坐标，正单纯形不是闭的，迭代点似乎可能从边界漏出去。Hilbert 距离把边界放到了无穷远，使这个开域成为完备空间。于是收缩率不仅确定唯一的正不动方向，还能量出归一幂迭代的误差，并约束非主特征值的模。

## 31.1 开单纯形在 Hilbert 距离下完备

设 $\mathcal S=\{x\in\mathbb R^n:x_i>0,\ \sum_i x_i=1\}$。取对数坐标的代表 $u_i=\log(x_i/x_n)$，尤其 $u_n=0$。任意末坐标为零的实向量都是某个点的代表，反变换是 $x_i=e^{u_i}/\sum_j e^{u_j}$。在这个截面上，
$$
\frac12\|u-v\|_\infty\le d_{\rm H}(x,y)=\frac12\operatorname{osc}(u-v)\le\|u-v\|_\infty.
\tag{31.1}
$$
两个界是因为差向量中至少有一个零分量。故 $\mathcal S$ 完备，且其 Hilbert 拓扑就是由这些对数坐标给出的普通拓扑。

**定理 31.1（正方向和归一迭代）。** 若 $A$ 是严格正的 $n\times n$ 矩阵，则 $A$ 有唯一的正特征方向。在 $\mathcal S$ 中将其记为 $v$，写 $Av=\lambda v$，则 $\lambda>0$。归一映射 $T(x)=Ax/\sum_i(Ax)_i$ 满足
$$
d_{\rm H}(T^rx,v)\le\tau(A)^r\,d_{\rm H}(x,v)
\qquad (r\ge1).
\tag{31.2}
$$

**证明。** 归一不改变射影距离，因此[上一章](30_hilbert_projective_diameter_and_birkhoff_contraction.md)给完备空间上的严格收缩。Banach 不动点定理得唯一固定点，且 $T(v)=v$ 恰是 $Av=\lambda v$，其中 $\lambda=\sum_i(Av)_i>0$。对收缩式迭代得到 (31.2)。这是归一后的 $A^rx$，因为逐步除以的标量最终在归一时抵消。

对 $x,y\in\mathcal S$，比值 $x_i/y_i$ 在权 $y_i$ 下的均值是一。由定义，最大比值除以最小比值为 $e^{2d_{\rm H}(x,y)}$，故各比值都在 $[e^{-2d_{\rm H}(x,y)},e^{2d_{\rm H}(x,y)}]$ 中。于是
$$
\|x-y\|_1\le e^{2d_{\rm H}(x,y)}-1.
\tag{31.3}
$$
因此 (31.2) 还给普通坐标的误差，只是距离中的几何下降在最初几步和坐标误差不是一个数值。

## 31.2 用正特征向量把矩阵改成概率平均

令 $D_v$ 是对角为 $v$ 的矩阵，定义 $B=\lambda^{-1}D_v^{-1}A D_v$。因为 $Av=\lambda v$，有 $B\mathbf1=\mathbf1$，故 $B$ 的每一行都是正概率。行列缩放不改变交比，所以 $R(B)=R(A)$。上一章的两行全变差界直接给
$$
\operatorname{osc}(Bw)\le\tau(A)\operatorname{osc}(w)\qquad(w\in\mathbb R^n).
\tag{31.4}
$$
在常数方向，平均不变；只在商掉常数后的方向上有严格收缩。

**定理 31.2（非主特征值的上界）。** 正特征值 $\lambda$ 的代数重数为一，其他任意复特征值 $\zeta$ 满足 $|\zeta|\le\lambda\tau(A)$。

**证明。** $B$ 的特征值是 $A$ 的特征值除以 $\lambda$。若 $Bz=\sigma z$ 且 $z$ 不是常向量，取一对不同的分量 $z_i,z_j$。对实部、虚部分别用 (31.4)，得到
$$
|\sigma|^r\,|z_i-z_j|
\le \tau(A)^r\bigl(\operatorname{osc}(\operatorname{Re}z)+\operatorname{osc}(\operatorname{Im}z)\bigr).
$$
取 $r$ 次方根并令 $r$ 趋于无穷，得 $|\sigma|\le\tau(A)$（若 $\tau(A)=0$，直接取 $r=1$）。故 $\sigma=1$ 的特征向量只能是常向量。若该特征值有更长的 Jordan 链，则有 $w$ 使 $(B-I)w=c\mathbf1$，$c\ne0$。这给 $B^rw=w+rc\mathbf1$，与 $\|B^rw\|_\infty\le\|w\|_\infty$ 矛盾；后一个界对复坐标仍成立，因为每行是非负平均。故一是 $B$ 的单代数特征值，结论随相似关系传回 $A$。

## 31.3 有零元时，可以等几步再收缩

**命题 31.3（本原矩阵）。** 若 $A$ 非负，且某个正整数 $k$ 使 $A^k$ 严格正，则 $T$ 在 $\mathcal S$ 中仍有唯一固定点，归一幂迭代满足
$$
d_{\rm H}(T^r x,v)\le \tau(A^k)^{\lfloor r/k\rfloor}d_{\rm H}(x,v).
\tag{31.5}
$$
指数为零时右边的因子按一理解，即使 $\tau(A^k)=0$。

**证明。** 因为 $A^k>0$，$A$ 不可能有零行，故 $T$ 把 $\mathcal S$ 映入自身。对正 $y$，$(Ax)_i/(Ay)_i$ 是 $x_j/y_j$ 的非负加权平均，权 $a_{ij}y_j/(Ay)_i$ 和为一，所以输出比值都留在输入比值的最大最小区间内。这证明一步不扩张。另一方面，$T^k$ 是由 $A^k$ 给出的射影收缩，故有唯一固定点 $v$；由于 $T$ 与 $T^k$ 可交换，$T(v)$ 也是 $T^k$ 的固定点，只能等于 $v$。将 $r$ 分为完整的 $k$ 步和剩余的不到 $k$ 步，用前者收缩、后者不扩张，得到 (31.5)。

**例 31.4。** $A=\begin{pmatrix}1&1\\1&0\end{pmatrix}$ 不是严格正，但 $A^2=\begin{pmatrix}2&1\\1&1\end{pmatrix}$ 严格正；其两步收缩率为 $3-2\sqrt2$。不能在有零元的一步交比里直接除以零；改用完整的两步就能给出统一收敛速度。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 若 $x,y\in\mathcal S$，证明 $\|x-y\|_1\le\min\{2,e^{2d_{\rm H}(x,y)}-1\}$。对固定 $x$，写出 (31.2) 给出的普通坐标误差上界。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 对 $A=\begin{pmatrix}4&1\\1&4\end{pmatrix}$ 及 $x=(s,1-s)$，求归一迭代的第一坐标的精确递推和收敛率；再比较两个特征值的比。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 对例 31.4 求正特征方向及两个特征值。比较次主特征值的模与主特征值之比、两步收缩率的平方根，判断后者在这个例子中是否恰好达到谱比。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 分别以恒等矩阵和 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$ 作非负迭代。说明仅有非负性时，不动方向的唯一性和迭代收敛性可怎样失败。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 对严格正矩阵 $A$，令 $w$ 为 $A^\mathsf T$ 的正特征向量，令 $Av=\lambda v$。证明两个正特征值相同，并证明任意实向量 $x$ 满足
$$
\lambda^{-r}A^r x\longrightarrow v\,\frac{w^\mathsf T x}{w^\mathsf T v}.
$$
提示：把 $D_v^{-1}x$ 放进概率平均 $B$，找一组被迭代保持的正权均值。

</div>
