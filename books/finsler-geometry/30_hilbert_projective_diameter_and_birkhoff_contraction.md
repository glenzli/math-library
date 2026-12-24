# 第三十章　正矩阵能把两条射线拉近多少

开单纯形的 Hilbert 距离，在对数坐标里只是最大分量减最小分量的一半。正矩阵的作用在这些坐标中不是线性的，但它的微分恰好是几行概率平均。矩阵的交比限制了任意两行平均权能够相差多少，从而给出一个可以算到等号的全局收缩率。即使输入射线靠近单纯形的边，收缩率也保持有效。

## 30.1 用列之间的交比计算整个像的直径

在 $\mathbb R^n_{>0}$ 中只比较正射线。按[第十三章的归一化](13_polytopal_and_simplex_hilbert_models.md)，记 $\operatorname{osc}(u)=\max_k u_k-\min_k u_k$，则
$$
d_{\rm H}(x,y)=\tfrac12\operatorname{osc}(\log x-\log y).
$$
右边不受分别缩放 $x,y$ 的影响，在正向量的射线商上是一个距离。取 $A=(a_{ik})$ 为 $m\times n$ 严格正的实矩阵，记
$$
R(A)=\max_{i,j,k,l}\frac{a_{ik}a_{jl}}{a_{il}a_{jk}},\qquad
\Delta_{\rm H}(A)=\sup_{x,y>0}d_{\rm H}(Ax,Ay).
$$

**命题 30.1（射影像直径）。** $\Delta_{\rm H}(A)=\tfrac12\log R(A)$。

**证明。** 对固定的两行 $i,j$，比值 $(Ax)_i/(Ax)_j$ 是 $a_{ik}/a_{jk}$ 的平均，权与 $a_{jk}x_k$ 成比例。若这些数的最小、最大值为 $\alpha,\beta$，则该比值在 $[\alpha,\beta]$ 内，它对两份输入 $x,y$ 的比至多为 $\beta/\alpha$。再对两行取最大并取对数，就得直径上界。要逼近这个上界，选达到 $R(A)$ 的行对，将两份正输入分别逼近取到 $\beta,\alpha$ 的列坐标轴。因所有列都严格正，其两个输出比趋向 $\beta,\alpha$。故上确界等于所求。极值可以只在输入单纯形的边界极限出现，不必由两个正输入达到。

## 30.2 两行概率之差怎样控制振幅

对于两条正概率行 $p,q$，记全变差距离为
$$
\operatorname{TV}(p,q)=\tfrac12\sum_k |p_k-q_k|
=\sum_{k:p_k>q_k}(p_k-q_k).
$$
平移和缩放任意实向量 $v$ 使其分量落进 $[0,1]$，可见
$$
|(p-q)\cdot v|\le \operatorname{TV}(p,q)\operatorname{osc}(v).
$$
当 $p\ne q$ 时，如果取 $v$ 为 $\{k:p_k>q_k\}$ 的指标向量，就得到等号且 $\operatorname{osc}(v)=1$。

**引理 30.2（最大最小似然比的界）。** 若 $\max_k(p_k/q_k)/\min_k(p_k/q_k)=B$，则
$$
\operatorname{TV}(p,q)\le \frac{\sqrt B-1}{\sqrt B+1}.
\tag{30.1}
$$

**证明。** 令 $t_k=p_k/q_k$，记 $a=\min_k t_k,\ b=\max_k t_k$。因为 $\sum_kq_kt_k=1$，有 $a\le1\le b$。若 $a=b$，只能为一，结论显然。否则，凸函数 $(t-1)_+$ 在 $[a,b]$ 上位于两端连成的弦以下。对 $q$ 取平均得到
$$
\operatorname{TV}(p,q)\le\frac{(b-1)(1-a)}{b-a}
=\frac{B+1-Ba-1/a}{B-1}
\le\frac{B+1-2\sqrt B}{B-1}
=\frac{\sqrt B-1}{\sqrt B+1}.
$$
最后用 $Ba+1/a\ge2\sqrt B$。如要使两步都取等，可让 $t$ 只取 $1/\sqrt B$ 与 $\sqrt B$，并选择令其均值为一的两点权。

## 30.3 对数作用的最佳 Lipschitz 常数

**定理 30.3（正矩阵的 Birkhoff 收缩）。** 项项为正的矩阵 $A$ 在 Hilbert 射影距离下的最佳 Lipschitz 常数为
$$
\tau(A)=\frac{\sqrt{R(A)}-1}{\sqrt{R(A)}+1}
=\tanh\left(\frac{\Delta_{\rm H}(A)}{2}\right)<1 .
\tag{30.2}
$$
若距离定义时不乘 $1/2$，最佳 Lipschitz 常数本身不改变，但以像直径写出的双曲正切参数也要相应除以二。

**证明。** 在对数坐标里写 $F_i(u)=\log\sum_k a_{ik}e^{u_k}$。沿常数方向平移所有输入，输出也只平移同一个常数，故这给射线商上的映射。微分第 $i$ 行的系数为
$$
p_{ik}(u)=\frac{a_{ik}e^{u_k}}{\sum_l a_{il}e^{u_l}},
$$
每行是严格正的概率。两行似然比 $p_{ik}/p_{jk}$ 是 $a_{ik}/a_{jk}$ 乘一个和 $k$ 无关的常数，因此全变差由引理 30.2 控制在 $\tau(A)$ 以下。把任意两行的导数值相减并取最大，得到
$$
\operatorname{osc}(DF(u)v)\le\tau(A)\operatorname{osc}(v).
$$
沿连结两份对数输入的线段积分，得全局上界，距离中的一半在输入输出两端一起消去。

若 $R(A)>1$，固定达到交比极值的行对 $i,j$ 及两列，使 $a_{ik}/a_{jk}$ 的高低端点分别为 $\beta$ 与 $\alpha$，满足 $\beta/\alpha=R(A)$。让第 $j$ 行概率集中到这两列，极限中令 $a_{ik}/a_{jk}$ 在该概率下的均值为 $\sqrt{\alpha\beta}$。这可用两点概率做到，且可由严格正概率逼近；任意严格正概率 $q$ 都能通过取 $e^{u_k}=q_k/a_{jk}$ 实现为第 $j$ 行。两行的似然比此时在极限中恰取 $\sqrt{R(A)}$ 和 $1/\sqrt{R(A)}$，故全变差趋于 $\tau(A)$。由全变差的指标向量检验，微分的振幅范数能逼近 $\tau(A)$；全局 Lipschitz 常数不可能小于这些微分范数。若 $R(A)=1$，上界已经为零，所以同一公式给出最佳值。

## 习题

[查看本章题解](SOLUTIONS.md#第三十章)

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 直接用振幅证明正射线上的 Hilbert 公式满足三角不等式，并说明为什么在正向量空间本身它只给伪距离。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 对 $A=\begin{pmatrix}4&1\\1&4\end{pmatrix}$，求 $R(A)$、像直径和最佳收缩率。并在相等输入坐标处直接用导数核对该收缩率。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 证明严格正矩阵有 $R(A)=1$ 当且仅当它的秩是一。证明逐行、逐列乘严格正的常数都保持 $R(A)$ 不变。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 在两个点的集合上构造概率 $p,q$，其似然比分别为 $4,1/4$。求全变差，并核对引理 30.2 取等。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 若 $A,B$ 为可相乘的正矩阵，证明 $\tau(BA)\le\tau(B)\tau(A)$。对两个都等于练习 30.2 中矩阵的情形，核对这里也可能取等。

</div>
