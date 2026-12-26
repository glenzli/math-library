# 第一章　平移不变空间怎样由频率决定

把一个周期波形向前移动，每个频率只改变相位。若收集某个函数的许多平移，再给这些平移各乘一个反向相位，某个指定频率就会同向叠加，其余频率则在平均中抵消。只要这种平均可以用有限线性组合逼近，它就仍属于原平移族的闭线性空间。接下来要反过来检查，从取出的所有单频函数出发，是否能把原空间中的每个函数重新合成。

## 1.1 用平移平均单独取出一个频率

记 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$，取 $d\mu(t)=dt/(2\pi)$。本章的 $X$ 为复值的 $C(\mathbb T)$（一致范数），或 $L^p(\mathbb T)$（$1\le p<\infty$）。记 $e_n(t)=e^{int}$、$\widehat f(n)=\int f(t)e^{-int}\,d\mu(t)$，并定义 $T_s f(t)=f(t+s)$。平移保持范数，且对固定 $f\in X$，$s\mapsto T_s f$ 在范数下连续。确切地说，对三角多项式由有限项指数的连续性得到结论。对一般 $f$ 用三角多项式 $P$ 逼近，并计算

$$
\|T_s f-T_{s_0}f\|_X\le
2\|f-P\|_X+\|T_sP-T_{s_0}P\|_X .
$$

本章使用的外部输入是三角多项式在上述各空间中的稠密性。

**引理 1.1（单频投影）。** 在 $X$ 中有

$$
P_n f=\int_{\mathbb T}e^{-ins}T_s f\,d\mu(s)=\widehat f(n)e_n .
$$

其中积分为 $X$ 中的 Riemann 和极限。若 $V\subseteq X$ 为平移不变的闭复线性子空间，且 $f\in V$，则 $P_n f\in V$。

**证明。** 由范数连续性，被积的 $X$ 值函数在紧参数区间上一致连续。比较任意两个细分并使用共同细分，可用振幅的一致变化控制 Riemann 和差，故完备性给出积分。其范数至多 $\|f\|_X$。对每个 $e_k$，被积函数为 $e^{i(k-n)s}e_k$，积分在 $k=n$ 时给 $e_n$，其他 $k$ 给零。因此对三角多项式等式成立。又有 $|\widehat f(n)|\le\|f\|_1\le\|f\|_X$，由稠密性和两侧的连续性将等式扩展到 $X$。若 $f\in V$，每个 Riemann 和都由 $V$ 中的元素线性组成，所以极限也在 $V$。$\square$

## 1.2 有限频率怎样重新合成

对整数 $N\ge0$，令

$$
F_N(s)=\frac{1}{N+1}\left|\sum_{k=0}^N e^{iks}\right|^2,\qquad
\sigma_N f=\int_{\mathbb T}F_N(s)T_{-s}f\,d\mu(s).
$$

$F_N\ge0$，展开平方后按频率差计数，得

$$
F_N(s)=\sum_{|n|\le N}\left(1-\frac{|n|}{N+1}\right)e^{ins}.
$$

特别地 $\int F_N\,d\mu=1$，且由引理 1.1 及变量替换，

$$
\sigma_N f=\sum_{|n|\le N}\left(1-\frac{|n|}{N+1}\right)\widehat f(n)e_n .
$$

要证明 $\sigma_N f\to f$ 在 $X$ 范数中成立，写

$$
\|\sigma_N f-f\|_X\le\int F_N(s)\|T_{-s}f-f\|_X\,d\mu(s).
$$

给定 $\varepsilon>0$，选 $0<\delta<\pi$，使 $|s|<\delta$ 时范数差小于 $\varepsilon$。在该段使用 $F_N$ 积分为一。在其余部分，取 $s\in[-\pi,\pi]$，用有限几何和给 $F_N(s)\le1/((N+1)\sin^2(\delta/2))$，再用范数差至多 $2\|f\|_X$。于是右端至多 $\varepsilon+2\|f\|_X/((N+1)\sin^2(\delta/2))$，令 $N$ 趋于无穷，再取任意小的 $\varepsilon$，得范数收敛。

## 1.3 用出现过的频率分类

对 $E\subseteq\mathbb Z$，记

$$
\mathcal S_X(E)=\{f\in X:\widehat f(n)=0\text{ 对所有 }n\notin E\}.
$$

这是由连续线性条件定义的闭线性空间。因为 $\widehat{T_s f}(n)=e^{ins}\widehat f(n)$，它平移不变。

**定理 1.2（圆周的范数谱综合）。** 对每个 $E\subseteq\mathbb Z$，

$$
\mathcal S_X(E)=\overline{\operatorname{span}}^{\|\cdot\|_X}\{e_n:n\in E\}.
$$

若 $V\subseteq X$ 为平移不变的闭复线性子空间，则存在唯一 $E$ 使 $V=\mathcal S_X(E)$。具体地，$E$ 恰是某个 $f\in V$ 具有非零 Fourier 系数的全部频率。

**证明。** 右边的各个单频函数都在 $\mathcal S_X(E)$，由闭性得一侧包含。若 $f\in\mathcal S_X(E)$，上节的 $\sigma_N f$ 只由 $E$ 中的有限个频率组成，并趋于 $f$，给出反向包含。对给定的 $V$，按陈述定义 $E$，则 $V\subseteq\mathcal S_X(E)$。对每个 $n\in E$，取一个 $\widehat f(n)\ne0$ 的 $f\in V$，由引理 1.1 得 $\widehat f(n)e_n\in V$，故 $e_n\in V$。由闭性与刚证的等式，得 $\mathcal S_X(E)\subseteq V$。由于 $e_n$ 属于 $\mathcal S_X(E)$ 恰当 $n\in E$，频率集唯一。$\square$

例如 $f(t)=\sum_{k\ge0}2^{-k}\cos(2^k t)$ 一致收敛，频率恰是 $\{\pm2^k:k\ge0\}$。其全部平移的闭线性张成由定理给出，因而其中每个函数的平均都是零，且 $\cos(3t)$ 不在这个闭张成内。若要重建一条含有频率 $2^k$ 的分量，可以直接对平移作相应的反相位平均。

## 习题

<div data-mb-exercise="circle-synthesis-01-01">

**1.1** 令 $f=1+2e_1-3e_{-2}$。用四个平移 $T_{j\pi/2}f$（$0\le j\le3$）的离散平均提取三个单频函数。求所有平移的闭线性张成。

</div>

<div data-mb-exercise="circle-synthesis-01-02">

**1.2** 固定整数 $m\ge1$。证明 $T_{2\pi/m}f=f$ 恰当 $f\in\mathcal S_X(m\mathbb Z)$。

</div>

<div data-mb-exercise="circle-synthesis-01-03">

**1.3** 对 $E,F\subseteq\mathbb Z$，求 $\mathcal S_X(E)\cap\mathcal S_X(F)$ 及 $\mathcal S_X(E)+\mathcal S_X(F)$ 的范数闭包。

</div>

<div data-mb-exercise="circle-synthesis-01-04">

**1.4** 取 $f(t)=\sum_{n\ge1}3^{-n}e^{int}$。证明它的平移闭张成包含 $e_7$，但不含 $1$ 或 $e_{-7}$。

</div>

<div data-mb-exercise="circle-synthesis-01-05">

**1.5** 令 $f(t)=\sum_{n\ge1}2^{-n}e^{int}$。用有限和与等比尾项计算 $\|f-\sigma_N f\|_\infty$ 的精确值。说明在哪一点可以取到这个值。

</div>
