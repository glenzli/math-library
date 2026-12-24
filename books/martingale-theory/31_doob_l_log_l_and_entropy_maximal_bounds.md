# 第三十一章　在一次矩的端点，熵怎样控制鞅的最大值

第六章证明过：对平方可积鞅，最大偏离的二阶矩可由终点的二阶矩控制。然而当我们只知道非负鞅的期望不变时，一阶矩的相应强不等式就不再成立。路径可以在少数事件上经历很高的中间值，然后在终点归零。若希望仍然约束整条路径的最大值，就需要在有限一次矩与有限更高次矩之间寻找恰当的附加条件。本章从越界事件的积分出发，使用终点值的熵，给出一个定量的端点不等式，也构造终点可积而路径最大值不可积的例子。

## 31.1 从一次越界概率到整个最大值

设 $(M_k,\mathcal F_k)_{k=0}^n$ 是非负鞅，$M_0=1$，因而 $\mathbb E M_n=1$。记 $M_n^*=\max_{0\le k\le n}M_k$，有 $M_n^*\ge1$。定义非负随机变量的归一化熵

$$
 H_n=\mathbb E[M_n\log M_n],
$$

约定 $0\log0=0$。函数 $x\log x$ 在 $x\ge0$ 上下界有限且凸，故由 Jensen 不等式 $H_n\ge0$，但它允许取正无穷。

**命题 31.1（首次越界的积分界）。** 在上述条件下，

$$
 \mathbb E M_n^*\le 1+\mathbb E[M_n\log M_n^*].
 \tag{31.1}
$$

**证明。** 对 $\lambda>1$，令 $\tau$ 为首次满足 $M_k\ge\lambda$ 的时刻，若从未达到则令 $\tau=n+1$。在事件 $\{\tau=k\}$（$k\le n$）上，$\{\tau=k\}$ 属于 $\mathcal F_k$，所以由鞅性质，

$$
 \mathbb E[M_n\mathbf 1_{\{\tau=k\}}]
 =\mathbb E[M_k\mathbf 1_{\{\tau=k\}}]
 \ge\lambda\mathbb P(\tau=k).
$$

求和得 $\lambda\mathbb P(M_n^*\ge\lambda)\le\mathbb E[M_n\mathbf 1_{\{M_n^*\ge\lambda\}}]$。两边除以 $\lambda$ 后在 $[1,\infty)$ 积分，左边是 $\mathbb E M_n^*-1$。右边由 Tonelli 定理及非负性等于

$$
 \mathbb E\left[M_n\int_1^{M_n^*}\frac{d\lambda}{\lambda}\right]
 =\mathbb E[M_n\log M_n^*].
$$

由此得（31.1）。

先前的弱型越界界若只使用 $\mathbb E M_n=1$，得到 $1/\lambda$，其对 $\lambda\ge1$ 的积分发散。现在把终点在越界事件上的质量保留到积分以后，就得到可以继续利用终点分布结构的右边。

## 31.2 终点熵去掉右边的路径权重

**定理 31.2（归一化熵最大不等式）。** 若 $H_n<\infty$，令 $m_n=\mathbb E M_n^*$，则

$$
 m_n-\log m_n\le 1+H_n,
 \qquad
 m_n\le\frac{e}{e-1}(1+H_n).
 \tag{31.2}
$$

第一项给出一个隐式、通常更紧的上界；当 $H_n=0$ 时，$m_n=1$。

**证明。** 固定 $n$ 时，$M_n^*\le\sum_{k=0}^n M_k$，故 $m_n\le n+1<\infty$。在原概率空间上定义新概率测度 $Q$，$dQ=M_n\,d\mathbb P$。它集中在 $M_n>0$ 的部分。于是

$$
 \mathbb E_Q[M_n^*/M_n]
 =\mathbb E[M_n^*\mathbf 1_{\{M_n>0\}}]\le m_n .
$$

由于 $M_n^*/M_n\ge1$ 在 $Q$ 下几乎处处成立，对其对数用 Jensen 不等式，得 $\mathbb E_Q\log(M_n^*/M_n)\le\log m_n$。结合有限熵假设，

$$
 \mathbb E[M_n\log M_n^*]
 =H_n+\mathbb E_Q\log(M_n^*/M_n)
 \le H_n+\log m_n .
$$

代入（31.1）得第一个界。由对所有 $x>0$ 成立的 $\log x\le x/e$（函数 $\log x-x/e$ 在 $x=e$ 取得最大值零），得到 $m_n(1-1/e)\le1+H_n$，即第二个界。最后，$x-\log x$ 在 $[1,\infty)$ 上严格递增（除端点导数为零外均为正），其在一处等于一，故 $H_n=0$ 时 $m_n=1$。

这说明终点只有某个有限的 $p>1$ 阶矩不是唯一办法。只要求 $M_n\log M_n$ 的正部可积，也可控制一次矩意义下的最大值，并且隐式界还反映出终点接近常数时最大值不能保持很大。

对于非负鞅且初值为正的常数 $c$，可以把 $M_k/c$ 作为归一化鞅，得到

$$
 \frac{\mathbb E M_n^*}{c}
 -\log\left(\frac{\mathbb E M_n^*}{c}\right)
 \le 1+\mathbb E\left[\frac{M_n}{c}
        \log\left(\frac{M_n}{c}\right)\right].
 \tag{31.3}
$$

使用比值是重要的：对原随机量进行尺度变换时，熵和最大值应在同一单位中比较。

## 31.3 一般终点可积不足以保证最大值可积

**例题 31.3（逐步揭示长串 Bernoulli 结果）。** 设 $B_1,\ldots,B_n$ 是独立取一概率 $q\in(0,1)$ 的 Bernoulli 变量，定义 $M_k=q^{-k}\mathbf1_{\{B_1=\cdots=B_k=1\}}$，且 $M_0=1$。对每个时刻，下一步乘数为独立的 $B_{k+1}/q$，其期望为一，故为非负鞅。

若第一次出现零在第 $j+1$ 次（$j<n$），则最大值为 $q^{-j}$，其概率为 $q^j(1-q)$；若所有 $n$ 次均为一，则最大值 $q^{-n}$，概率为 $q^n$。于是

$$
 m_n=1+n(1-q),\qquad
 H_n=n\log(1/q).
 \tag{31.4}
$$

第二个等式来自终点只取零与 $q^{-n}$ 两个值。给定 $q$，二者都与长度线性增长，而终点期望恒为一。再令 $q\uparrow1$，$m_n-1$ 与 $H_n$ 的比值 $(1-q)/\log(1/q)\to1$，说明当使用具有大熵的例子时，熵本身的线性尺度不是可有可无的。这里可以取例如 $q=1-1/j,n=j^2$，使熵趋于无穷，同时该比值趋于一。

**命题 31.4（可积终点、不可积最大值的闭鞅）。** 存在非负闭鞅 $M_k=\mathbb E[X\mid\mathcal F_k]$，其中 $\mathbb E X=1$、$M_0=1$，却有 $\mathbb E\sup_{k\ge0}M_k=\infty$。

**证明。** 在初始信息中揭示一个正整数 $J$，$\mathbb P(J=j)=2^{-j}$（$j\ge1$）；它独立于一列公平 Bernoulli 变量 $B_1,B_2,\ldots$。取整数 $n_j=2^j$，并令 $X=2^{n_J}\mathbf1_{\{B_1=\cdots=B_{n_J}=1\}}$。对于每个 $J=j$，$X$ 条件期望为一，因此 $X$ 非负且可积，$\mathbb E X=1$。令 $\mathcal F_k=\sigma(J,B_1,\ldots,B_k)$；由条件独立性，

$$
 M_k=\mathbb E[X\mid\mathcal F_k]
 =2^{\min(k,n_J)}\mathbf1_{\{B_1=\cdots=B_{\min(k,n_J)}=1\}} .
$$

给定 $J=j$，路径在第 $n_j$ 步后停止变化。由（31.4）取 $q=1/2$，其条件最大值期望为 $1+n_j/2$。对 $j$ 求和得到

$$
 \mathbb E\sup_{k\ge0}M_k
 =\sum_{j\ge1}2^{-j}(1+2^{j-1})=\infty .
$$

它仍是由单个可积终点生成的一致可积鞅。故一致可积并不自动控制路径最大值的一次矩；这里 $\mathbb E[X\log X]=\sum_j2^{-j}n_j\log2=\infty$，与定理 31.2 不冲突。

## 31.4 无限时域：由统一端点熵保证可积上确界

**命题 31.5（熵界的无限时域延伸）。** 若 $(M_k)_{k\ge0}$ 为非负鞅、$M_0=1$，且 $\sup_n H_n\le K<\infty$，则 $M_\infty^*=\sup_k M_k$ 可积，并且其期望 $m_\infty$ 满足

$$
 m_\infty-\log m_\infty\le1+K .
$$

此外，$M_n$ 构成一致可积族；因而它几乎处处及 $L^1$ 收敛到某个非负可积随机变量 $X$，且 $M_n=\mathbb E[X\mid\mathcal F_n]$。

**证明。** 由定理 31.2，有限时域的 $m_n$ 全部被同一有限常数控制，而 $M_n^*$ 随 $n$ 单调上升。单调收敛给 $m_\infty=\lim_n m_n<\infty$，取（31.2）的第一个不等式的极限即得所述界。由于 $M_n\le M_\infty^*$ 且后者可积，整族一致可积。非负鞅收敛定理给几乎处处极限，一致可积（或可积上确界的控制收敛）给 $L^1$ 收敛；固定 $n$，对 $j\ge n$ 用 $\mathbb E[M_j\mid\mathcal F_n]=M_n$，再用条件期望的 $L^1$ 连续性得闭鞅表示。

若已知 $M_n=\mathbb E[X\mid\mathcal F_n]$，其中 $\mathbb E X=1,\ \mathbb E[X\log X]<\infty$，则条件 Jensen 给 $H_n\le\mathbb E[X\log X]$，直接进入命题 31.5。另一方面，上确界可积只是结论中的一个条件，本文并未证明有限熵对于任意信息流是必要的。例如初始时刻一次揭示一个可积终点，路径最大值只是初始值和终点的最大值，即使终点熵无限也可以可积。

## 31.5 小结：最大值的端点问题取决于终点质量

首次越界的不等式保留终点在越界事件上的质量；对阈值积分，再以终点值作为概率密度使用 Jensen，不仅给出标准的熵最大不等式，还得到关于最大值期望的隐式约束。有限熵在任意信息流下保证路径上确界可积，而仅知道终点可积、一致可积或期望恒定都不足以作这一保证。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 设 $M_0=1,M_1$ 以概率各半取零和二。计算 $H_1,m_1$，直接检验（31.2）的第一个不等式。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 在例题 31.3 中取 $q=1/4,n=3$，列出最大值的离散分布并求其期望以及终点熵。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 证明若 $m_n\ge1$，则（31.2）还蕴含 $m_n\le 2(1+H_n)$。可以证明 $\log x\le x/2$ 对所有 $x\ge1$ 成立。比较它与（31.2）第二个常数的大小。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 将命题 31.4 的条件长度改为 $n_j=j^2$，仍令 $\mathbb P(J=j)=2^{-j}$，计算终点熵和路径最大值期望；使用 $\sum_{j\ge1}j^2x^j=x(1+x)/(1-x)^3$。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 假设 $\mathbb E X=1$ 且存在某个可积、非负的 $X$ 满足 $\mathbb E[X\log X]=\infty$。构造初始常数一、仅一步揭示 $X$ 的鞅，并证明整个路径最大值仍可积。说明这不与命题 31.5 冲突。

</div>
