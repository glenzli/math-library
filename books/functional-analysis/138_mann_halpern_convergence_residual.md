# 第一百三十八章 Krasnoselskii–Mann 平均迭代的弱收敛与 Halpern 的强锚定

上一章说明非扩张映射可以借助带锚点的隐式压缩近似得到投影意义的不动点，但每个隐式近似自身还需要解一个固定点方程。本章研究两种完全显式的迭代：先在原迭代点与其映射值之间取平均，以 Hilbert 平方差恒等式证明残差衰减和弱收敛；再以逐步减小的权重加入固定锚点，使迭代具有明确的不动点选择机制，并得到到最近不动点的强收敛。两个方法的结论不同，恰体现了残差消失、弱收敛和范数收敛之间的差距。

## 138.1 Krasnoselskii–Mann 迭代与 Fejér 能量

令 $C$ 为 Hilbert 空间中的非空闭凸集，$T:C\to C$ 非扩张，并假设 $F=\operatorname{Fix}(T)\ne\varnothing$。从 $x_0\in C$ 出发，选择 $0\le\lambda_k\le1$，定义
$$
x_{k+1}=(1-\lambda_k)x_k+\lambda_kTx_k .
$$
所有迭代点保持在 $C$。对任意 $p\in F$，凸组合的平方恒等式给
$$
\begin{aligned}
\|x_{k+1}-p\|^2
&=(1-\lambda_k)\|x_k-p\|^2+\lambda_k\|Tx_k-p\|^2
-\lambda_k(1-\lambda_k)\|x_k-Tx_k\|^2\\
&\le\|x_k-p\|^2-\lambda_k(1-\lambda_k)d_k^2,
\quad d_k=\|x_k-Tx_k\|.
\end{aligned}
$$
这叫关于 $F$ 的 Fejér 单调性质：每个不动点的距离不增加。因此序列有界，且每个固定 $p\in F$ 的距离有极限。累加给
$$
\sum_{k=0}^{N-1}\lambda_k(1-\lambda_k)d_k^2
\le\|x_0-p\|^2-\|x_N-p\|^2\le\|x_0-p\|^2.
$$
残差本身也单调非增：
$$
\begin{aligned}
d_{k+1}&=\|x_{k+1}-Tx_{k+1}\|\\
&\le\|x_{k+1}-Tx_k\|+\|Tx_k-Tx_{k+1}\|\\
&\le(1-\lambda_k)d_k+\lambda_k d_k=d_k .
\end{aligned}
$$
因此当 $\sum_{k=0}^{N-1}\lambda_k(1-\lambda_k)>0$，
$$
\boxed{d_N\le
\frac{\operatorname{dist}(x_0,F)}
{\sqrt{\sum_{k=0}^{N-1}\lambda_k(1-\lambda_k)}}.}
$$
分子通过对 $p\in F$ 取下确界得到。若步长固定 $\lambda\in(0,1)$，残差为 $O(N^{-1/2})$；若 $\sum_{k=0}^\infty\lambda_k(1-\lambda_k)=\infty$，残差必趋零。这是迭代的全时刻残差证书，而非仅仅说某个平均或子列具有小残差。它未自动给出到不动点集的距离界，因为非扩张映射不一定具有全局误差界 $\operatorname{dist}(x,F)\le C\|x-Tx\|$。

## 138.2 在残差趋零条件下的弱收敛

假设上述加权和发散。Fejér 性质给序列有界，任意弱收敛子列的极限均由上一章的半闭原则属于 $F$。为证明只有一个弱聚点，设 $p,q$ 分别是两个弱子列极限，二者都在 $F$。Fejér 性质保证 $\|x_k-p\|^2$ 和 $\|x_k-q\|^2$ 各有全列极限，因此差也有极限。另一方面
$$
\|x_k-p\|^2-\|x_k-q\|^2
=2\langle x_k,q-p\rangle+\|p\|^2-\|q\|^2 .
$$
沿趋 $p$ 的弱子列，该差趋 $-\|p-q\|^2$；沿趋 $q$ 的弱子列则趋 $+\|p-q\|^2$。两者必须相等，故 $p=q$。Hilbert 有界列有弱收敛子列，所以确有弱聚点。若全列不弱趋此唯一 $p$，存在某固定连续线性泛函及某子列，其泛函值与在 $p$ 的值相差至少某个正数；该子列又有弱收敛子列，其弱极限仍为 $p$，矛盾。由此全列弱收敛到某 $p\in F$。

这里没有将弱收敛误写为强收敛。作为极端对照，若完全取消平均、令 $\lambda_k=1$，则上述加权和为零。即使非扩张映射为 $T(x)=-x$（全实线上的等距映射，不动点为零），直接迭代也在 $x_0,-x_0$ 之间交替，不能收敛。平均参数 $\lambda_k=1/2$ 则这个例子一步到零。

## 138.3 Halpern 锚定迭代及消失残差

固定锚点 $a\in C$，令 $\alpha_k=1/(k+2)$，从任意 $x_0\in C$ 出发采用
$$
x_{k+1}=\alpha_k a+(1-\alpha_k)Tx_k .
$$
这和上一章隐式路径不同，因为右端直接使用上一迭代点，而不含未求出的 $x_{k+1}$ 在 $T$ 内。任取 $p\in F$，有
$$
\|x_{k+1}-p\|\le\alpha_k\|a-p\|+(1-\alpha_k)\|x_k-p\|
\le \max(\|a-p\|,\|x_k-p\|).
$$
所以全序列有界，$\|a-Tx_k\|\le B$ 对某统一有限 $B$ 成立。

记 $e_k=\|x_k-x_{k-1}\|$，$k\ge1$。相邻两步相减，
$$
x_{k+1}-x_k=(1-\alpha_k)(Tx_k-Tx_{k-1})
+(\alpha_k-\alpha_{k-1})(a-Tx_{k-1}).
$$
故
$$
e_{k+1}\le(1-\alpha_k)e_k+B|\alpha_k-\alpha_{k-1}|
=\frac{k+1}{k+2}e_k+\frac{B}{(k+1)(k+2)} .
$$
将其乘 $k+2$ 并从 $k=1$ 累加到 $N-1$，得
$$
(N+1)e_N\le2e_1+B\sum_{k=1}^{N-1}\frac1{k+1}=O(1+\log N).
$$
于是 $e_N\to0$。直接从迭代式得
$$
\|x_k-Tx_k\|\le\|x_k-x_{k+1}\|+\|x_{k+1}-Tx_k\|
\le e_{k+1}+\alpha_kB\longrightarrow0 .
$$
因此每个弱子列极限同样是 $F$ 中一点。这个证明使用了选定锚定序列的准确变化率；不会仅从 $\alpha_k\downarrow0$ 这一点就推出任意权重方案的残差收敛。

## 138.4 Halpern 迭代的强投影收敛

令 $p=P_Fa$，上一章给 $\langle a-p,q-p\rangle\le0$ 对所有 $q\in F$。由上一节有界性与残差趋零，
$$
\limsup_{k\to\infty}\langle a-p,x_{k+1}-p\rangle\le0 .
$$
证明：若上极限为正，取达到正上极限的子列并再取弱收敛子列；其极限 $q\in F$，内积泛函沿之收敛到 $\langle a-p,q-p\rangle\le0$，矛盾。

令 $b=(1-\alpha_k)(Tx_k-p)$，$c=\alpha_k(a-p)$，则 $x_{k+1}-p=b+c$。展开 $\|b+c\|^2=\|b\|^2+2\langle c,b+c\rangle-\|c\|^2$，舍去非正尾项并用非扩张性，有
$$
\begin{aligned}
\|x_{k+1}-p\|^2
&\le(1-\alpha_k)^2\|x_k-p\|^2
+2\alpha_k\langle a-p,x_{k+1}-p\rangle\\
&\le(1-\alpha_k)\|x_k-p\|^2
+\alpha_k b_k,
\quad b_k=2\langle a-p,x_{k+1}-p\rangle .
\end{aligned}
$$
这里 $\limsup b_k\le0$。对任意 $\epsilon>0$，当 $k$ 足够大时 $b_k\le\epsilon$，记 $A_k=\|x_k-p\|^2$，则
$$
A_{k+1}-\epsilon\le(1-\alpha_k)(A_k-\epsilon).
$$
迭代得 $A_N\le\epsilon+\max(0,A_K-\epsilon)\prod_{k=K}^{N-1}(1-\alpha_k)$。由于 $\sum\alpha_k=\infty$ 且 $1-\alpha_k\le e^{-\alpha_k}$，该乘积趋零。令 $\epsilon\downarrow0$，得到 $A_N\to0$，即
$$
\boxed{x_k\to P_Fa\quad\text{于范数}.}
$$
因此这一明确的 Halpern 权重方案可以在同一个非扩张映射中选择指定锚点最近的不动点；而 Mann 平均迭代仅在本章的一般条件下保证弱收敛到某个不动点，选择机制不同。这里没有从强收敛证明提取到投影点的统一范数收敛率；残差变化率并不等同于距离到指定不动点的变化率。

## 习题

<div data-mb-exercise="ch138-ex01">

证明 Mann 迭代的 Fejér 平方下降式和残差单调性，给出末次残差的 $N^{-1/2}$ 上界。

</div>
<div data-mb-exercise="ch138-ex02">

在 $\sum_k\lambda_k(1-\lambda_k)=\infty$ 条件下证明 Mann 迭代全序列弱收敛，特别证明弱聚点唯一。

</div>
<div data-mb-exercise="ch138-ex03">

对 $T(x)=-x$、$H=\mathbb R$，计算固定参数 $\lambda$ 的 Mann 迭代，比较 $\lambda=1,1/2$ 及 $0<\lambda<1$ 的行为。

</div>
<div data-mb-exercise="ch138-ex04">

对 $\alpha_k=1/(k+2)$ 的 Halpern 方案证明有界性、相邻迭代差 $O((1+\log k)/k)$ 和残差趋零。

</div>
<div data-mb-exercise="ch138-ex05">

证明 Halpern 迭代强趋近 $P_Fa$，详细说明弱聚点内积上极限与标量递推的作用。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十八章)
