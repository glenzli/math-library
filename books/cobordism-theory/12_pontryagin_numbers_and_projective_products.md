# 第十二章　Pontryagin 数与定向配边不变量

第十章从中间维交形式提取签名，第十一章用模二特征数检测非定向边界。现在回到有定向的情形，想保留比模二更细的数量：把切丛复化，取其偶数阶 Chern 类，再把总次数恰好达到流形维数的乘积在基本类上评价。单个低次特征类非零并不能说明不可填，这一步取到顶维的评价才使边界论证闭合。

## 12.1 Pontryagin 类的复化定义

以下统一用有理上同调。对实向量丛 $E$ 置
$$
p_j(E)=(-1)^j c_{2j}(E\otimes_{\mathbb R}\mathbb C)\in H^{4j}(\text{底空间};\mathbb Q),
\qquad p(E)=1+p_1(E)+p_2(E)+\cdots .
$$
所用的 Chern 类工具是标准的自然性、直和公式、线丛共轭变号和分裂原理：可以先在对上同调拉回单射的空间上把复丛拆为线丛，再核对多项式恒等式。本节不重新构造这些工具。

**命题 12.1（有理类的稳定性与乘积）。** $p$ 对拉回自然，对实丛直和相乘，添平凡实丛不变。若复丛 $V$ 的形式 Chern 根为 $x_1,\ldots,x_r$，则将它视为实丛 $V_{\mathbb R}$ 时，
$$
p(V_{\mathbb R})=\prod_{a=1}^r(1+x_a^2).
\tag{12.1}
$$

**证明。** 复化与拉回、直和可交换。复化丛与其复共轭同构；由线丛上 $c_1$ 共轭变号和分裂原理，$c_j(\overline V)=(-1)^j c_j(V)$，故复化丛的奇数阶 Chern 类为二挠，在这里的有理系数下消失。于是直和公式在偶数阶只剩偶数乘偶数，乘上 $(-1)^j$ 后恰是 Pontryagin 总类的乘法公式。平凡丛的总类为一。最后 $(V_{\mathbb R})_{\mathbb C}\cong V\oplus\overline V$，成对的根 $x_a,-x_a$ 给 $1-x_a^2$；按定义给每个 $c_{2j}$ 乘 $(-1)^j$，得到 (12.1)。有理系数在消掉二挠时已经用过，不能把本证明不加改动地当作整数直和公式的证明。

## 12.2 定向边界上的 Pontryagin 数

对闭定向 $4k$ 维流形 $M$，若正整数列 $(j_1,\ldots,j_r)$ 满足 $j_1+\cdots+j_r=k$，定义
$$
p_{j_1,\ldots,j_r}[M]
=\big\langle p_{j_1}(TM)\smile\cdots\smile p_{j_r}(TM),[M]\big\rangle .
\tag{12.2}
$$

**定理 12.2（Pontryagin 数是定向配边不变量）。** 对任意上述次数列表，若 $M$ 是紧定向光滑 $(4k+1)$ 维流形 $W$ 的整个定向边界，则 $p_{j_1,\ldots,j_r}[M]=0$。这些数因而给出从 $\Omega_{4k}^{\mathrm{SO}}$ 到 $\mathbb Q$ 的群同态。

**证明。** 设 $i:M\hookrightarrow W$。边界外法向平凡实线丛给 $i^*TW\cong TM\oplus\underline{\mathbb R}$。由命题 12.1 的自然性及稳定性，被评价的类就是 $i^*$ 拉回 $W$ 上相同的切丛特征类乘积。相对基本类 $[W,M]$ 在长正合列的连接映射下变成整个定向边界的基本类 $[M]$，所以 $i_*[M]=0$ 于 $H_{4k}(W;\mathbb Q)$。拉回与推前的配对公式遂给零。取不交并时按分支求和，反向时基本类变号，故配边两端的数相同，且定义了同态。

零的是顶维评价，不是断言边界上所有 Pontryagin 类都逐个消失。证明也要求用整个边界的诱导定向；只选其中一个分支，不能用 $i_*[M]=0$。

## 12.3 复射影空间与乘积的特征数

设 $L$ 为 $\mathbb{CP}^m$ 上的重言复线丛，$x=c_1(L^*)$。在一条复直线 $\ell\subset\mathbb C^{m+1}$ 处，邻近直线可用 $\ell$ 到其补空间的图来表示，故复切空间自然是 $\operatorname{Hom}(\ell,\mathbb C^{m+1}/\ell)$。将这套写法放到整空间，从 $0\to L\to\underline{\mathbb C}^{m+1}\to\underline{\mathbb C}^{m+1}/L\to0$ 取 $\operatorname{Hom}(L,-)$，得
$$
0\longrightarrow\underline{\mathbb C}\longrightarrow(L^*)^{\oplus(m+1)}
\longrightarrow T\mathbb{CP}^m\longrightarrow0.
$$
用 Hermitian 度量可分裂这个向量丛的正合列，不要求它全纯分裂。于是 (12.1) 给
$$
p(T\mathbb{CP}^m)=(1+x^2)^{m+1}.
\tag{12.3}
$$
这里 $T\mathbb{CP}^m$ 按实切丛取 Pontryagin 类。$x$ 是复超平面的 Poincaré 对偶：取一条线性泛函在重言线上的限制，给 $L^*$ 的一个与零截面横截的截面，零集就是该超平面。连续相交 $j$ 个一般超平面给 $\mathbb{CP}^{m-j}$；特别在复定向下 $\int x^m=1$，高于 $m$ 的幂为零。每个偶维只一个胞腔、没有奇维胞腔，故这些幂已生成整个有理上同调。

对两个射影空间的乘积，切丛分成两因子切丛的拉回和，总类相乘；顶维配对只取 $x^m y^n$ 的系数，因为乘积定向下此项评价为一。如此可明确区分一个 Pontryagin 类、它的杯积以及杯积转成的数。下一章会用同样的乘积计算构造一个签名为零、却不能定向填充的八维例子。

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 对 $M=\mathbb{CP}^2\times S^4$，说明 $p_1(TM)$ 非零、八维 Pontryagin 数全零，并指出一个显式填充。这样三个陈述为何不矛盾？

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 求 $\mathbb{CP}^3$ 的 $p_1,p_2$。为什么 $p_1$ 非零不等于有一个非零的 Pontryagin 数？

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 计算复定向 $\mathbb{CP}^6$ 的全部十二维 Pontryagin 数，再说明反向后哪些地方改了符号。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 从球面嵌入的外法向出发，直接证明 $TS^n$ 的正次数 Pontryagin 类全为零（$n\ge1$）。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 在 $\mathbb{CP}^4$ 上令 $V=L^*\oplus L\oplus\underline{\mathbb C}$，求 $p_1(V_{\mathbb R})$ 与 $p_2(V_{\mathbb R})$，并解释为何这里的顶维评价不应被记成流形的切丛 Pontryagin 数。

</div>

[本章习题解答](SOLUTIONS.md#第十二章)
