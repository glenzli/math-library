# 第二百六十二章 TT 张量运算的秩增长、内积收缩与舍入误差传播

张量列车的价值不仅在于储存压缩，还在于求解高维离散问题时可以直接做加法、逐元素乘法或结构化算子作用，而不重建完整数组。精确运算会增加内部秩，必须结合上一章的 rounding 保持计算成本。本章推导典型 TT 运算的核心级公式，再给出反复截断时的整体误差传播界。

## 262.1 加法为什么只增大内部秩

设两个形状相同的 $d\ge2$ 阶实 TT 张量，核心切片分别为 $G_j(i_j)$ 和 $H_j(i_j)$，内部秩分别为 $r_j,s_j$，边界均为1。张量元素是各自切片的连续乘积。对和张量，可以构造首核心、末核心及中间核心

$$
\begin{aligned}
K_1(i_1)&=[G_1(i_1),H_1(i_1)],\\
K_j(i_j)&=\begin{pmatrix}G_j(i_j)&0\\0&H_j(i_j)\end{pmatrix}
\quad(1<j<d),\\
K_d(i_d)&=\begin{pmatrix}G_d(i_d)\\H_d(i_d)\end{pmatrix}.
\end{aligned}
$$

直接把这些切片相乘，因为中间矩阵块对角，不会出现两组原核心混合的交叉项，故结果恰为原张量元素之和。新内部秩至多 $r_j+s_j$。若两个张量同向或存在抵消，实际最小 TT 秩可以更小；这里给出的是可直接构造的一种表示，而非断言所得秩是最小的。标量乘法更简单，只需将任意一个核心整体乘以该标量。

例如若持续累加多项，直接块对角拼接得到的秩上界会随项数线性增长；即使每个加数自身低秩，也不能任由这种表达增长无限进行，应在适当的时机重新正交化并用 rounding 控制表示尺寸。

## 262.2 逐元素积的内部秩乘法

若目标是两个张量对应元素的乘积 $\mathcal C=\mathcal A\odot\mathcal B$，可以取

$$
K_j(i_j)=G_j(i_j)\otimes H_j(i_j) .
$$

利用适合矩阵尺寸的 Kronecker 乘法恒等式 $(P\otimes Q)(R\otimes S)=(PR)\otimes(QS)$，得到

$$
\prod_{j=1}^d K_j(i_j)
=\left(\prod_{j=1}^dG_j(i_j)\right)\otimes
\left(\prod_{j=1}^dH_j(i_j)\right)
=a_{i_1,\ldots,i_d}b_{i_1,\ldots,i_d}.
$$

因为最终两个乘积都是标量，其 Kronecker 积就是普通乘法。所以新内部秩上界为 $r_js_j$，每个物理维度并未改变。重复乘法尤其容易产生内部秩乘法增长，因此直接构造乘积核心之后通常需要立刻控制秩。

这里的逐元素乘法还具有简单的误差传播规则。若 $\mathcal A,\mathcal B$ 的近似为 $\widehat{\mathcal A},\widehat{\mathcal B}$，则

$$
\begin{aligned}
\mathcal A\odot\mathcal B-\widehat{\mathcal A}\odot\widehat{\mathcal B}
&=(\mathcal A-\widehat{\mathcal A})\odot\mathcal B
+\widehat{\mathcal A}\odot(\mathcal B-\widehat{\mathcal B}).
\end{aligned}
$$

定义 $\|\mathcal A\|_\infty$ 为所有元素绝对值的最大值。取 Frobenius 范数得

$$
\|\mathcal A\odot\mathcal B-\widehat{\mathcal A}\odot\widehat{\mathcal B}\|_F
\le\|\mathcal A-\widehat{\mathcal A}\|_F\|\mathcal B\|_\infty
+\|\widehat{\mathcal A}\|_\infty\|\mathcal B-\widehat{\mathcal B}\|_F .
$$

若只有 Frobenius 范数信息，则可用 $\|X\|_\infty\le\|X\|_F$，或者使用 $\|\mathcal B\|_\infty\le\|\widehat{\mathcal B}\|_\infty+\|\mathcal B-\widehat{\mathcal B}\|_F$。任何后续舍入压缩的误差还需要再与该乘积误差相加。

## 262.3 不展开张量也能得到内积与范数

设 $\mathcal A,\mathcal B$ 为同形 TT 张量，希望计算 Frobenius 内积 $\langle\mathcal A,\mathcal B\rangle=\sum_{i_1,\ldots,i_d}a_{i_1,\ldots,i_d}b_{i_1,\ldots,i_d}$。定义一个逐步收缩的小矩阵序列

$$
M_0=(1),\qquad
M_j=\sum_{i_j=1}^{n_j}G_j(i_j)^T M_{j-1}H_j(i_j),
$$

其中 $M_j$ 的尺寸为 $r_j\times s_j$。归纳即可证明：它的每个元素是前 $j$ 个核心沿相同物理指标收缩后，保留两个内部末端指标的内积。到末端 $r_d=s_d=1$ 时，$M_d$ 就是所求完整内积（一个标量）。

特别取 $\mathcal B=\mathcal A$ 可得 $\|\mathcal A\|_F^2=M_d$。若原表示已处于左正交（最后核心除外）的规范，则前面各步给 $M_j=I$，最终范数可直接由最后核心的 Frobenius 范数获得。这样既能在保持压缩表示时计算重构差范数，也能为规范化关系提供独立数值复核。若真实张量仅通过近似得到，内积误差还可由 Cauchy–Schwarz 控制；例如

$$
|\langle\mathcal A,\mathcal B\rangle-
\langle\widehat{\mathcal A},\widehat{\mathcal B}\rangle|
\le\|\mathcal A-\widehat{\mathcal A}\|_F\|\mathcal B\|_F
+\|\widehat{\mathcal A}\|_F\|\mathcal B-\widehat{\mathcal B}\|_F .
$$

这里的收缩公式是精确算术恒等式。若两个张量极接近而通过两个范数平方及内积的差计算差范数，可能发生消去误差；针对小差额的严格认证需要适当的精度预算或直接构造差张量并计算其范数。

## 262.4 结构化线性算子的 TT 作用

设 $\mathcal A$ 的物理维度为 $n_1,\ldots,n_d$，一个线性算子把它映到维度 $m_1,\ldots,m_d$ 的张量。假设该算子的元素按输入及输出指标成对排列，具有矩阵切片的 TT 形式

$$
M_{i_1,\ldots,i_d;k_1,\ldots,k_d}
=F_1(i_1,k_1)\cdots F_d(i_d,k_d),
$$

其中 $F_j(i_j,k_j)$ 的尺寸为 $t_{j-1}\times t_j$，边界为1。输出 $Y=M A$ 的张量元素对全部输入指标 $k_j$ 求和。若 $A$ 的 TT 核心为 $G_j(k_j)$，可令输出核心切片

$$
K_j(i_j)=\sum_{k_j=1}^{n_j}F_j(i_j,k_j)\otimes G_j(k_j) .
$$

将所有 $K_j$ 展开相乘，再交换有限求和次序及使用 Kronecker 乘法恒等式，就得到原始求和中的各项
$(F_1\cdots F_d)(G_1\cdots G_d)$。因此该核心构造精确表示输出张量，内部秩上界为 $t_jr_j$。二阶算子矩阵的巨大整体尺寸被替换为局部连续的核心运算，但仍会产生新的秩乘法增长，需进行 rounding。

## 262.5 重复运算和舍入的整体误差预算

设真实高维迭代为

$$
\mathcal X_{j+1}=\mathcal L_j\mathcal X_j+\mathcal B_j ,
$$

其中 $\|\mathcal L_j\|_{F\to F}\le M_j$，即算子相对于张量 Frobenius 范数的诱导范数不超过 $M_j$。设数值计算使用同一算子及右端，但每步在精确张量运算后舍入：

$$
\widehat{\mathcal X}_{j+1}=
\mathcal R_j(\mathcal L_j\widehat{\mathcal X}_j+\mathcal B_j).
$$

若舍入的实际 Frobenius 误差已由上一章的局部尾部和正交接口验证为至多 $\delta_j$，记 $e_j=\|\widehat{\mathcal X}_j-\mathcal X_j\|_F$，由三角不等式得到

$$
e_{j+1}\le M_j e_j+\delta_j .
$$

迭代展开为

$$
e_k\le\left(\prod_{j=0}^{k-1}M_j\right)e_0+
\sum_{i=0}^{k-1}\left(\prod_{j=i+1}^{k-1}M_j\right)\delta_i,
$$

空乘积定义为1。如果所有 $M_j\le q<1$ 且 $\delta_j\le\delta$，则 $e_k\le q^k e_0+\delta(1-q^k)/(1-q)$。若算子具有放大作用 $M_j>1$，早期舍入误差有可能经过许多后续步骤不断扩大。因而每一次 rounding 虽可在单次正交压缩中将局部尾部平方相加，但**跨多次算子迭代**的误差一般没有同样正交性。它们应以递推的传播因子进行累积，或利用额外的独立结构得到更强界。

例如沿迭代保持相同的局部舍入阈值并不能保证整体误差始终低于该阈值；对于收缩算子，需要预留几何累积因子，对于非收缩算子则应按未来放大预算更精细地选择舍入精度。

## 习题

<div data-mb-exercise="ch262-ex01">

两个四阶 TT 的内部秩分别为 $(2,3,4)$ 与 $(5,2,3)$，物理维度相同。求其加法和逐元素积可直接构造的内部秩上界。为什么实际最小秩可能小于这些上界？

</div>

<div data-mb-exercise="ch262-ex02">

两个二阶张量以 TT 形式表示为 $A=uv^T$、$B=st^T$，各内部秩都为1。证明直接使用核心级 Kronecker 积给出的逐元素积是 $(u\odot s)(v\odot t)^T$，并验证内积收缩给 $\langle A,B\rangle=(u^Ts)(v^Tt)$。

</div>

<div data-mb-exercise="ch262-ex03">

已知 $\|\mathcal A-\widehat{\mathcal A}\|_F\le0.01$、$\|\mathcal B-\widehat{\mathcal B}\|_F\le0.02$、$\|\widehat{\mathcal A}\|_\infty\le3$、$\|\widehat{\mathcal B}\|_\infty\le4$。若再将近似逐元素积进行舍入，误差不超过0.005，求最终乘积张量的真实误差上界。

</div>

<div data-mb-exercise="ch262-ex04">

设某个 TT 算子内部秩为 $(2,4,3)$，所作用的向量 TT 内部秩为 $(5,6,2)$。求精确输出的构造秩上界，解释为何无需形成整体稠密矩阵。

</div>

<div data-mb-exercise="ch262-ex05">

设真实迭代的算子范数上界恒为 $q=0.8$，每步舍入真实误差至多 $10^{-4}$，初始误差为0。求十步后的误差上界及无限步的统一上界。若希望误差始终不超过 $2\cdot10^{-4}$，每一步舍入上界至多应是多少？

</div>

[本章习题解答](SOLUTIONS.md#第二百六十二章)
