# 第二百七十二章　Hadamard 矩阵、平坦 Fourier 符号与随机行列式：寻找真正达到平方根差异尺度的对象

熵部分着色把行列数相近的矩阵的差异上界压到了平方根尺度，而行列式下界告诉我们，大行列式可以阻止普遍的过小舍入误差。现在来看矩阵与差异之间的这一尺度是否真实：Hadamard 矩阵的行列正交性强到可以算出每组符号的总平方像长度，有些维数还存在让所有行绝对值完全相同的显式符号。另一方面，无需完整的正交设计，随机符号矩阵的行列式二阶矩也能证明大行列式所在的量级并不是偶然的。

## 272.1 Sylvester Hadamard 矩阵的正交结构

固定整数 $k\ge0$，令 $N=2^k$。取行列指标均为 $\mathbb F_2^k$ 的矩阵
$$
 H_{u,v}=(-1)^{u\cdot v}.
$$
由[第 253 章的二元字符正交性](253_hamming_association_scheme_and_krawtchouk_spectrum.md)，
$$
 (HH^{\mathsf T})_{u,w}=\sum_v(-1)^{(u+w)\cdot v}
 =N\mathbf1_{\{u=w\}} .
$$
因此 $HH^{\mathsf T}=NI_N$，从而 $H$ 可逆且 $H^{\mathsf T}H=NI_N$。这类正负一正交矩阵称为 Hadamard 矩阵；这里的二元点积构造是经典 Sylvester 家族。

若 $x\in\{-1,1\}^N$，则
$$
 \|Hx\|_2^2=x^{\mathsf T}H^{\mathsf T}Hx=N\|x\|_2^2=N^2.
$$
由于 $\|Hx\|_2^2\le N\|Hx\|_\infty^2$，必有 $\|Hx\|_\infty\ge\sqrt N$。对所有符号取最小，
$$
 \operatorname{disc}(H)\ge\sqrt N.
 \tag{272.1}
$$
因此[第 270 章](270_iterated_partial_coloring_and_hereditary_rounding.md)平方根尺度的上界，从一般实矩阵的角度不能替换成 $o(\sqrt N)$。

## 272.2 偶数指数时的显式平坦符号

设 $k=2s$，令 $N=2^{2s}$（$s\ge0$）。将二元向量写成两段 $(a,b)$，其中 $a,b\in\mathbb F_2^s$。定义符号向量
$$
 x_{a,b}=(-1)^{a\cdot b}.
$$
对任意行索引 $(u,v)$，矩阵像为
$$
 (Hx)_{u,v}
 =\sum_{a,b}(-1)^{u\cdot a+v\cdot b+a\cdot b}
 =\sum_a(-1)^{u\cdot a}\sum_b(-1)^{(v+a)\cdot b}.
$$
内层字符和在 $a=v$ 时为 $2^s$，在 $a\ne v$ 时为零，因此
$$
 (Hx)_{u,v}=2^s(-1)^{u\cdot v}.
 \tag{272.2}
$$
所有行和绝对值同为 $2^s=\sqrt N$。这种在所有 Fourier 坐标上都有相同绝对值的布尔符号称为平坦 Fourier 符号（其对应布尔函数是一个 bent function 例子）。

结合式 (272.1)，便得到

**定理。** 对长度 $N=2^{2s}$ 的 Sylvester Hadamard 矩阵，普通差异恰为 $\sqrt N$。

若 $k$ 为奇数，则 $\sqrt N$ 不是整数，而每个实际行和为整数，因此至少有严格大于 $\sqrt N$ 的普通差异下界；不能直接在这个情形声称式 (272.2) 达到等号。

## 272.3 真正的零一关联矩阵也达到同阶下界

正负一矩阵不是普通集合族的零一关联矩阵。为了得到零一矩阵，设 $J$ 为 $N$ 阶全一矩阵，构造
$$
 B=(J+H)/2.
$$
其每行均可看成一个集合的关联向量。我们计算其行列式。

设 $e_0$ 为只在零指标坐标为一的标准基向量，$\mathbf1$ 为全一列向量。因为 $H$ 在零列恒为一，$He_0=\mathbf1$，所以
$$
 J+H=H(I+e_0\mathbf1^{\mathsf T}).
$$
矩阵 $I+e_0\mathbf1^{\mathsf T}$ 除第零行外与单位矩阵相同：第零行第一项（零指标处）是二，其余位置为一。利用行列式按这一行展开，所有非零指标的余子式均为零（其余行中的对应行没有其他非零列可用），故它的行列式为二。

由 $HH^{\mathsf T}=NI$，有 $|\det H|=N^{N/2}$。因此
$$
 |\det B|=2^{-N}|\det H|\cdot 2=2^{1-N}N^{N/2}.
 \tag{272.3}
$$
结合[上一章的行列式下界](271_determinant_discrepancy_and_lattice_covering.md)，得到
$$
 \operatorname{herdisc}(B)\ge\frac12|\det B|^{1/N}
 =2^{1/N-2}\sqrt N\ge\frac14\sqrt N.
 \tag{272.4}
$$
这证明在真正的零一集合族关联矩阵中，至少遗传差异也可达到平方根量级。这里使用的是遗传差异下界，不能直接由式 (272.4) 宣布 $B$ 的普通差异达到同一数值。

## 272.4 随机符号矩阵的行列式二阶矩

不仅这些由有限群构造的特殊维数存在大行列式。设 $A$ 为任意正整数 $n$ 阶随机矩阵，各项为独立公平正负一符号。

**定理。**
$$
 \mathbb E\big[(\det A)^2\big]=n!.
 \tag{272.5}
$$

**证明。** 按置换展开两份行列式，
$$
 (\det A)^2=
 \sum_{\pi,\tau\in S_n}\operatorname{sgn}(\pi)\operatorname{sgn}(\tau)
 \prod_{i=1}^n A_{i,\pi(i)}A_{i,\tau(i)} .
$$
当 $\pi=\tau$，每个因子是同一符号的平方，乘积恰为一，置换符号也平方为一，共 $n!$ 项。当 $\pi\ne\tau$，至少存在一行 $i$ 使 $\pi(i)\ne\tau(i)$，此行中的两个不同矩阵元各出现一次，且与其他行所有矩阵元独立，它们的期望均为零。因此该交叉项期望为零。相加得到式 (272.5)。证毕。

由平方平均值至少有一个样本 $A_0$ 满足 $|\det A_0|\ge\sqrt{n!}$。对这个确定的矩阵应用行列式下界，
$$
 \operatorname{herdisc}(A_0)\ge\tfrac12(n!)^{1/(2n)}.
$$
利用 $\ln(n!)\ge\int_1^n\ln x\,dx=n\ln n-n+1$，得 $(n!)^{1/(2n)}\ge\sqrt{n/e}$，从而每个维数 $n$ 均存在正负一矩阵，其遗传差异至少为 $\sqrt{n/e}/2$。这给出存在性而非高概率结论：仅从二阶矩不能断言随机矩阵大概率具有这个行列式大小。

## 习题

<div data-mb-exercise="ch272-ex01">

写出长度四的 Sylvester Hadamard 矩阵（行列顺序均取 $00,01,10,11$），计算 $(u,v)$ 分段的 bent 符号向量及其矩阵像，核对普通差异等于二。

</div>

<div data-mb-exercise="ch272-ex02">

对于 $N=8$ 的 Sylvester Hadamard 矩阵，式 (272.1) 给了怎样的实数下界？利用每行和是八项正负一之和这一事实，将普通差异的下界改成一个整数。

</div>

<div data-mb-exercise="ch272-ex03">

取 $N=4$ 的 Sylvester 矩阵 $H$。写出 $B=(J+H)/2$，用行列式公式计算 $|\det B|$，并说明遗传差异由式 (272.4) 得到的下界与直接从某个单列子矩阵得到的下界有何不同。

</div>

<div data-mb-exercise="ch272-ex04">

设 $n=2$，随机 $2\times2$ 正负一矩阵共有十六种等概率结果。直接计算行列式可能值及其概率，验证二阶矩等于 $2!$。

</div>

<div data-mb-exercise="ch272-ex05">

从 $\mathbb E[(\det A)^2]=n!$ 推出存在一个 $|\det A|\ge\sqrt{n!}$ 的样本，并严格证明该矩阵的遗传差异下界不少于 $\sqrt{n/e}/2$。为什么不能仅由此推出大多数样本也都满足相同下界？

</div>
