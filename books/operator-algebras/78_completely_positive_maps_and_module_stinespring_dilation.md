# 第七十八章　完全正映射怎样在 Hilbert 模中恢复乘法表示

普通 Stinespring 定理将一个完全正映射看成较大 Hilbert 空间中表示的压缩。但如果映射的值本身是代数上的模算子，我们希望扩张后的空间仍保留那个基础代数的右作用，而不是选择一份具体 Hilbert 空间表示之后丢失它。为此可以从形式张量构造代数值半内积：完全正性正好保证任意有限张量和的自内积为正，而较大空间上的乘法则由原代数的左作用给出。本章证明这一构造的完备性、伴随关系与最小性，并解释为什么仅有正性不足。

## 78.1　代数值正性产生真正的扩张模

设 $\mathcal A,B$ 为非零含幺 $C^*$ 代数，$F$ 为非零 Hilbert $B$ 模。设 $\Phi:\mathcal A\to\mathcal L(F)$ 是复线性的完全正映射，即对任意 $n$，逐元素放大的映射 $\Phi^{(n)}:M_n(\mathcal A)\to M_n(\mathcal L(F))$ 保持正性。用 $\mathcal L(F)$ 的算子范数给值域取范数。正线性映射保持伴随，因为自伴元素是两个正元素的差，再按实部与虚部分解一般元素。

在代数张量积 $\mathcal A\odot_{\mathbb C}F$ 上定义右模作用 $(a\otimes x)b=a\otimes(xb)$，以及半内积
$$
\left\langle\sum_i a_i\otimes x_i,\ \sum_j b_j\otimes y_j\right\rangle
=\sum_{i,j}\langle x_i,\Phi(a_i^*b_j)y_j\rangle_B.
$$
其对张量关系为良定义，原因是两边均对第一份张量反线性、对第二份线性，且尊重复标量的张量平衡；右模性来自各 $\Phi(c)$ 是右模线性算子。

**命题 78.1（GNS 型半内积为正）。** 上述半内积具有非负自内积，并可按零范数商掉得到一个预 Hilbert $B$ 模。

**证明。** 写 $z=\sum_{i=1}^n a_i\otimes x_i$。矩阵 $G=(a_i^*a_j)$ 是行 $(a_1,\ldots,a_n)$ 的正平方，故 $G\ge0$。完全正性给出 $M=(\Phi(a_i^*a_j))\ge0$。矩阵代数 $M_n(\mathcal L(F))$ 左乘作用于有限直和 $F^n$，是星同态：有限坐标范数界保证有界性，逐项内积计算给出伴随为矩阵共轭转置，所以正元 $M$ 的像为正算子。于是
$$
\langle z,z\rangle=\langle (x_i),M(x_i)\rangle_{F^n}\ge0,
$$
最后一式可以借助 $M^{1/2}$ 的作用写成自内积的形式。

对可能退化的正半内积，[第六十八章](68_hilbert_cstar_modules_and_adjointable_operators.md)命题 68.1 的正则化论证仍成立，它只使用正性而未使用正定性。由此若 $\langle z,z\rangle=0$，则 $\langle z,w\rangle=0$ 对每个 $w$ 成立。零范数集合 $N$ 因而为线性子模，且商上的内积独立于代表元并正定。商按诱导的范数完备化得到 Hilbert $B$ 模 $E_\Phi$。内积和右模作用均由其范数界延拓到完备化。

## 78.2　乘法作用与压缩算子

**定理 78.2（Hilbert 模 Stinespring 扩张）。** 存在 Hilbert $B$ 模 $E_\Phi$、含幺星同态 $\pi:\mathcal A\to\mathcal L(E_\Phi)$ 和可伴随 $V:F\to E_\Phi$，使
$$
\Phi(a)=V^*\pi(a)V .
$$
并可取 $E_\Phi=\overline{\operatorname{span}}\{\pi(a)Vx:a\in\mathcal A,x\in F\}$。这里 $\Phi=0$ 时允许 $E_\Phi=0$，零模恒等算子为零。

**证明。** 先在形式张量上定义 $\pi(c)(a\otimes x)=(ca)\otimes x$。对任意 $z=\sum_i a_i\otimes x_i$，矩阵
$$
\bigl(a_i^*(\|c\|^2 1-c^*c)a_j\bigr)_{i,j}\ge0
$$
因为中间正元可取正平方根，整张矩阵是相应行的正平方。由同一完全正性和正块算子论证，得到
$$
\langle\pi(c)z,\pi(c)z\rangle
\le\|c\|^2\langle z,z\rangle.
$$
故它保留零范数子模，并以范数界延拓到完备化。对形式张量计算 $\langle\pi(c)z,w\rangle=\langle z,\pi(c^*)w\rangle$，得可伴随；乘法、线性和含幺性均在稠密张量上成立后延拓，所以 $\pi$ 是星表示。

令 $Vx=[1\otimes x]$。有 $\langle Vx,Vx\rangle=\langle x,\Phi(1)x\rangle$，所以 $\|Vx\|\le\|\Phi(1)\|^{1/2}\|x\|$。在形式张量上令
$$
W\left(\sum_i a_i\otimes x_i\right)=\sum_i\Phi(a_i)x_i.
$$
由半内积的定义，$\langle V y,z\rangle=\langle y,Wz\rangle$ 对任意 $y\in F$ 成立。利用 68.2 节的模向量范数公式，
$$
\|Wz\|=\sup_{\|y\|\le1}\|\langle y,Wz\rangle\|
\le\|V\|\|z\|.
$$
所以 $W$ 对零范数代表元消失，延拓为有界右模同态，且恰是 $V^*$。于是 $V^*\pi(a)Vx=\Phi(a)x$。最后每个张量 $[a\otimes x]=\pi(a)Vx$，张量有限和在构造的 $E_\Phi$ 中稠密，所以扩张满足所述最小性。

反过来，任何此形状的压缩都完全正：对正的 $[a_{ij}]\in M_n(\mathcal A)$，矩阵表示的像为 $[\pi(a_{ij})]\ge0$，而 $\Phi^{(n)}([a_{ij}])$ 就是通过对角算子 $\operatorname{diag}(V,\ldots,V)$ 的压缩，故正。

结合不同模间算子的 $C^*$ 恒等式（见 72.1 节），有
$$
\|V\|^2=\|V^*V\|=\|\Phi(1)\|,\qquad
\|\Phi(a)\|\le\|\Phi(1)\|\|a\|.
$$
在 $a=1$ 上取值给出 $\|\Phi\|=\|\Phi(1)\|$。若 $\Phi$ 含幺，则 $V^*V=1_F$，即 $V$ 是可伴随等距嵌入。

## 78.3　最小扩张的唯一性与标量模特例

**命题 78.3（最小扩张唯一）。** 若 $(E_1,\pi_1,V_1)$、$(E_2,\pi_2,V_2)$ 都满足定理 78.2 的压缩式与稠密张成条件，则存在唯一酉模同构 $U:E_1\to E_2$，满足 $UV_1=V_2$ 且 $U\pi_1(a)=\pi_2(a)U$。

**证明。** 在有限线性和上尝试定义
$$
U\left(\sum_i\pi_1(a_i)V_1x_i\right)=\sum_i\pi_2(a_i)V_2x_i.
$$
对两份这样的和，其内积在第 $j$ 套扩张中等于
$$
\sum_{i,\ell}\langle x_i,V_j^*\pi_j(a_i^*b_\ell)V_jy_\ell\rangle
=\sum_{i,\ell}\langle x_i,\Phi(a_i^*b_\ell)y_\ell\rangle.
$$
故两边内积完全一致；特别地零向量送到零向量，映射良定义且保持内积。由最小性，定义域与像都稠密，延拓为满射内积保持模映射，即酉模同构（逆为伴随）。在生成向量上检查两个交织式，延拓得到全部结论；任何满足这两个式子的映射在生成向量上都与它一致，故唯一。若只假定某一扩张不是最小，上面的等距映射只到其闭循环子模，本章不声称这个子模必有正交补。

当 $F=B$ 是标准模时，$\mathcal L(B)$ 与 $B$ 自然星同构（命题 68.4 的 $n=1$ 情形），故 $\Phi:\mathcal A\to B$ 自身也可用上述构造。记 $\xi=V1_B\in E_\Phi$，则 $V(b)=\xi b$，压缩式变成
$$
\Phi(a)=\langle \xi,\pi(a)\xi\rangle_B,\qquad
E_\Phi=\overline{\operatorname{span}}\{\pi(a)\xi b:a\in\mathcal A,b\in B\}.
$$
这就是保留代数值内积的循环表示。下一章将用两个这样的循环模来解释完全正映射的复合。

## 习题

[查看本章题解](SOLUTIONS.md#第七十八章)

<div data-mb-exercise="ch78-ex01">

**练习 78.1（标量域的正映射）。** 给任意 $b\in\mathcal L(F)$、$b\ge0$，定义 $\Phi:\mathbb C\to\mathcal L(F)$ 为 $\Phi(\lambda)=\lambda b$。证明完全正，并将其最小扩张模具体识别为 $\overline{b^{1/2}F}$，给出 $V$ 和伴随。

</div>

<div data-mb-exercise="ch78-ex02">

**练习 78.2（单位映射不需要扩张）。** 对 $\Phi:\mathcal A\to\mathcal A$ 为恒等映射，构造 78.3 节所述的循环模并识别为标准模 $\mathcal A$，求 $\xi$ 和 $\pi$。

</div>

<div data-mb-exercise="ch78-ex03">

**练习 78.3（矩阵向量态的最小空间）。** 令 $\Phi:M_2(\mathbb C)\to\mathbb C$，$\Phi(a)=\langle e_1,a e_1\rangle$。证明它完全正，并将其最小扩张识别为 $\mathbb C^2$，写出压缩向量。

</div>

<div data-mb-exercise="ch78-ex04">

**练习 78.4（非完全正映射的半内积失败）。** 取转置映射 $\Phi:M_2(\mathbb C)\to M_2(\mathbb C)$。证明它正但非完全正，具体找到一张 $2\times2$ 块正矩阵被逐块转置后变为非正；再说明定理 78.2 不适用于它。

</div>

<div data-mb-exercise="ch78-ex05">

**练习 78.5（多个压缩之和）。** 令 $V_j:F\to E_j$ 为有限族可伴随算子，$\pi_j:\mathcal A\to\mathcal L(E_j)$ 为含幺星表示。证明 $\sum_j V_j^*\pi_j(a)V_j$ 完全正，给出一个扩张及它作为线性映射的范数。

</div>
