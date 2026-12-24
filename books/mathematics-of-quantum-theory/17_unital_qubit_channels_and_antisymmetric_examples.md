# 第十七章　量子位的幺正混合和高维反对称反例

如果一个通道同时保迹、也把单位矩阵留在原处，是否能说它只是从几种幺正动作中随机挑了一种？这样的解释在二维会意外地成立：两端各旋转一次，就能把问题化成三个实数的符号。到了三维，同样的解释会失败。反例不仅不等于某个幺正动作，甚至它的 Choi 支撑里根本没有任何一个幺正方向。

## 17.1 量子位的保单位通道归约成对角形

在 $M_d$ 上称 $\Phi$ 保单位，若 $\Phi(I_d)=I_d$。幺正共轭记 $\operatorname{Ad}_U(A)=UAU^\dagger$；它们的有限凸组合称为幺正混合。在二维用 $I,\sigma_x,\sigma_y,\sigma_z$ 作 Hermitian 实基，其中 $\sigma_x,\sigma_y,\sigma_z$ 为 Pauli 矩阵。保迹通道把实的无迹自伴空间送到自身；若还保单位，则全部作用由一个实矩阵 $T$ 决定：
$$
\Phi(v\cdot\sigma)=(Tv)\cdot\sigma,\qquad v\in\mathbb R^3.
$$

**引理 17.1（两端旋转化成带符号的实对角矩阵）。** 对这样的 $\Phi$，在输入、输出各合成一次幺正共轭，可以使 $T$ 成为实对角矩阵；对角元可带负号。

**证明。** 实奇异值分解给 $T=L\Sigma R^{\mathsf T}$，其中 $L,R$ 正交、$\Sigma$ 非负对角。若 $L$ 或 $R$ 的行列式为负，就各改一列的符号，将相应负号移到对角阵上。于是写成 $T=R_{\rm out} D R_{\rm in}^{\mathsf T}$，两侧均在 $\mathrm{SO}(3)$，而 $D$ 实对角。

任一三阶实正交矩阵行列式为一时，都有特征值一：非实特征值成共轭对，实特征值只可能为正负一且其积为一。取一个单位不动向量 $n$，它的正交平面的限制是二维旋转，设转角 $\theta$。取 $U=\cos(\theta/2)I-i\sin(\theta/2)n\cdot\sigma$。由 Pauli 乘法 $(v\cdot\sigma)(w\cdot\sigma)=(v\cdot w)I+i(v\times w)\cdot\sigma$，算得 $U$ 幺正，且
$$
U(v\cdot\sigma)U^\dagger
=\bigl(v\cos\theta+(n\times v)\sin\theta+n(n\cdot v)(1-\cos\theta)\bigr)\cdot\sigma.
$$
括号内就是该旋转。因此输入合成 $R_{\rm in}$ 对应的共轭、输出合成 $R_{\rm out}^{-1}$ 对应的共轭，得到对角 $D$，完成归约。额外的符号不能任意丢掉，因为反射不是这种三维旋转。

**定理 17.2（保单位的量子位通道都是幺正混合）。** 若 $D=\operatorname{diag}(d_x,d_y,d_z)$ 是归约后的实对角阵，定义
$$
\begin{aligned}
p_0&=(1+d_x+d_y+d_z)/4,& p_x&=(1+d_x-d_y-d_z)/4,\\
p_y&=(1-d_x+d_y-d_z)/4,& p_z&=(1-d_x-d_y+d_z)/4.
\end{aligned}
\tag{17.1}
$$
则对应保迹、保单位的对角映射完全正，当且仅当这四个数都非负。作为保单位通道集合的极端点，量子位通道恰为单个幺正共轭。

**证明。** 记 $\sigma_0=I$。对角映射在 $I,\sigma_x,\sigma_y,\sigma_z$ 上的取值，恰与 $\sum_{\nu\in\{0,x,y,z\}}p_\nu\operatorname{Ad}_{\sigma_\nu}$ 相同：每个非平凡 Pauli 保持自己那一轴的符号，翻转另外两轴，解这四个线性式得到（17.1）。即使系数为负，这仍是作为线性映射的等式。按照第七章的向量化，四个 $\sigma_\nu$ 给出四个互相正交、平方范数均为二的 Choi 方向；因此 Choi 特征值恰为 $2p_\nu$，完全正等价于 $p_\nu\ge0$。四数相加为一，即得到幺正混合；把两端共轭还原，只是把每个幺正矩阵各自改成另一份幺正矩阵。

单个幺正共轭 Choi 秩一，故由[第十六章](16_choi_support_faces_and_extreme_channels.md)在所有保迹通道里都极端。反过来，保单位通道若不是单个幺正共轭，刚得到的表示必含至少两种不同的幺正共轭，因而不是保单位凸集的极端点。关于二维一般保迹通道的规范形，可读 [Ruskai、Szarek 与 Werner 的原始论文](https://www.sciencedirect.com/science/article/pii/S002437950100547X)。

## 17.2 反对称支撑读出奇偶维数的差别

对 $d\ge2$ 在固定正交基定义
$$
\Psi_d(A)=\frac{\operatorname{tr}(A)I_d-A^{\mathsf T}}{d-1}.
\tag{17.2}
$$
其 Choi 矩阵为 $(I_{d^2}-F)/(d-1)$，其中 $F(e_i\otimes e_j)=e_j\otimes e_i$：迹项给单位矩阵，转置项给交换算符。它正半定，故完全正；从（17.2）也直接看出保迹且保单位。写 $B_{ij}=E_{ij}-E_{ji}$（$i<j$）；它们的向量化除比例外正是反对称子空间的一组正交基，所以 $\{B_{ij}/\sqrt{d-1}\}$ 是最小 Kraus 列，秩为 $d(d-1)/2$。

**命题 17.3（这族通道恰在偶数维时是幺正混合）。** 当 $d$ 为奇数，$\Psi_d$ 不可能是幺正混合；当 $d$ 为偶数，存在明确的有限幺正混合表示。

**证明。** 若是幺正混合，每个正权项的 Choi 方向都必须落在 $\Psi_d$ 的 Choi 支撑内，理由与引理 16.1 中的正性论证相同。该支撑对应所有满足 $A^{\mathsf T}=-A$ 的矩阵 $A$。奇数维时，$\det A=\det(A^{\mathsf T})=(-1)^d\det A$，故每个这样的矩阵均不可逆，不可能是幺正矩阵，矛盾。

偶数维时，将 $d$ 个坐标均匀随机分成不相交的无序对组成的完全匹配 $\mathcal M$；每一对 $(i,j)$ 再独立取等概率符号 $\epsilon_{ij}\in\{-1,1\}$。令 $U=\sum_{(i,j)\in\mathcal M,\ i<j}\epsilon_{ij}B_{ij}$。它在每个二维坐标块上都是带符号的九十度旋转，因此幺正。固定匹配，平均各符号后，展开 $UAU^\dagger$ 的不同坐标对的交叉项全消失，留下 $\sum_{(i,j)\in\mathcal M}B_{ij}AB_{ij}^\dagger$。给定坐标 $i$，在均匀匹配中它的搭档均匀分布于另外 $d-1$ 个坐标，故每个无序对的出现概率都是 $1/(d-1)$。再平均匹配，恰得到（17.2）的 Kraus 和。

**例 17.4（三维反例不只是凸集内的位置偏了一点）。** $d=3$ 时可选 $B_i$ 令它作用为 $v\mapsto e_i\times v$，在复向量上复线性延拓。这三个矩阵只是在 $B_{12},B_{13},B_{23}$ 中重排并改符号。向量三重积给
$$
 B_i^\dagger B_j=\delta_{ij}I_3-E_{ji}.
$$
六个非对角项占据不同矩阵单位；三条对角项独立，因为若 $\sum_i c_i(I_3-E_{ii})=0$，则 $\sum_i c_i=c_j$ 对所有 $j$，求和迫使三数皆零。乘上 Kraus 归一化只改变共同非零倍数。因此按定理 16.3，$\Psi_3$ 甚至在所有保迹通道里都是极端点，而不只是保单位子集中极端。反对称通道可见 [Werner 与 Holevo 的原始论文](https://arxiv.org/abs/quant-ph/0203003)。这里研究的是它的有限矩阵凸几何，不需要更一般的量子通道分类。

## 习题

<div data-mb-exercise="ch17-ex01">

设一个量子位保迹保单位映射在 Bloch 坐标上的对角阵为 $\operatorname{diag}(3/5,1/5,-1/5)$。求幺正混合权重，以及任意幺正混合至少要用几个非零权项。

</div>

<div data-mb-exercise="ch17-ex02">

考察 $D=\operatorname{diag}(t,t,0)$，$t$ 为实数。分别求它把 Bloch 球送入自身及它完全正的参数范围，指出完全正区间两端的 Choi 秩。

</div>

<div data-mb-exercise="ch17-ex03">

令 $T=\tfrac12\begin{pmatrix}0&-1&0\\1&0&0\\0&0&0\end{pmatrix}$。不先求完整 Choi 矩阵，直接写出对应量子位通道的幺正混合表示。

</div>

<div data-mb-exercise="ch17-ex04">

对 $d=4$ 的反对称通道，给出恰好六个幺正共轭的等权表示，并证明这个项数不能再少。

</div>

<div data-mb-exercise="ch17-ex05">

求 $\Psi_d^2$ 的显式表达。证明即使在奇数维里 $\Psi_d$ 不是幺正混合，它与自己复合却是幺正混合。

</div>
