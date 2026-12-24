# 第十四章　给混态添上环境，两种状态最多能重合多少

同一份混态可以来自许多不同的联合纯态。把环境的基换掉，系统的约化矩阵不变；但拿两个不同混态比较时，两份环境基是否对齐会显著改变联合向量的重叠。这里先确定到底有多少环境自由度，再做一次明确的奇异值计算：不是随便取两份纯化比较，而是把可能重叠的上界算出来，并在最小允许维数的环境里达到它。

## 14.1　纯化只需要与秩一样多的环境维数

设 $\mathcal H,\mathcal K$ 是有限维复 Hilbert 空间，$\rho$ 是 $\mathcal H$ 上的密度算符。称 $\psi\in\mathcal H\otimes\mathcal K$ 为 $\rho$ 的**纯化**，若 $\psi$ 是单位向量，且 $\operatorname{tr}_{\mathcal K}|\psi\rangle\langle\psi|=\rho$。给 $\mathcal K$ 选正交基 $(f_j)$，写 $\psi=\sum_j\psi_j\otimes f_j$。把这些系数列写成线性算子 $A:\mathcal K\to\mathcal H$，即 $Af_j=\psi_j$。直接计算偏迹得到
$$
\operatorname{tr}_{\mathcal K}|\psi\rangle\langle\psi|=\sum_j|\psi_j\rangle\langle\psi_j|=AA^\dagger.
\tag{14.1}
$$
对另外一个联合向量作同样的列表示 $B$，两向量的内积就是 $\operatorname{tr}(A^\dagger B)$。这个写法固定的是两份状态共用的一组环境坐标，不是说混态本身有一个指定的环境基。

**命题 14.1（最小维数与环境酉自由度）。** 状态 $\rho$ 能在 $\mathcal K$ 中纯化，当且仅当 $\dim\mathcal K\ge\operatorname{rank}\rho$。在同一个允许的 $\mathcal K$ 中，任意两份纯化相差一个仅作用在 $\mathcal K$ 上的酉变换。

**证明。** 式 (14.1) 给 $\operatorname{rank}\rho\le\dim\mathcal K$。反过来，若 $\rho=\sum_i\lambda_i|u_i\rangle\langle u_i|$，其中只列出正特征值，取环境中的一组正交向量 $(v_i)$，则 $\sum_i\sqrt{\lambda_i}\,u_i\otimes v_i$ 是纯化。对于任意纯化，固定同一组系统特征向量并在这一边展开，系数环境向量的 Gram 矩阵由偏迹给定，是以 $\lambda_i$ 为对角元的对角矩阵。零特征值对应的向量都必须为零，非零者除以 $\sqrt{\lambda_i}$ 后正交归一。两份环境正交组之间的对应可以各自扩成基再对齐，从而给一个环境酉变换。即使有重合的特征值，也可从头固定同一组系统特征基，论证不变。$\square$

## 14.2　把重叠改写成奇异值的和

对矩阵 $M$ 记 $\|M\|_1$ 为其奇异值之和。设 $\rho,\sigma$ 是同一系统上的状态，定义本书使用的（不平方）保真度为
$$
F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1.
$$

**定理 14.2（有限维 Uhlmann 公式）。** 只要辅助空间的维数至少是 $\operatorname{rank}\rho,\operatorname{rank}\sigma$ 两者之大，$F(\rho,\sigma)$ 就等于两份纯化向量内积模长的最大值。

**证明。** 把两份纯化表示成式 (14.1) 的 $A,B$。令 $S_\rho=\operatorname{im}\rho$，$S_\sigma=\operatorname{im}\sigma$。由 $AA^\dagger=\rho$，$A$ 的像在 $S_\rho$ 中；在这部分上以 $\sqrt\rho$ 的逆作用，写成 $A=\sqrt\rho\,V$，其中 $VV^\dagger$ 是 $S_\rho$ 上的正交投影，$V^\dagger:S_\rho\to\mathcal K$ 为等距。对 $B=\sqrt\sigma\,W$ 同样有 $W^\dagger:S_\sigma\to\mathcal K$ 等距；两算子在其他系统方向取零。

令 $M=\sqrt\rho\sqrt\sigma$。取 $M$ 只含非零奇异值的分解
$$
M=\sum_j d_j|u_j\rangle\langle v_j|,\quad d_j>0,\quad u_j\in S_\rho,\ v_j\in S_\sigma.
$$
把迹从环境空间循环换到系统空间后得到
$$
\operatorname{tr}(A^\dagger B)=\operatorname{tr}(M W V^\dagger)
=\sum_j d_j\,\langle W^\dagger v_j,V^\dagger u_j\rangle.
$$
每一内积模长至多一，因而总模长至多 $\sum_j d_j$。反过来，在环境中给每个非零奇异值选一个正交归一向量，令 $V^\dagger u_j$ 与 $W^\dagger v_j$ 都取成这个向量；余下两边各自扩成各支撑维数所需的正交组。这一步允许两组额外向量重复使用环境方向，所以不必把环境维数取成两支撑的维数和。现在每个求和内积为一，达到上界。若没有任何正奇异值，上界就是零，任意纯化对已达到它。$\square$

因此 $0\le F\le1$；$F=1$ 恰在两状态相等时成立，因为达到一的两个单位向量只差相位，取偏迹后相同。$F=0$ 恰在两个支撑正交，因为 $\sqrt\rho\sqrt\sigma=0$ 等价于 $S_\sigma\subseteq S_\rho^\perp$。当其中一边为纯态 $|u\rangle\langle u|$，乘积只有至多一条非零奇异值，于是 $F(|u\rangle\langle u|,\sigma)=\sqrt{\langle u,\sigma u\rangle}$。当两边对易时，在共同的谱基写权重为 $p_i,q_i$，可直接得到 $F=\sum_i\sqrt{p_iq_i}$。这两个式子也区分了这里的保真度与它的平方。

## 14.3　同一个通道不会使最大重叠变小

如果 $\Phi$ 是有限维保迹的完全正映射，第八章给出等距表示 $\Phi(\rho)=\operatorname{tr}_{\mathcal E}(J\rho J^\dagger)$。取达到 $F(\rho,\sigma)$ 的两份纯化，给两者共同作用 $J\otimes I$。等距作用保持内积；将原环境与 $\mathcal E$ 一起看作新的环境，这两份向量便是 $\Phi(\rho),\Phi(\sigma)$ 的纯化。因此
$$
F\big(\Phi(\rho),\Phi(\sigma)\big)\ge F(\rho,\sigma).
$$
这里用的是输出上允许的最大值，绝不是说每一种纯化对都达到它。取丢弃子系统的偏迹为例，两份原本正交的联合纯态可以有完全相同的系统边缘，此时最大重叠从零变成一。

关于有限维纯化、Uhlmann 公式和保真度的标准体系，可对照 [John Watrous, *The Theory of Quantum Information*, §3.2](https://cs.uwaterloo.ca/~watrous/TQI/TQI.3.pdf)。下一章用一次有限测量可以产生多大的概率差来度量同一对状态，再把这两把尺子对齐。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 取 $\rho=\operatorname{diag}(1/2,1/3,1/6,0)$。写出最小环境中的一个纯化，并说明旋转环境的前两个基向量之后，为什么系统边缘仍保持原样。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 取两个纯态向量 $u=(1,0)$ 与 $v=(1,i)/\sqrt2$。求其保真度；说明只改变各自的环境向量，是否有可能超过这个数。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 取 $\rho=\operatorname{diag}(3/4,1/4)$，$\sigma=U\rho U^\dagger$，其中 $U$ 是二阶 Hadamard 酉矩阵。借助两个奇异值的平方和与乘积计算保真度，不必显式算出两个奇异值。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 设 $\rho=\operatorname{diag}(1/2,1/2,0)$、$\sigma=\operatorname{diag}(0,1/2,1/2)$。在两维环境中构造达到最大重叠的纯化，说明怎样选择环境向量才不会把共有的系统方向错开。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 取两份正交的 Bell 向量 $(|00\rangle+|11\rangle)/\sqrt2$ 与 $(|00\rangle-|11\rangle)/\sqrt2$。比较它们在联合系统上的保真度及丢弃第二因子之后的保真度，并解释哪个地方出现了严格的不等式。

</div>
