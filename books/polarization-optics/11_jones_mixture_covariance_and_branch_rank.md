# 第十一章　怎样判断一张 Mueller 表真能由 Jones 分支平均出来

把几片随时间轮换的波片放在探测器之前，读到的可能是一张把偏振球往里压的表。反过来，一张把偏振球映进自身的表却未必能由这样的轮换产生：逐个输入测试，只检查了每个输出是否有效，没有检查所有输入是否服从同一组振幅变换。本章把四个矩阵单位的输出放到一张小矩阵中，给出完整判据，并且从这张矩阵的秩读出至少需要几个非相干 Jones 分支。

## 11.1　把四个输入矩阵单位拼在一起

令 $\Phi$ 是 Hermitian 相干矩阵上的实线性作用，且输出仍为 Hermitian。把一般复矩阵拆成两个 Hermitian 矩阵的和 $X=U+\mathrm iV$，并定义 $\Phi(X)=\Phi(U)+\mathrm i\Phi(V)$，得到唯一的复线性延拓。设 $e_0,e_1$ 为标准基、$E_{ij}=e_i e_j^\dagger$，取输入因子在前、输出因子在后的 $4\times4$ 矩阵
$$
C_\Phi=\sum_{i,j=0}^1 E_{ij}\otimes\Phi(E_{ij}).
$$
它的第 $(i,j)$ 个 $2\times2$ 块恰是 $\Phi(E_{ij})$。由于 $\Phi(X^\dagger)=\Phi(X)^\dagger$，它是 Hermitian。

第六章中的 Jones 混合写成 $\sum_a w_a T_a X T_a^\dagger$，可以把 $\sqrt{w_a}$ 吸收到矩阵 $K_a$ 中。反向，给任意有限组 $K_a$，可选相等的正权重、用同一因子放大各 $T_a$，得到同样的作用。这个代数对应暂时不要求每个独立的 $T_a$ 都不增光；稍后另对**总体输出**添加光强条件。

**定理 11.1。** $\Phi$ 能写成有限非相干分支 $\Phi(X)=\sum_a K_a X K_a^\dagger$，当且仅当 $C_\Phi$ 半正定。非零 $\Phi$ 所需最少分支数等于 $\operatorname{rank}C_\Phi$。

**证明。** 对 $2\times2$ 矩阵 $K$，把两列顺次堆成向量 $v(K)=\sum_i e_i\otimes K e_i$。直接求外积，
$$
v(K)v(K)^\dagger
=\sum_{i,j}E_{ij}\otimes K E_{ij}K^\dagger.
$$
所以分支和给出 $C_\Phi=\sum_a v(K_a)v(K_a)^\dagger\ge0$，秩不超过非零分支数。

反过来，若 $C_\Phi\ge0$，其谱分解写成 $r=\operatorname{rank}C_\Phi$ 个向量外积的和（将正特征值平方根乘入向量）。将每个向量按两列拆成矩阵 $K_a$；比较每个输入块，得 $\Phi(E_{ij})=\sum_a K_a E_{ij}K_a^\dagger$。矩阵单位成基，故作用相同。这个构造用了恰好 $r$ 个分支。$\square$

这样的矩阵有时称为 Choi 矩阵，也可直接当作堆叠 Jones 矩阵的非归一化协方差。例子中，恒等作用只用一个 Jones 矩阵，因此协方差秩一；某些把所有入射偏振变为同一混合态的作用却需要四个。

## 11.2　总强度是另一条可检验约束

记 $\operatorname{Tr}_{\mathrm{out}}$ 为对输出因子取偏迹：把每个 $2\times2$ 块替成其迹。相干矩阵 $J$ 的总强度是 $\operatorname{tr}J$。

**命题 11.2。** 对 Jones 混合，所有入射 $J\ge0$ 满足 $\operatorname{tr}\Phi(J)\le\operatorname{tr}J$，当且仅当 $\operatorname{Tr}_{\mathrm{out}}C_\Phi\le I_2$。若要求恒等的强度而非不增加，便将不等式换成等式。

**证明。** 令 $S=\sum_a K_a^\dagger K_a$，则 $\operatorname{tr}\Phi(J)=\operatorname{tr}(SJ)$。若 $S\le I_2$，不等式对所有 $J\ge0$ 成立；反向取 $J=ww^\dagger$，便得到对任意 $w$ 的二次型条件。输出偏迹的 $(i,j)$ 项为 $\operatorname{tr}\Phi(E_{ij})=\operatorname{tr}(E_{ij}S)=S_{ji}$，即它等于 $S^{\mathsf T}$。转置保持 Hermitian 半正定锥，故结论成立。强度守恒时用同一测试得到 $S=I_2$。$\square$

**例 11.3。** 转置作用 $\Phi(X)=X^{\mathsf T}$ 将每个 $J\ge0$ 送到另一个同迹的半正定矩阵。而 $C_\Phi=\sum_{ij}E_{ij}\otimes E_{ji}$ 是交换两因子的矩阵：它把 $e_i\otimes e_j$ 换为 $e_j\otimes e_i$，在反对称向量 $e_0\otimes e_1-e_1\otimes e_0$ 上特征值为 $-1$。所以它不能由固定 Jones 分支实现，尽管单独检查每个入射的强度和 Stokes 锥都不会发现问题。

## 11.3　习题

<div data-mb-exercise="ch11-ex01">

**1.** 分别求恒等作用 $X\mapsto X$ 与完全去偏振作用 $X\mapsto\operatorname{tr}(X)I_2/2$ 的协方差矩阵与最少 Jones 分支数。

</div>

<div data-mb-exercise="ch11-ex02">

**2.** 令 $K=\operatorname{diag}(1,0)$，求 $X\mapsto KXK^\dagger$ 的协方差和输出偏迹。判断是总强度不增还是总强度恒等，给出达到等号的非零入射。

</div>

<div data-mb-exercise="ch11-ex03">

**3.** 取 $Z=\operatorname{diag}(1,-1)$、$0\le p\le1$。对 $\Phi(X)=pX+(1-p)ZXZ$，求 $C_\Phi$ 的全部非零特征值，并讨论最少分支数如何依赖 $p$。

</div>

<div data-mb-exercise="ch11-ex04">

**4.** 对转置作用，给出对称和反对称子空间的一个显式基，求 $C_\Phi$ 的谱，并验证其输出偏迹等于 $I_2$。解释为何强度恒等的代数条件仍不足以成为 Jones 混合。

</div>

<div data-mb-exercise="ch11-ex05">

**5.** 令固定密度矩阵 $\rho$ 满足 $\rho\ge0,\operatorname{tr}\rho=1$。对 $X\mapsto\operatorname{tr}(X)\rho$，求最少分支数，并用 $\rho$ 的谱分解直接写出一组 Jones 分支。

</div>

[查看本章题解](SOLUTIONS.md#第十一章)
