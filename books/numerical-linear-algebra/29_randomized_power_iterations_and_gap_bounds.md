# 第二十九章　把小奇异值多压几次：随机幂迭代的利弊

一次高斯值域测试已经能给出平均 Frobenius 误差保证。但如果矩阵在目标秩附近只有很小的奇异值衰减，随机向量的尾部也可能占据较宽的方向。多做几次数学上的幂迭代可以拉大主要方向和次要方向的相对权重。它的效果究竟取决于原矩阵的谱间隙，还是即使没有间隙也能得到有用的保证？本章把这两种结论分开推导：一个利用前后奇异值比来控制近似的平方能量；另一个只要求适当的随机值域，在谱范数中给出无需假设间隙的上界。

## 29.1 为什么先对测试结果幂化，而不是改变目标矩阵

沿用第二十八章的 SVD、目标秩 $k$ 与两块测试矩阵 $\Omega_1,\Omega_2$。对整数 $q\ge0$ 定义
$$
 Y_q=(AA^T)^q A\Omega=U\Sigma^{2q+1}V^T\Omega,\qquad
 P_q=Q_q Q_q^T,
$$
其中 $Q_q$ 是 $Y_q$ 值域的正交归一基。我们仍然拟近似 $A$ 本身而非其幂，幂化只用于构造候选值域。若 $\sigma_k>0$、$\Omega_1$ 满行秩，则
$$
 Y_q\Omega_1^\dagger \Sigma_1^{-(2q+1)}
       =U\begin{pmatrix} I_k\\F_q \end{pmatrix},
 \qquad F_q=\Sigma_2^{2q+1}\Omega_2\Omega_1^\dagger\Sigma_1^{-(2q+1)} .
$$
因此该值域至少包含一个图子空间，其在前 $k$ 个奇异坐标上的投影是恒等，尾部偏移由 $F_q$ 记录。不必假定 $Y_q$ 整个值域的维数恰好为 $k$。

**定理 29.1（带间隙的确定性 Frobenius 误差）。** 在上述条件下，
$$
 \|(I-P_q)A\|_F^2\le \|\Sigma_2\|_F^2+
     \|\Sigma_2^{2q+1}\Omega_2\Omega_1^\dagger\Sigma_1^{-2q}\|_F^2 .
$$
秩至多 $k$ 的压缩近似 $\widehat A_q=Q_q(Q_q^TA)_k$ 的 Frobenius 误差同样满足此上界。若 $\operatorname{rank}A< k$，且 $\Omega_1$ 满行秩，则这些误差都为零，无需假设 $\sigma_k>0$。

**证明。** 在图子空间的基上乘 $\Sigma_1$，便构造出
$$
 Z_q=Y_q\Omega_1^\dagger\Sigma_1^{-2q}\begin{pmatrix}I_k&0\end{pmatrix}V^T .
$$
它的列属于 $Y_q$ 的值域，且秩不超过 $k$。展开差矩阵得
$$
 A-Z_q=U\begin{pmatrix}
              0&0\\
              -\Sigma_2^{2q+1}\Omega_2\Omega_1^\dagger\Sigma_1^{-2q}&\Sigma_2
                \end{pmatrix}V^T .
$$
两个非零块的 Frobenius 范数平方之和正是上界。左乘正交投影 $I-P_q$ 不会增加这一范数；另一方面，第二十八章已经证明，压缩后截断 SVD 得到的近似不比任何同值域、秩至多 $k$ 的候选差，所以两条结论都成立。若 $\operatorname{rank}A<k$，则 $\Sigma_2=0$。对幂化矩阵直接应用定理 28.1 的零尾量结论，知其值域已被 $Y_q$ 捕获。幂化矩阵和 $A$ 具有完全相同的值域（正奇异值仍为正），故原问题误差也为零。

特别地，若 $\sigma_{k+1}<\sigma_k$，令 $\gamma=\sigma_{k+1}/\sigma_k<1$，则尾块有确定性估计
$$
 \|\Sigma_2^{2q+1}\Omega_2\Omega_1^\dagger\Sigma_1^{-2q}\|_F
 \le \gamma^{2q}\|\Sigma_2\Omega_2\Omega_1^\dagger\|_F .
$$
这是由左右乘相应对角块的谱范数界得出的，表现的是对额外误差的衰减，而不是声称秩 $k$ 的最佳误差 $\|\Sigma_2\|_F$ 也会随幂次数消失。

## 29.2 高斯抽样下可以更细地读每个奇异值

仍取 $\Omega$ 的元素独立标准实高斯，超采样数 $p=\ell-k\ge2$。

**定理 29.2（幂迭代后的期望平方界）。** 若 $\sigma_k>0$，则范围误差平方及秩 $k$ 压缩近似误差平方的期望都至多为
$$
 \tau_k^2+
  \frac1{p-1}
       \left(\sum_{j>k}\sigma_j^{4q+2}\right)
       \left(\sum_{i\le k}\sigma_i^{-4q}\right),
 \qquad \tau_k^2=\sum_{j>k}\sigma_j^2.
$$
用奇异值比值 $\gamma=\sigma_{k+1}/\sigma_k\le1$ 可进一步上估计（对 $q=0$ 约定 $\gamma^0=1$）：
$$
 \tau_k^2\left(1+\frac{k}{p-1}\gamma^{4q}\right) .
$$

**证明。** 固定 $\Omega_1$，把 $C=\Omega_1^\dagger\Sigma_1^{-2q}$ 看作确定矩阵。$\Omega_2$ 的独立高斯行与第二十八章相同，故
$$
 \mathbb E[\|\Sigma_2^{2q+1}\Omega_2 C\|_F^2\mid\Omega_1]
      =\|\Sigma_2^{2q+1}\|_F^2\|C\|_F^2 .
$$
现在
$$
 \|C\|_F^2
 =\operatorname{Tr}\bigl(\Sigma_1^{-2q}
                  (\Omega_1\Omega_1^T)^{-1}\Sigma_1^{-2q}\bigr)
 =\sum_{i\le k}\sigma_i^{-4q}[(\Omega_1\Omega_1^T)^{-1}]_{ii}.
$$
第二十八章的条件 Schur 补证明已经给出每一个逆对角元的期望 $1/(p-1)$，因此再取期望得第一式。若要使用简化谱间隙界，$\sum_{j>k}\sigma_j^{4q+2}\le\sigma_{k+1}^{4q}\tau_k^2$ 且 $\sum_{i\le k}\sigma_i^{-4q}\le k\sigma_k^{-4q}$，当 $q=0$ 时直接回到第二十八章的系数。若全部尾奇异值为零，原矩阵本就是低秩，定理 29.1 已给误差为零。

这说明，高次幂有时能降低平均误差中的额外部分，但效益依赖于具体的奇异值分布。若 $\gamma$ 极接近一，简化界并不承诺几次迭代就会显著改善。

## 29.3 没有谱间隙，也可用幂法降低误差上界的次方

**引理 29.3（投影与正算子的幂）。** 对任意正交投影 $P$，整数 $q\ge0$，
$$
 \|(I-P)A\|_2^{2q+1}\le
        \|(I-P)(AA^T)^q A\|_2 .
$$

**证明。** 设 $L=I-P$、$H=AA^T$ 为对称半正定矩阵。若 $L=0$，两边都是零；否则由对称正矩阵的 Rayleigh 商，
$$
 \|LA\|_2^2=\sup_{\substack{\|v\|_2=1\\v\in\operatorname{ran}L}} v^THv .
$$
对任意单位向量 $v$，将其在 $H$ 的正交本征基上展开，系数模平方组成总和为一的非负权。由实函数 $t\mapsto t^{2q+1}$ 在 $t\ge0$ 凸，Jensen 不等式给 $(v^THv)^{2q+1}\le v^TH^{2q+1}v$。在 $L$ 值域的所有单位向量上取上确界，右侧为 $\|L H^q A\|_2^2$。取平方根即证。

**定理 29.4（无需谱间隙的谱误差界）。** 只需假定 $\Omega_1$ 满行秩，便有
$$
 \|(I-P_q)A\|_2
 \le\sigma_{k+1}\bigl(1+\|\Omega_2\Omega_1^\dagger\|_2^2\bigr)^{1/(4q+2)} .
$$
这条界针对值域投影误差；它本身不陈述截断到秩恰为 $k$ 后的谱范数误差。

**证明。** 对幂化后的矩阵 $A_q=(AA^T)^qA=U\Sigma^{2q+1}V^T$，其测试结果正是 $Y_q$，而右奇异坐标未改变（即使有重奇异值，也可以沿用原选定的基）。第二十八章确定性谱界给
$$
 \|(I-P_q)A_q\|_2^2
 \le \sigma_{k+1}^{4q+2}
                  +\|\Sigma_2^{2q+1}\Omega_2\Omega_1^\dagger\|_2^2
 \le \sigma_{k+1}^{4q+2}(1+\|\Omega_2\Omega_1^\dagger\|_2^2).
$$
再利用引理 29.3 得结论。若 $\sigma_{k+1}=0$，该界也是精确零，并不需要分母 $\sigma_k$ 有正下界。这条幂次根界与定理 29.2 的谱间隙比值是不同的机制；相关系统的随机幂法分析可进一步阅读 [Halko、Martinsson 和 Tropp 原论文](https://epubs.siam.org/doi/10.1137/090771806)。

## 29.4 不直接把矩阵幂算出来

精确算术中，可采用逐步正交化而不显式形成 $AA^T$ 的幂：
$$
 Q_0=\operatorname{orth}(A\Omega),\qquad
 W_j=\operatorname{orth}(A^TQ_{j-1}),\qquad
 Q_j=\operatorname{orth}(AW_j),\quad j=1,\ldots,q .
$$
这里 $\operatorname{orth}$ 返回输入矩阵列空间的一组正交归一基，可以在出现秩亏时缩减列数。在每一步，只替换同一值域的基。由于线性映射下子空间的像与其所选基无关，用归纳法即得 $\operatorname{ran}Q_q=\operatorname{ran}Y_q$。因此前面的精确算术结论对该版本同样成立。

直接形成 $\Sigma^{2q+1}$ 的潜在问题，是高次幂会进一步拉大非零方向的相对尺度。而循环中的正交化可以先把已经捕获的范围重新归一化，避免把所有列尺度的恶化积累到最后一次分解。不过这一点并不是一条有限精度的统一误差定理。实践中仍需以可靠的 QR 等方法计算正交基，记录实际的秩和近似误差，不应把上述精确范围证明直接视为有限精度下的误差保证。

## 习题

<div data-mb-exercise="ch29-ex01">

**29.1　两个奇异值的精确幂法残差。** 取 $A=\operatorname{diag}(1,\eta)$，$0<\eta<1$，测试列 $\Omega=(1,1)^T$、$k=1$。计算 $Y_q$ 的方向及 $\|(I-P_q)A\|_2^2$，并求 $q\to\infty$ 的极限。

</div>

<div data-mb-exercise="ch29-ex02">

**29.2　完全平坦的谱。** 若 $A=I_n$ 且 $\operatorname{rank}\Omega=\ell<n$，证明幂次数不会改变值域，任意 $q$ 的投影谱误差都相同。说明为何这不违背定理 29.4。

</div>

<div data-mb-exercise="ch29-ex03">

**29.3　由次方根界安排最少幂次数。** 假定某次抽样满足 $\|\Omega_2\Omega_1^\dagger\|_2\le3$ 且 $\sigma_{k+1}>0$。仅用定理 29.4，至少应取多少整数 $q$ 才能保证 $\|(I-P_q)A\|_2\le1.1\sigma_{k+1}$？

</div>

<div data-mb-exercise="ch29-ex04">

**29.4　平坦的头和尾之间有一处间隙。** 假定前 $k$ 个奇异值都等于 $a$，其后 $n-k$ 个奇异值都等于 $b$，且 $a>b>0$。写出定理 29.2 的明确期望平方误差界，并说明 $q$ 每增加一时额外部分的变化比例。

</div>

<div data-mb-exercise="ch29-ex05">

**29.5　正交化循环究竟乘了多少次矩阵。** 证明第 29.4 节的正交化循环在精确算术下保留 $\operatorname{ran}Y_q$，并数出它各使用多少次矩阵 $A$ 与 $A^T$ 的块向量乘法；若另要计算压缩矩阵 $Q_q^TA$，如何得到它？

</div>

[本章习题解答](SOLUTIONS.md#第二十九章)
