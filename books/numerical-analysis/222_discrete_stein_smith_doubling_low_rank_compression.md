# 第二百二十二章 离散 Stein 方程的 Smith 倍增、低秩因子与压缩误差

上一章由幂级数定义离散 Stein 方程的真实解。如果直接相加每一个时间步的贡献，长度可能非常大。Smith 倍增将连续两段长度相同的贡献组合，经过 $k$ 次迭代就涵盖 $2^k$ 个时间步；但矩阵因子列数也可能倍增。因此，低秩压缩只有与尾部误差和压缩损失的独立预算配合，才能给出可靠的最终结果。

## 222.1 有限和的倍增恒等式

考虑离散矩阵方程

$$
X-AXA^T=BB^T,\qquad B\in\mathbb R^{n\times r},
$$

其中 $A$ 已认证 $\|A^j\|_2\le M\rho^j$ 对所有 $j\ge0$ 成立，$M\ge1,0<\rho<1$。这是第221章将系数转置后的情形，真解是

$$
X=\sum_{j=0}^\infty A^jBB^T(A^T)^j\succeq0.
$$

令初始 $X_0=BB^T,G_0=A$，定义

$$
X_{k+1}=X_k+G_kX_kG_k^T,\qquad G_{k+1}=G_k^2 .
$$

**定理（Smith 倍增）。** 精确算术中，

$$
G_k=A^{2^k},\qquad
X_k=\sum_{j=0}^{2^k-1}A^jBB^T(A^T)^j .
$$

**证明。** 初值对应长度1。若第 $k$ 次迭代含有 $N=2^k$ 项，则 $G_kX_kG_k^T$ 对应指数从 $N$ 到 $2N-1$ 的同一系列，因此相加得到长度 $2N$；而 $G_k^2=A^{2N}$。归纳完成。证毕。

因此尾部误差 $X-X_k$ 半正定，并具有统一证书

$$
\|X-X_k\|_2\le\frac{M^2\rho^{2\cdot2^k}}{1-\rho^2}\|B\|_2^2 .
$$

同时原方程残差是

$$
BB^T-X_k+AX_kA^T=G_kBB^TG_k^T=(G_kB)(G_kB)^T.
$$

这里的倍增步骤数与实际矩阵构造成本不同：每步仍需要平方矩阵及传播当前全部因子列，低秩压缩正是为了控制后者。

## 222.2 从矩阵相加得到低秩因子拼接

若 $X_k=Z_kZ_k^T$，则

$$
X_{k+1}=[Z_k,G_kZ_k]\,[Z_k,G_kZ_k]^T .
$$

从 $Z_0=B$ 出发，这给出完全等价的低秩实现。但每次列数最多翻倍，若始终未压缩，$k$ 步可能有 $2^k r$ 列。为了保留主要方向，可以在每步形成拼接因子 $Y=[Z_k,G_kZ_k]$ 后，对 $Y$ 作薄 SVD $Y=U\Sigma V^T$。

保留前 $p$ 个奇异值及向量，定义 $\widetilde Z=U_p\Sigma_p$，则压缩损失恰为

$$
YY^T-\widetilde Z\widetilde Z^T
=U_{\mathrm{tail}}\Sigma_{\mathrm{tail}}^2U_{\mathrm{tail}}^T\succeq0.
$$

在谱范数下，若存在未保留的奇异值，损失等于 $\sigma_{p+1}(Y)^2$；若保留全部非零奇异值则损失为0。虽然低秩因子中被截断的是奇异值 $\sigma_{p+1}$，对应的解矩阵损失尺度为其平方。若使用近似 SVD 而不是精确分解，仍须验证实际压缩引入的矩阵误差和单侧正性，不能直接把未经认证的小奇异值当作严格误差界。

## 222.3 压缩误差在倍增中的传播

设矩阵幂 $G_k$ 精确，近似矩阵 $\widehat X_0$ 满足 $0\preceq\widehat X_0\preceq X_0$，且每次压缩更新具有形式

$$
\widehat X_{k+1}=\widehat X_k+G_k\widehat X_kG_k^T-C_k,\qquad
C_k\succeq0,\ \|C_k\|_2\le\delta_k,
$$

这里同时假定返回的 $\widehat X_{k+1}\succeq0$，例如由上一节的截断因子实现。对 $E_k=X_k-\widehat X_k$，精确相减给

$$
E_{k+1}=E_k+G_kE_kG_k^T+C_k .
$$

因此由初值归纳，$E_k\succeq0$，从而 $0\preceq\widehat X_k\preceq X_k\preceq X$。若已证 $\|E_k\|_2\le d_k$，可取

$$
d_{k+1}=(1+\|G_k\|_2^2)d_k+\delta_k .
$$

利用 $\|G_k\|_2\le M\rho^{2^k}$，得仅用先验常数的递推

$$
d_{k+1}\le(1+M^2\rho^{2\cdot 2^k})d_k+\delta_k
$$

（可将右边选作下一步的新上界）。末步总误差不超过

$$
d_k+\frac{M^2\rho^{2\cdot2^k}}{1-\rho^2}\|B\|_2^2.
$$

第一部分是压缩造成的误差及其传播，第二部分是只计算有限时间长度造成的数学截断。如果不压缩且初值精确，$d_k=0$；否则即使尾部已经极小，也可能被此前压缩误差主导，仍须通过预算选择合适的因子秩。

## 222.4 非精确矩阵幂与最终独立残差

若实际使用近似幂 $\widehat G_k$，具有 $\|\widehat G_k-G_k\|_2\le\eta_k$，则对当前近似矩阵 $\widehat X_k$ 有

$$
\|\widehat G_k\widehat X_k\widehat G_k^T-G_k\widehat X_kG_k^T\|_2
\le (2\|G_k\|_2+\eta_k)\eta_k\|\widehat X_k\|_2 .
$$

这是把差分解为 $(\widehat G_k-G_k)\widehat X_k\widehat G_k^T+G_k\widehat X_k(\widehat G_k-G_k)^T$ 后取范数所得。若额外认证矩阵相加、压缩及构造因子的总绝对误差不超过 $\delta_k$，可在 $d_{k+1}$ 的递推右侧再加上上述非精确幂误差项。单侧半正定误差结论由于幂的误差符号未知而不再自动成立。对于平方得到的近似幂，本身也要认证 $\eta_k$；可以使用第209章的平方误差传播思想，只是此处目标不是指数而是矩阵幂。

最终仍可使用原 Stein 方程残差

$$
R=BB^T-\widehat X+A\widehat X A^T
$$

的独立证书。若 $\widehat X=ZZ^T$，把 $F=[B,AZ,Z]$，以及 $D=\operatorname{diag}(I_r,I_p,-I_p)$（$p$ 是 $Z$ 的列数），则 $R=FDF^T$。如果已计算 $F$ 的薄 QR 分解 $F=Q_fR_f$（$Q_f^TQ_f=I$，满宽或秩亏时均可使用经认证的等价列空间分解），便有

$$
\|R\|_2=\|R_f D R_f^T\|_2 .
$$

原因是 $R=Q_f(R_f D R_f^T)Q_f^T$ 与小矩阵只相差正交嵌入，谱范数保持。这样即使解本身的维数很大，仍可在一个与因子列数有关的小矩阵上验证原残差。实际 QR 及乘法还要有自己的误差证书。最后用第221章的逆界 $\|X-\widehat X\|_2\le M^2\|R\|_2/(1-\rho^2)$，与此前的尾部及压缩误差界相互核对。二者若都成立，可以取较小者作为最终证书。

## 习题

<div data-mb-exercise="ch222-ex01">

标量 $A=1/2,B=2$。计算 $X_0,G_0$，做两次精确 Smith 倍增，求 $X_2,G_2$、对应的原方程残差及真实尾部误差。

</div>

<div data-mb-exercise="ch222-ex02">

已证 $M=1,\rho=0.8,\|B\|_2\le1$，无压缩时第4次倍增涵盖多少项？求由级数尾部公式认证的绝对误差。

</div>

<div data-mb-exercise="ch222-ex03">

若拼接因子的奇异值为 $3,2,0.1$，只保留前两个奇异方向，求对解矩阵的谱范数压缩损失和 Frobenius 范数压缩损失。说明压缩损失的半正定性。

</div>

<div data-mb-exercise="ch222-ex04">

在精确矩阵幂的倍增迭代中，已知初值精确，$\|G_0\|_2\le0.5,\|G_1\|_2\le0.25$，两次压缩损失上界分别为 $\delta_0=10^{-3},\delta_1=2\times10^{-4}$。求两步后压缩误差上界。若还已知 $M=1,\rho=0.5,\|B\|_2\le1$，合并真实尾部误差给总上界。

</div>

<div data-mb-exercise="ch222-ex05">

若某步已知 $\|G_k\|_2\le0.3,\eta_k\le0.01,\|\widehat X_k\|_2\le2$，求非精确矩阵幂额外误差上界。若最终通过独立原残差认证获得 $\|R\|_2\le0.002$，并有 $M=1.5,\rho=0.5$，求最终误差界；指出原残差认证的独立价值。

</div>

[本章习题解答](SOLUTIONS.md#第二百二十二章)
