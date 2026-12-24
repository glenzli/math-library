# 第二十八章　用少量高斯方向，怎样找到矩阵主要的值域

奇异值分解可以准确告诉我们，矩阵的哪些输入方向最值得保留。但面对一个很大的矩阵，往往没有必要为了选出少量方向而先进行完整分解。可以将一些随机向量送入矩阵，直接观察输出张成的子空间，再在这个较小的空间里做精细分解。随机选取不是凭运气忽略误差：主要风险来自测试向量在前若干个右奇异方向上的投影是否接近退化。本章给出确定性的误差分解，再算出高斯矩阵控制这一风险所需的逆平方矩，并据此得到明确的平均误差和概率界。

## 28.1 有了候选值域，怎样比较真正的低秩误差

先考虑实矩阵 $A\in\mathbb R^{m\times n}$，$m\ge n$（宽矩阵可对转置应用相同方法）。记薄奇异值分解
$$
 A=U\Sigma V^T,\qquad
 \Sigma=\operatorname{diag}(\sigma_1,\ldots,\sigma_n),\qquad
 \sigma_1\ge\cdots\ge\sigma_n\ge0 .
$$
$U$ 的 $n$ 个列向量正交归一，$V$ 为实正交矩阵。取目标秩 $1\le k<n$，测试矩阵 $\Omega\in\mathbb R^{n\times \ell}$，其中 $k\le\ell\le n$。构造 $Y=A\Omega$，让 $Q$ 的列为其列空间的一组正交归一基（允许秩小于 $\ell$），并记 $P=QQ^T$。在奇异坐标中把测试矩阵与奇异值分块，
$$
 V^T\Omega=\begin{pmatrix}\Omega_1\\\Omega_2\end{pmatrix},
 \qquad
 \Sigma=\begin{pmatrix}\Sigma_1&0\\0&\Sigma_2\end{pmatrix},
$$
其中 $\Omega_1$ 有 $k$ 行，$\Sigma_1$ 保留前 $k$ 个奇异值。若 $\Omega_1$ 满行秩，定义右伪逆 $\Omega_1^\dagger=\Omega_1^T(\Omega_1\Omega_1^T)^{-1}$，满足 $\Omega_1\Omega_1^\dagger=I_k$。

**定理 28.1（确定性的范围误差界）。** 若 $\Omega_1$ 满行秩，则
$$
\begin{aligned}
 \|(I-P)A\|_F^2
   &\le\|\Sigma_2\|_F^2+\|\Sigma_2\Omega_2\Omega_1^\dagger\|_F^2,\\
 \|(I-P)A\|_2^2
   &\le\|\Sigma_2\|_2^2+\|\Sigma_2\Omega_2\Omega_1^\dagger\|_2^2 .
\end{aligned}
$$
这里 $\|\cdot\|_F$ 是 Frobenius 范数，$\|\cdot\|_2$ 是谱范数。若还希望得到秩至多 $k$ 的近似，可将压缩矩阵 $Q^T A$ 作截断 SVD，得到 $\widehat A=Q(Q^TA)_k$；其 Frobenius 误差也满足第一式的同一个上界。

**证明。** 构造一个列空间已经包含在 $Y$ 列空间、且秩至多 $k$ 的矩阵
$$
 Z=Y\Omega_1^\dagger\begin{pmatrix}I_k&0\end{pmatrix}V^T.
$$
换到奇异坐标，
$$
 A-Z=U\begin{pmatrix}0&0\\-\Sigma_2\Omega_2\Omega_1^\dagger&\Sigma_2\end{pmatrix}V^T.
$$
Frobenius 范数平方可对两个非零块直接相加。谱范数平方则由下方横排块的矩阵与自身转置乘积给出，至多为两个块的谱范数平方和。由于 $(I-P)Z=0$ 且 $I-P$ 为正交投影，左乘 $I-P$ 不会增加两种范数，得到两条范围误差界。

对于秩 $k$ 的压缩近似，对任何同样列空间包含在 $Q$ 的矩阵 $QB$ 有
$$
 \|A-QB\|_F^2=\|(I-P)A\|_F^2+\|Q^TA-B\|_F^2 .
$$
$B=(Q^TA)_k$ 是后项在秩至多 $k$ 的矩阵中最小的选择。这个截断 SVD 事实可由正交投影核对：对任意矩阵 $M$ 和秩至多 $k$ 的候选，若 $L$ 是候选值域的投影，则误差平方至少为 $\|(I-L)M\|_F^2=\sum_j s_j^2(1-\|L u_j\|^2)$。此处 $s_j,u_j$ 是 $M$ 的奇异值及左奇异向量，权重 $\|L u_j\|^2$ 在零与一之间且和至多 $k$，故保留最大的前 $k$ 个奇异值达到最小。由于上面构造的 $Z$ 已经满足相同值域和秩限制，最优压缩近似的误差不超过 $\|A-Z\|_F$，得最后一条结论。

满行秩保证可以在样本值域中重新拼出主要奇异部分，但误差还取决于伪逆的大小；这与“测试向量占了多少维”并非同一个条件。

## 28.2 高斯伪逆为何需要多抽两个方向

令测试矩阵 $\Omega$ 的所有元素为独立标准实高斯变量。因为每一列的联合密度只取决于 Euclidean 范数，$V^T\Omega$ 仍有同样的独立高斯分布；因此 $\Omega_1,\Omega_2$ 独立。高斯矩阵 $\Omega_1$ 在 $\ell\ge k$ 时几乎必然满行秩（逐行条件化，前面各行张成的真子空间为零概率）。

**引理 28.2（高斯右伪逆的平方矩）。** 若 $G\in\mathbb R^{k\times\ell}$ 的元素独立标准高斯，且 $\ell\ge k+2$，则
$$
 \mathbb E\|G^\dagger\|_F^2=\frac{k}{\ell-k-1}.
$$
若 $\ell=k$ 或 $\ell=k+1$，上述期望为无穷。

**证明。** 由右伪逆公式，
$$
 \|G^\dagger\|_F^2=\operatorname{Tr}((GG^T)^{-1}).
$$
求某个对角逆元，可先把对应行排列在第一行，记这一行为 $a$、剩余行矩阵为 $B$。Gram 矩阵的 Schur 补公式给
$$
 [(GG^T)^{-1}]_{11}=
     \frac{1}{a(I-B^T(BB^T)^{-1}B)a^T}.
$$
若 $k=1$，中间的投影直接理解为 $I$。条件固定 $B$，其满行秩几乎必然成立，括号中的矩阵为投影到其行空间的正交补、秩为 $d=\ell-k+1$。行 $a$ 与 $B$ 独立且为标准高斯，所以这个二次型在条件分布下是 $d$ 个独立标准高斯平方之和，即 $\chi_d^2$。它的密度为 $x^{d/2-1}e^{-x/2}/(2^{d/2}\Gamma(d/2))$，$x>0$。当 $d>2$，对密度乘 $1/x$ 积分并用 Gamma 递推给
$$
 \mathbb E[1/\chi_d^2]=\frac1{d-2}.
$$
若 $d\le2$，该积分在零附近发散。每一行都可作上述计算，无须认为不同对角逆元独立。对所有 $k$ 个对角元取期望并求和，即得结论。

## 28.3 一次随机 range finder 的平均误差

设超采样数 $p=\ell-k\ge2$。用 $\tau_k^2=\sum_{j>k}\sigma_j^2$ 表示最佳秩 $k$ 的 Frobenius 误差平方。

**定理 28.3（高斯范围与低秩近似的期望界）。** 在上述高斯测试下，
$$
 \mathbb E\|(I-P)A\|_F^2\le
       \left(1+\frac{k}{p-1}\right)\tau_k^2,\qquad
 \mathbb E\|A-\widehat A\|_F^2\le
       \left(1+\frac{k}{p-1}\right)\tau_k^2 .
$$
因此对 $0<\delta<1$，以至少 $1-\delta$ 的概率，任一指定的上述误差（非平方形式）不超过
$$
 \sqrt{(1+k/(p-1))/\delta}\,\tau_k .
$$
若希望二者同时满足各自的概率界，可先给每条分配一半失败概率，再取并集界。

**证明。** 固定 $\Omega_1$ 并令 $C=\Omega_1^\dagger$。$\Omega_2$ 的各行是独立标准高斯向量，对其中一行 $g$，由协方差为恒等有 $\mathbb E\|gC\|_2^2=\|C\|_F^2$。由于 $\Sigma_2$ 是对角矩阵，逐行相加得到
$$
 \mathbb E\bigl[\|\Sigma_2\Omega_2 C\|_F^2\mid\Omega_1\bigr]
   =\|\Sigma_2\|_F^2\|C\|_F^2 .
$$
再对 $\Omega_1$ 取期望，由引理 28.2 得该值为 $\tau_k^2 k/(p-1)$。将其代入定理 28.1 的两条 Frobenius 误差界，即得期望上界。若 $\tau_k=0$，确定性式直接保证误差为零；否则对误差平方使用 Markov 不等式，给出所述概率估计。

这是一种平均误差及明确但不一定锐的概率界，不保证每次高斯抽样都达到平均误差。随机范围估计的系统研究可参考 [Halko、Martinsson 与 Tropp 的论文](https://arxiv.org/abs/0909.4061)。本章仅使用标准实高斯和精确算术，没有估计伪随机实现或有限精度中的附加误差。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1　原矩阵恰为低秩时。** 若 $\operatorname{rank}A\le k$，$\Omega_1$ 满行秩，证明 $A$ 的值域已被 $Y$ 完全捕获，并且压缩后的秩 $k$ 近似也是精确的。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2　把平均平方误差换成概率。** 假设 $k=10,p=6$ 且 $\tau_k^2=4$。给出定理 28.3 的期望误差平方上界及失败概率至多 $0.05$ 时的单条误差上界。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3　只多抽一个方向的风险。** 若 $\ell=k+1$，用引理 28.2 的条件分布计算伪逆平方矩，解释该证明为何不能直接给出有限平均误差界，同时说明实际投影误差为何仍然有限。

</div>

<div data-mb-exercise="ch28-ex04">

**28.4　一个确定性的坏测试方向。** 取 $A=\operatorname{diag}(1,\eta)$，$0<\eta<1$，$k=\ell=1$，测试列 $\Omega=(\varepsilon,1)^T$，其中 $\varepsilon>0$。直接求矩阵投影残差的谱范数与 Frobenius 范数，并比较 $\varepsilon\downarrow0$ 时和最佳秩一误差 $\eta$ 的差别。

</div>

<div data-mb-exercise="ch28-ex05">

**28.5　压缩后为什么不能随意丢列。** 设 $Q$ 列正交归一且其值域维数大于 $k$。证明 $\widehat A=Q(Q^TA)_k$ 在所有列空间包含于 $Q$、秩至多 $k$ 的矩阵中最优。另给一个简单矩阵说明，只随意保留 $Q$ 中的前 $k$ 列所得近似可以更差。

</div>

[本章习题解答](SOLUTIONS.md#第二十八章)
