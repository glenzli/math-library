# 第四十章　正定度量下的广义特征值：同时合同对角化

在普通特征值问题中，比较的是 $Ax$ 与 $\lambda x$。但如果空间的长度尺度由另一个正定矩阵 $B$ 给定，真正自然的特征方程可能是 $Ax=\lambda Bx$。本章将正定矩阵理解为新的内积度量，证明 Hermitian 矩阵铅笔 $(A,B)$ 的广义特征值全部为实数并有一组 $B$-正交单位特征基。我们随后计算同时合同对角化的充要条件，区分它与上一章的同时相似或酉对角化。最后给出缺少正定性时广义特征值可能非实、广义特征基可能失败的简单例子。

## 40.1 正定度量与坐标变换

设 $A,B\in\mathbb F^{n\times n}$（$\mathbb F=\mathbb R$ 或 $\mathbb C$，$n\ge1$），$A=A^*$、$B=B^*\succ0$。实数情形为对称矩阵。$B$ 正定意味着对任意 $x\ne0$ 有 $x^*Bx>0$。定义新的内积
$$
\langle x,y\rangle_B=x^*By,\qquad
\|x\|_B=(x^*Bx)^{1/2}.
$$
由谱定理，$B$ 有唯一的正定平方根 $B^{1/2}$，其逆记为 $B^{-1/2}$。令 $z=B^{1/2}x$，则 $\|z\|_2=\|x\|_B$。这个等距坐标变换把新内积恢复成普通 Euclidean 内积。

定义广义特征对为 $\lambda\in\mathbb C$ 与非零向量 $x$ 满足
$$
Ax=\lambda Bx .
$$
在实数情形可先允许复特征值以便明确其是否必为实数，随后构造实特征向量。将 $x=B^{-1/2}z$ 代入并左乘 $B^{-1/2}$，得到标准 Hermitian 特征方程
$$
Hz=\lambda z,\qquad
H=B^{-1/2}AB^{-1/2}=H^* . \tag{40.1}
$$
注意 $H$ 是由 $A$ 经合同变换得到；它的特征值未必等于 $A$ 的普通特征值，而等于 $(A,B)$ 的广义特征值。

## 40.2 广义特征基与同时合同对角化

**定理 40.1（正定广义谱定理）。** 在上述假设下，广义特征值全部为实数，且存在一组向量 $x_1,\ldots,x_n$ 和对应广义特征值 $\lambda_1,\dots,\lambda_n$，使
$$
Ax_i=\lambda_i Bx_i,\qquad x_i^*Bx_j=\delta_{ij}.
$$
令 $S=(x_1\,\cdots\,x_n)$，则 $S$ 可逆且
$$
S^*BS=I_n,\qquad S^*AS=\operatorname{diag}(\lambda_1,\dots,\lambda_n).
$$
这就是将两个二次型同时按合同变换化为对角形式。

**证明。** 对 (40.1) 的 Hermitian 矩阵 $H$ 用谱定理，取正交单位特征基 $(z_i)_i$，对应特征值均实。定义 $x_i=B^{-1/2}z_i$。由坐标变换的等价关系得广义特征方程；同时
$$
x_i^*Bx_j=z_i^*B^{-1/2}BB^{-1/2}z_j=z_i^*z_j=\delta_{ij}.
$$
因 $B^{-1/2}$ 可逆，$x_i$ 组成基，$S$ 可逆。第一条矩阵恒等式就是这些内积关系；对第二条，用 $x_i^*Ax_j=\lambda_jx_i^*Bx_j$，仅对角项保留 $\lambda_i$。实数情形中 $H$ 实对称，可取实正交单位基，因此 $S$ 可为实矩阵。$\square$

**例 40.2。** 设
$$
B=\begin{pmatrix}1&0\\0&4\end{pmatrix},\qquad
A=\begin{pmatrix}2&2\\2&8\end{pmatrix}.
$$
此时 $B^{-1/2}=\operatorname{diag}(1,1/2)$，
$$
H=\begin{pmatrix}2&1\\1&2\end{pmatrix}.
$$
它有特征值 $1,3$，对应正交单位向量 $(1,-1)^\mathsf T/\sqrt2,(1,1)^\mathsf T/\sqrt2$。恢复后得到
$$
x_1=\frac1{\sqrt2}\binom{1}{-1/2},\qquad
x_2=\frac1{\sqrt2}\binom{1}{1/2}.
$$
两者在 $B$-内积下正交单位，$S=(x_1\,x_2)$ 使 $S^\mathsf TBS=I_2$、$S^\mathsf TAS=\operatorname{diag}(1,3)$。但 $AB\ne BA$，故不存在共同普通特征基（上一章定理 39.3）。这恰好区分了两类操作：共同相似对角化要求算子交换；具有一个正定矩阵的两个 Hermitian 二次型却总可共同合同对角化。

## 40.3 广义 Rayleigh 商与最小最大原理

定义广义 Rayleigh 商
$$
R_{A,B}(x)=\frac{x^*Ax}{x^*Bx}\qquad(x\ne0).
$$
分母为严格正实数。以 $z=B^{1/2}x$，有
$$
R_{A,B}(x)=\frac{z^*Hz}{z^*z}.
$$
因此可以沿用[第三十五章](35_courant_fischer_weyl_and_hermitian_interlacing.md)按子空间维数比较 Rayleigh 商的办法。

**命题 40.3（广义 Courant–Fischer 公式）。** 将广义特征值按非降顺序列为 $\lambda_1\le\cdots\le\lambda_n$。对每个固定指标 $j$（$1\le j\le n$），有
$$
\lambda_j=
\min_{\substack{L\le\mathbb F^n\\\dim L=j}}\max_{x\in L\setminus\{0\}}R_{A,B}(x)
=
\max_{\substack{L\le\mathbb F^n\\\dim L=n-j+1}}\min_{x\in L\setminus\{0\}}R_{A,B}(x).
$$

**证明。** 可逆线性映射 $x\mapsto B^{1/2}x$ 在每个固定维数的子空间之间给出双射。由 Rayleigh 商等式，只需在变换后的子空间上证明 $H$ 的两个极值公式。

取 $H$ 的一组正交单位特征基 $u_1,\ldots,u_n$，对应非降特征值 $\lambda_1,\ldots,\lambda_n$。对任意非零 $z=\sum_i c_i u_i$，普通 Rayleigh 商是 $\sum_i\lambda_i|c_i|^2/\sum_i|c_i|^2$，在实、复两种情形中都是特征值的加权平均。各子空间的单位球面紧且非空，内层极值均能取到。

记 $L_- = \operatorname{span}(u_1,\ldots,u_j)$、$L_+ = \operatorname{span}(u_j,\ldots,u_n)$。任意 $j$ 维子空间都与 $L_+$ 有非零交，因为维数之和为 $n+1$。取交中一个非零向量，其商至少为 $\lambda_j$，所以该子空间上的最大值至少为 $\lambda_j$。取 $L_-$ 时，每个非零向量的商至多为 $\lambda_j$，且在 $u_j$ 处取等，得到第一个公式。任意 $n-j+1$ 维子空间都与 $L_-$ 有非零交，故其最小值至多为 $\lambda_j$。取 $L_+$ 时，每个非零向量的商至少为 $\lambda_j$，且在 $u_j$ 处取等，得到第二个公式。$\square$

例如若 $A\succeq0$，则广义 Rayleigh 商处处非负，故全部广义特征值非负。若 $B_1,B_2$ 均正定且 $B_1\preceq B_2$，在 $A\succeq0$ 的附加条件下，$R_{A,B_2}(x)\le R_{A,B_1}(x)$ 对每个非零 $x$ 成立，再用极小极大原理可见相应同序特征值不增。若 $A$ 不定，分子可能为负，不能直接用同一个不等式方向比较所有商。

## 40.4 多个 Hermitian 二次型的共同合同对角化

固定一个正定矩阵 $B$，另给有限族 Hermitian 矩阵 $A_1,\dots,A_k$，其中 $k\ge1$。我们希望用同一个可逆 $S$ 使 $S^*BS=I$ 且所有 $S^*A_iS$ 都对角。

**定理 40.4（固定正定度量的联合合同判据）。** 存在上述共同合同变换，当且仅当算子
$$
T_i=B^{-1}A_i\qquad(1\le i\le k)
$$
两两交换。等价地，Hermitian 矩阵 $H_i=B^{-1/2}A_iB^{-1/2}$ 两两交换。

**证明。** 若 $S^*BS=I$，令 $U=B^{1/2}S$。则 $U^*U=S^*BS=I$，而 $U$ 为方阵，故酉（或实正交）。并且 $S=B^{-1/2}U$，所以
$$
S^*A_iS=U^*H_iU .
$$
因此所要求的共同合同对角化等价于全部 Hermitian $H_i$ 由同一个酉矩阵同时对角化。上一章定理 39.5 说明这当且仅当 $H_i$ 两两交换。实数情形使用其正交版本。

另外
$$
H_i=B^{1/2}T_iB^{-1/2}.
$$
同一个可逆相似变换保持乘积与交换关系，故 $H_i$ 两两交换等价于 $T_i$ 两两交换。两条充要条件因此一致。$\square$

这里 $T_i$ 未必在普通内积下 Hermitian，但在固定的 $B$-内积下是自伴随的：对任意 $x,y$，
$$
\langle T_i x,y\rangle_B=x^*T_i^*By=x^*A_i y
=x^*B T_i y=\langle x,T_i y\rangle_B .
$$
定理表示的是这些算子在同一个固定度量中的共同特征基，而不是检查 $A_i$ 本身是否两两交换。

## 40.5 缺少正定性会发生什么

若 $B$ 可逆却不正定，$B^{-1/2}AB^{-1/2}$ 不一定能通过正定平方根得到 Hermitian 矩阵；广义特征值甚至可以非实。取
$$
A=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
B=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$
二者均实对称，$B$ 非奇异却不正定。此时
$$
B^{-1}A=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
\qquad \det(B^{-1}A-\lambda I)=\lambda^2+1.
$$
广义特征值为 $\pm i$。此外，不存在可逆实矩阵同时将 $A,B$ 合同变换为实对角矩阵：若有，$S^\mathsf T A S$ 与 $S^\mathsf T B S$ 都实对角，后者因 $B$ 非奇异而各对角值非零，于是
$$
(S^\mathsf TBS)^{-1}(S^\mathsf TAS)=S^{-1}B^{-1}AS
$$
是实对角矩阵，与上方的非实特征值矛盾。

即使 $B$ 半正定但奇异，也可能无法得到满空间上普通意义的广义特征基。例如 $A=I_2$、$B=\operatorname{diag}(1,0)$ 时，$Ax=\lambda Bx$ 强迫 $x_2=0$，非零向量只能在第一坐标方向，此时 $\lambda=1$。第二坐标方向没有有限广义特征值。这解释了定理 40.1 严格要求 $B\succ0$ 的原因，而不是笼统地将半正定矩阵也当成了真正内积。

## 习题

<div data-mb-exercise="ch40-ex01">

**40.1** 取 $A=\operatorname{diag}(2,9)$、$B=\operatorname{diag}(1,3)$。计算 $H=B^{-1/2}AB^{-1/2}$、广义特征值和一组 $B$-正交单位特征基，明确区别普通特征值。

</div>

<div data-mb-exercise="ch40-ex02">

**40.2** 对例 40.2 的 $A,B$ 与两个向量 $x_1,x_2$，直接检验广义特征方程和 $x_i^\mathsf T Bx_j=\delta_{ij}$，再计算 $AB,BA$ 说明共同合同对角化与普通共同特征基为何不同。

</div>

<div data-mb-exercise="ch40-ex03">

**40.3** 取 $A=\operatorname{diag}(2,9)$、$B_1=I_2$、$B_2=\operatorname{diag}(2,3)$。利用广义特征值公式计算两组非降广义谱，并验证命题 40.3 后的单调性结论。

</div>

<div data-mb-exercise="ch40-ex04">

**40.4** 取 $B=\operatorname{diag}(1,4)$、$A_1=\begin{pmatrix}2&2\\2&8\end{pmatrix}$、$A_2=\begin{pmatrix}3&-2\\-2&12\end{pmatrix}$。计算 $H_1,H_2$，验证其交换性，给出一个使 $S^\mathsf TBS=I$ 且两个 $S^\mathsf T A_iS$ 同时对角的矩阵 $S$。

</div>

<div data-mb-exercise="ch40-ex05">

**40.5** 对正文不定矩阵 $B=\operatorname{diag}(1,-1)$、$A=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，计算 $\det(A-\lambda B)$ 的零点，并说明在哪一个关键步骤不能应用定理 40.1。再对 $A=I_2,B=\operatorname{diag}(1,0)$ 求全部有限广义特征值及对应特征向量空间。

</div>
