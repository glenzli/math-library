# 第十四章　状态只变一点，什么测量能看得最清楚

一个微小参数可能改变密度矩阵的非对角元，却让能量测量的各项概率在一阶完全不变。如果坚持用同一台读能量的仪器，这个变化就像没有发生；换到合适的基，两个结果却会往相反方向变化。本章把“看得清楚”定义成测量概率对参数的局部 Fisher 信息，再从状态切向量构造一台在该参数点达到上界的测量。这个上界取决于状态和扰动，不取决于事先指定哪一个观测量。

## 14.1 用算术平均把状态的切向量还原成观测量

设 $\rho_\theta$ 是有限维空间上光滑的一参数态族，在 $\theta=0$ 处记 $\rho=\rho_0>0$、$X=\dot\rho_0=X^*$。态已归一化，故 $\operatorname{Tr}X=0$。以下只讨论这个基点的局部导数，并要求 $\rho$ 严格正定。定义
$$
\mathcal S_\rho(A)=\tfrac12(\rho A+A\rho).
$$
令 $L$ 为满足 $\mathcal S_\rho(L)=X$ 的自伴矩阵，称为该方向的对称对数导数（SLD）。名字中的“对数”不表示它一定等于矩阵对数的微分；第二章的对数微分使用的是对数平均的倒数，而这里马上出现的是算术平均。

**命题 14.1（存在与矩阵元）。** 在 $\rho$ 的正交特征基中，若特征值为 $p_i>0$，则
$$
L_{ij}=\frac{2X_{ij}}{p_i+p_j},\qquad 
\operatorname{Tr}(\rho L)=0,\qquad
\mathcal I_\rho(X):=\operatorname{Tr}(\rho L^2)
=\sum_{i,j}\frac{2|X_{ij}|^2}{p_i+p_j}.
\tag{14.1}
$$

**证明。** 在指定基中 $\mathcal S_\rho$ 逐项乘以 $(p_i+p_j)/2>0$，故可逆；这些因子对称且实，反解保持自伴性。取迹得 $\operatorname{Tr}(\rho L)=\operatorname{Tr}X=0$。此外
$\operatorname{Tr}(\rho L^2)=\operatorname{Tr}(L\mathcal S_\rho(L))=\operatorname{Tr}(LX)$，将第一式代入就给出矩阵元和。该和为零恰当 $X=0$。

## 14.2 所有有限结果测量的共同上界

一个有限结果的广义测量由正半定效应 $M_z$ 构成，满足 $\sum_z M_z=I$，略去零效应。概率为 $p_z(\theta)=\operatorname{Tr}(\rho_\theta M_z)$。由于 $\rho>0$，基点处每项 $p_z>0$。自然对数下的 Fisher 信息就是分数 $\dot p_z/p_z$ 的平方期望：
$$
I_M=\sum_z\frac{\dot p_z^{\,2}}{p_z}.
$$

**定理 14.2（最优测量与等号）。** 任意这样的测量满足 $I_M\le\mathcal I_\rho(X)$，且测 $L$ 的谱投影取得等号。一个广义测量取等，当且仅当每个非零效应支撑在 $L$ 的某个单独特征子空间内。

**证明。** 由 $\dot p_z=\operatorname{Tr}(XM_z)$ 与 SLD 方程，
$$
\dot p_z=\operatorname{Re}\operatorname{Tr}(\rho M_z L).
$$
令 $A_z=M_z^{1/2}\rho^{1/2}$、$B_z=M_z^{1/2}L\rho^{1/2}$，则右侧是 Hilbert–Schmidt 配对 $\operatorname{Tr}(A_z^*B_z)$ 的实部。Cauchy–Schwarz 给
$$
\dot p_z^{\,2}\le
\operatorname{Tr}(A_z^*A_z)\operatorname{Tr}(B_z^*B_z)
=p_z\operatorname{Tr}(\rho LM_z L).
$$
逐项除以概率再求和，由 $\sum_z M_z=I$ 得所求上界。对固定 $z$，等号恰当 $B_z=\lambda_z A_z$ 且 $\lambda_z$ 为实数：这同时保证共线与配对的虚部为零。$\rho^{1/2}$ 可逆，故这等价于 $M_z^{1/2}(L-\lambda_z I)=0$；取伴随后知 $M_z^{1/2}$ 的值域在该特征子空间里，亦即效应支撑于其中。若总和取等，由每项的缺口非负，所有项都取等。反向也成立，特别是效应取为 $L$ 的整组谱投影时，总和取等。

**例 14.3（看不见的一阶旋转）。** 用 Pauli 矩阵 $\sigma_x=\begin{pmatrix}0&1\\1&0\end{pmatrix}$、$\sigma_z=\operatorname{diag}(1,-1)$，取 $0<r<1$ 并令
$$
\rho_\theta=\tfrac12\left(I+r\cos\theta\,\sigma_z+r\sin\theta\,\sigma_x\right).
$$
在零点 $X=r\sigma_x/2$，由式（14.1）得 $L=r\sigma_x$、$\mathcal I_\rho(X)=r^2$。测 $\sigma_z$ 时两结果的概率只含 $\cos\theta$，导数均为零；测 $\sigma_x$ 时概率为 $(1\pm r\sin\theta)/2$，在零点的 Fisher 信息为 $r^2$，恰好取等。最优测量选的是状态改变的方向，不是基点态自身的对角基。

## 14.3 局部估计与热态曲率不是同一个读数

若从一个结果 $z$ 报告估计值 $t_z$，在基点要求 $\sum_zp_z t_z=0$ 且 $\sum_z\dot p_z t_z=1$，即在零点均值正确、沿参数的一阶响应为一。对分数 $\dot p_z/p_z$ 和报告值作带权 Cauchy–Schwarz，得
$$
\operatorname{Var}_{0}(t)\ge I_M^{-1}\ge \mathcal I_\rho(X)^{-1}
\qquad(\mathcal I_\rho(X)>0).
$$
若 $I_M=0$，一阶无偏条件本身不可实现；若 $\mathcal I_\rho(X)>0$，测 $L$ 的谱标签 $\lambda_z$ 并报告 $t_z=\lambda_z/\mathcal I_\rho(X)$，由 $\dot p_z=\lambda_z p_z$、$\operatorname{Tr}(\rho L)=0$，两条件与等号均成立。这是基点依赖的结论：状态族换了展开点，最佳谱测量原则上也会随之换。

**命题 14.4（两种切向曲率的比较）。** 对同一个状态切向量 $X$，
$$
\mathcal I_\rho(X)
=\max_{A=A^*}\left\{2\operatorname{Tr}(XA)-\operatorname{Tr}(\rho A^2)\right\}
\le\operatorname{Tr}\bigl(X\Omega_\rho^{-1}(X)\bigr).
\tag{14.3}
$$
最大值由 $A=L$ 取得；右侧不等式的等号当且仅当 $X$ 与 $\rho$ 交换。其中 $\Omega_\rho$ 是第二章的 Kubo–Mori 算子。

**证明。** 展开 $\operatorname{Tr}(\rho(A-L)^2)$，并用
$\operatorname{Tr}(\rho(AL+LA))=2\operatorname{Tr}(XA)$，得到大括号中的值等于 $\mathcal I_\rho(X)-\operatorname{Tr}(\rho(A-L)^2)$。第二项非负且仅在 $A=L$ 时为零，给最大值。另一方面，在 $\rho$ 的特征基里，右侧为 $\sum_{ij}|X_{ij}|^2/\ell(p_i,p_j)$，其中 $\ell$ 为对数平均。第二章给 $\ell(p_i,p_j)\le(p_i+p_j)/2$，在 $p_i\ne p_j$ 时严格，所以逐项同式（14.1）比较便得不等式。取等要求不同特征值之间的矩阵元全为零，等价于交换。

例如 Gibbs 指数扰动 $B$ 给 $X=\Omega_\rho(B^\circ)$，此时式（14.3）右端就是第二章的配分函数 Hessian。它描述同一状态切向量，却不等于任一测量可得到的 Fisher 信息；不交换时两种读数的差是严格的，不是单位换算。

## 习题

[本章习题解答](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 设 $\rho=\operatorname{diag}(p_1,\ldots,p_d)>0$、$X=\operatorname{diag}(x_1,\ldots,x_d)$，$\sum_i x_i=0$。求 SLD 与最优信息。若将测出的坐标按一组互不相交的桶合并，证明 Fisher 信息损失是这些桶内分数的条件方差的期望，并给出无损条件。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 设 $\rho=(I+r\sigma_z)/2$（$|r|<1$），$X=(a\sigma_x+b\sigma_z)/2$，$a,b\in\mathbb R$。求 $L$、最优信息以及测 $\sigma_x$ 或 $\sigma_z$ 分别获得的信息。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 对第二章的 Gibbs 指数扰动 $B$，写出 SLD Fisher 信息与配分函数 Hessian 的谱元公式。说明两者何时恰好一致，并解释一个只连接相同本征值的非对角 $B$ 是否会产生差距。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 设 $p_z,\dot p_z$ 是某最优测量的基点概率和导数，信息为 $\mathcal I>0$。证明，达到局部方差界的实报告值必须等于 $\dot p_z/(p_z\mathcal I)$（在所有正概率结果上），并检查谱测量如何实现这个形式。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 对 $\rho_\theta^{\otimes n}$，写出其在零点的 SLD 并证明最优信息是 $n\mathcal I_\rho(X)$。说明每份独立测原 SLD 为什么已经足以达到这个值。

</div>
