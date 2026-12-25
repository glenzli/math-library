# 第一百八十九章 LSQR 的小最小二乘与原正规残差

面对很大的矩形方程 $Ax\approx b$，直接分解完整矩阵或形成正规矩阵 $A^TA$ 可能代价很高。第188章建立的双对角化可以从数据方向出发，将最小二乘限制在逐步扩大的右 Krylov 空间。这样每一步只需要处理一个相当小的双对角最小二乘问题，并且能从小矩阵残差认证原问题的正规方程误差。这个方法称为 LSQR 的精确子空间形式。

## 189.1 从数据方向启动的双对角递推

设 $A\in\mathbb R^{m\times n}$，$b\in\mathbb R^m$。从 $x_0=0$ 出发。当 $b=0$，最小范数解已是0；否则令 $\beta_1=\|b\|_2$、$u_1=b/\beta_1$、$v_0=0$。交换第188章左右启动的次序，定义

$$
\begin{aligned}
p_j&=A^Tu_j-\beta_jv_{j-1},&
\alpha_j&=\|p_j\|_2,&v_j&=p_j/\alpha_j,\\
q_j&=Av_j-\alpha_j u_j,&
\beta_{j+1}&=\|q_j\|_2,&u_{j+1}&=q_j/\beta_{j+1}.
\end{aligned}
$$

遇到零范数就停止该次归一。由第188章正交性论证中交换 $A$ 与 $A^T$，所形成的两组向量在精确算术中各自标准正交。设已经得到 $k$ 个右向量与 $k+1$ 个左向量，记 $V_k=[v_1,\ldots,v_k]$、$U_{k+1}=[u_1,\ldots,u_{k+1}]$，则

$$
AV_k=U_{k+1}\overline B_k,\qquad
\overline B_k=\begin{pmatrix}
\alpha_1&&\\
\beta_2&\ddots&\\
&\ddots&\alpha_k\\
&&\beta_{k+1}
\end{pmatrix}\in\mathbb R^{(k+1)\times k}.
$$

对所有已生成右向量，$\alpha_j>0$，故该下双对角矩阵满列秩。若再执行下一次 $p_{k+1}$ 的计算，得到 $\alpha_{k+1}$，则

$$
A^TU_{k+1}=V_k\overline B_k^T+\alpha_{k+1}v_{k+1}e_{k+1}^T
$$

（若 $\alpha_{k+1}=0$，末项为零，不定义不存在的 $v_{k+1}$）。

与第188章不同，这里的第一右方向由 $A^Tb$ 产生。从两条标量递推合并，

$$
A^TAv_j=\alpha_j\beta_jv_{j-1}
 +(\alpha_j^2+\beta_{j+1}^2)v_j
 +\beta_{j+1}\alpha_{j+1}v_{j+1},
$$

$j=1$ 时第一项省略。由此和正交性，$\operatorname{ran}V_k$ 恰是 $\mathcal K_k(A^TA,A^Tb)$（在对应完整步骤存在时）；并且 $\operatorname{ran}V_k\subset\operatorname{ran}A^T$。正规矩阵在这里是子空间的数学描述，而不要求实际形成它。

## 189.2 大问题等价于小双对角最小二乘

对任意 $x=V_ky$，利用 $b=\beta_1U_{k+1}e_1$，

$$
\|b-Ax\|_2=\|\beta_1e_1-\overline B_k y\|_2 .
$$

因此 LSQR 的第 $k$ 步可定义为选择唯一的小最小二乘解

$$
y_k=\arg\min_y\|\beta_1e_1-\overline B_ky\|_2,\qquad x_k=V_ky_k.
$$

唯一性来自 $\overline B_k$ 满列秩。实际实现常用 Givens 转动逐步更新这个小问题，而不需要每步重新分解完整 $\overline B_k$；最小二乘的上述等价性不依赖具体采用何种正交消元。由于精确子空间逐级包含，$\|b-Ax_k\|_2$ 单调不增。但拟合残差单调下降不能推出解向量误差同样单调，更不能自动消除噪声对小奇异方向的放大作用。

这一子空间极小化也说明它与正规方程共轭梯度法的关系。在 $\operatorname{ran}A^T$ 上，$A^TA$ 正定，只要 $A$ 非零；因为 $x$ 同时属于 $\operatorname{ran}A^T=(\ker A)^\perp$ 和 $\ker A$ 就只能为0，故非零 $x$ 使 $x^TA^TAx>0$。从0开始的正规方程共轭梯度法（CGLS）在 $\mathcal K_k(A^TA,A^Tb)$ 上最小化以正规算子为 Hessian 的二次函数

$$
\tfrac12x^TA^TAx-x^TA^Tb
=\tfrac12\|Ax-b\|_2^2-\tfrac12\|b\|_2^2.
$$

所以在精确算术中，同一完整 Krylov 子空间的 CGLS 与 LSQR 极小向量相同；两者的浮点实现和舍入传播却不必相同。若 $A^Tb=0$，初始 $\alpha_1=0$，0已经是最小范数最小二乘解，不需要运行这些递推。

## 189.3 小正规残差如何恢复真实原正规残差

记 $d_k=\beta_1e_1-\overline B_k y_k$，原拟合残差 $r_k=b-Ax_k=U_{k+1}d_k$。由于小问题已经做了精确极小化，$\overline B_k^Td_k=0$，所以

$$
A^Tr_k=A^TU_{k+1}d_k
=\alpha_{k+1}v_{k+1}(d_k)_{k+1}.
$$

它给出原正规方程残差范数的单分量公式

$$
\|A^T(b-Ax_k)\|_2=\alpha_{k+1}|(d_k)_{k+1}|,
$$

其中 $\alpha_{k+1}=0$ 时范数为0，正好认证已满足正规方程。若小最小二乘只是近似求解，应额外计入 $\|\overline B_k^Td_k\|_2$。若左右矩阵递推本身有误差，还要直接认证原正规残差，不能只使用精确代数关系的单分量公式。

两种正常的精确停止有不同含义：

- 若 $\beta_{k+1}=0$，仍有 $AV_k=U_k B_k$，其中方形下双对角 $B_k$ 对角元均非零，故可在小空间精确求 $B_k y=\beta_1e_1$，恢复原一致方程 $Ax=b$ 的一个解。
- 若 $\alpha_{k+1}=0$、$\beta_{k+1}>0$，则正规残差恰为0，说明小空间已能得到原最小二乘解，即使拟合残差不为0。

两者恢复的向量均属于 $\operatorname{ran}A^T$，所以是对应问题的最小范数解。原因是任意两个原最小二乘解之差属于 $\ker A$（正规方程相减后取内积得 $\|A(x-x')\|=0$），而 $\operatorname{ran}A^T$ 与它正交。

## 189.4 从正规残差到最小范数解的距离

设 $x^\dagger$ 是唯一的原最小范数最小二乘解，$A$ 非零且已知最小正奇异值的正下界 $s_*>0$。由于 $x_k,x^\dagger\in\operatorname{ran}A^T$，误差 $e=x_k-x^\dagger$ 也在这个子空间，故原正规残差满足

$$
A^T(Ax_k-b)=A^TAe,\qquad
\|A^TAe\|_2\ge s_*^2\|e\|_2 .
$$

因而

$$
\|x_k-x^\dagger\|_2\le\|A^T(Ax_k-b)\|_2/s_*^2 .
$$

若 $A=0$，则 $x^\dagger=0$，没有必要使用正谱下界。若候选 $x$ 可能有未知零空间分量，正规残差无法控制该分量，需要另外控制它到 $\operatorname{ran}A^T$ 的距离。还有一种拟合误差关系：由 $A^T(Ax^\dagger-b)=0$，$Ax^\dagger-b$ 垂直于 $\operatorname{ran}A$，故

$$
\|Ax_k-b\|_2^2=\|Ax^\dagger-b\|_2^2+\|Ae\|_2^2 .
$$

在最小范数子空间内，若已知不可消除残差 $\|Ax^\dagger-b\|_2$，还可通过 $\|Ae\|_2\ge s_*\|e\|_2$ 直接认证距离。两个证书着眼的信息不同：第一个只依赖正规残差与正谱下界，第二个利用另外已知的最优拟合残差。一旦正谱下界极小，这类解向量认证可能很保守，提示需要考虑正则化，而非仅压低拟合残差。

## 习题

<div data-mb-exercise="ch189-ex01">

设 $A=\operatorname{diag}(2,1)$、$b=(1,1)^T$，手算从左启动的 $\beta_1,u_1,\alpha_1,v_1,\beta_2,u_2$，写第一步小最小二乘，求 $x_1$，并与直接在 $\operatorname{span}(A^Tb)$ 中极小化比较。

</div>

<div data-mb-exercise="ch189-ex02">

证明第189.2节的 LSQR 拟合残差单调不增，并证明当 $A$ 秩亏时从零开始的子空间极小向量仍属于 $\operatorname{ran}A^T$。指出这一条件为什么对第189.4节的距离证书不可省略。

</div>

<div data-mb-exercise="ch189-ex03">

设 $A=\begin{pmatrix}2&0\\0&0\end{pmatrix}$、$b=(3,4)^T$，求左启动的第一对向量及下一左向量，检查 $\alpha_2$，求小最小二乘解及原残差。说明该停止属于哪一类并核对最小范数性质。

</div>

<div data-mb-exercise="ch189-ex04">

若已证最小正奇异值不小于0.1，精确小最小二乘后的末分量 $(d_k)_{k+1}=0.002$、$\alpha_{k+1}=0.3$，计算原正规残差及最小范数解距离上界。若仅将最小正奇异值下界改成0.01，重新计算并解释差别。

</div>

<div data-mb-exercise="ch189-ex05">

构造秩亏最小二乘问题中两个候选，正规残差都为0，但其中一个距最小范数解任意远；说明采用精确 LSQR 从零出发的子空间性质如何排除此反例。

</div>

[本章习题解答](SOLUTIONS.md#第一百八十九章)
