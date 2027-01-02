# 第一百三十四章　实对称正定系统的预条件共轭梯度法

正定预条件通过对称变量变换构造正定的等价系统；实际迭代无须显式计算预条件矩阵的平方根。通过将变换后方程的共轭梯度递推改写到原坐标，可将基本操作限定为矩阵向量乘法、内积及预条件方程求解。所得方法称为预条件共轭梯度法（PCG）。本章由普通共轭梯度法的变量变换导出 PCG 递推，证明其能量最优性质、有限步终止和谱等价条件下的收敛误差界。

## 134.1 预条件共轭梯度的递推公式

设 $A,M\in\mathbb R^{n\times n}$ 均实对称正定，方程为 $Ax=b$。如上一章所述，取
$$
\widehat A=M^{-1/2}AM^{-1/2},\qquad
\widehat b=M^{-1/2}b,\qquad y=M^{1/2}x.
$$
在变换后方程 $\widehat Ay=\widehat b$ 上使用第130章的普通共轭梯度法。记它的近似向量、残差和搜索方向为 $y_k,\widehat r_k,\widehat p_k$。将这些变量转换到原坐标，令
$$
x_k=M^{-1/2}y_k,\qquad r_k=b-Ax_k,\qquad
z_k=M^{-1}r_k,\qquad p_k=M^{-1/2}\widehat p_k.
$$
由 $\widehat r_k=M^{-1/2}r_k$，可得
$$
\|\widehat r_k\|^2=r_k^{\mathsf T}z_k,\qquad
\widehat p_k^{\mathsf T}\widehat A\widehat p_k=p_k^{\mathsf T}Ap_k.
$$

**定理 134.1（PCG 递推）。** 普通共轭梯度在变换后方程上的迭代，在原坐标中等价于以下递推。若 $r_0=0$ 则直接终止，否则求解 $Mz_0=r_0$，令 $p_0=z_0$。对终止前的每一步，
$$
\begin{aligned}
\alpha_k&=\frac{r_k^{\mathsf T}z_k}{p_k^{\mathsf T}Ap_k},\\
x_{k+1}&=x_k+\alpha_k p_k,\\
r_{k+1}&=r_k-\alpha_k Ap_k.
\end{aligned}
\tag{134.1}
$$
若 $r_{k+1}=0$ 则停止；否则求解 $Mz_{k+1}=r_{k+1}$，再令
$$
\beta_k=\frac{r_{k+1}^{\mathsf T}z_{k+1}}{r_k^{\mathsf T}z_k},
\qquad p_{k+1}=z_{k+1}+\beta_kp_k.
\tag{134.2}
$$

**证明。** 变换后的普通共轭梯度初始化 $\widehat p_0=\widehat r_0$，左乘 $M^{-1/2}$ 给出 $p_0=M^{-1/2}\widehat r_0=M^{-1}r_0=z_0$。普通 CG 步长为 $\|\widehat r_k\|^2/(\widehat p_k^{\mathsf T}\widehat A\widehat p_k)$，代入上述恒等式得到 (134.1) 的步长。将 $y_{k+1}=y_k+\alpha_k\widehat p_k$ 左乘 $M^{-1/2}$，得到原坐标的更新公式。由残差定义可得 $r_{k+1}=r_k-\alpha_kAp_k$。

普通 CG 搜索方向的更新系数为 $\|\widehat r_{k+1}\|^2/\|\widehat r_k\|^2$，等价于 (134.2) 中的比值。搜索方向更新 $\widehat p_{k+1}=\widehat r_{k+1}+\beta_k\widehat p_k$ 左乘 $M^{-1/2}$ 即得 $p_{k+1}=z_{k+1}+\beta_kp_k$。变换可逆，故两个递推过程逐步对应。$\square$

该递推不要求显式构造 $M^{-1/2}$ 或 $M^{-1}$ 的矩阵，仅需每步求解 $Mz_k=r_k$ 的预条件方程。预条件方程的求解成本取决于所选预条件矩阵。

## 134.2 加权正交性、终止性及能量最优性

**命题 134.2（方向共轭性、加权残差正交性与有限步终止）。** 在精确算术下的 PCG 中，终止前的各搜索方向两两 $A$ 正交，各残差两两在 $M^{-1}$ 内积下正交，即对不同的迭代指标 $i,j$，
$$
p_i^{\mathsf T}Ap_j=0,\qquad r_i^{\mathsf T}M^{-1}r_j=0.
$$
而且 PCG 至多在 $n$ 步获得精确解。

**证明。** 变换后的普通 CG 搜索方向满足 $\widehat p_i^{\mathsf T}\widehat A\widehat p_j=0$，残差满足 $\widehat r_i^{\mathsf T}\widehat r_j=0$（第130章）。代入 $\widehat p_i=M^{1/2}p_i$、$\widehat r_i=M^{-1/2}r_i$ 得到原坐标中的两条正交关系。变换后矩阵为实对称正定，故普通 CG 的有限步终止性成立；变换后残差等于零等价于原残差等于零，故原坐标中的方法亦满足有限步终止结论。$\square$

设 $r_0\ne0$。变换后方程中的第 $k$ 个修正向量所在子空间为
$$
\widehat{\mathcal K}_k
=\operatorname{span}\{\widehat r_0,\widehat A\widehat r_0,\ldots,
\widehat A^{k-1}\widehat r_0\}.
$$
对每个非负整数 $j$，
$$
M^{-1/2}\widehat A^j\widehat r_0
=(M^{-1}A)^j M^{-1}r_0,
$$
此式由 (133.2) 的相似关系逐步应用得到。因此在原坐标中的候选空间为
$$
\mathcal V_k=x_0+\mathcal K_k(M^{-1}A,M^{-1}r_0).
$$
由变换后普通 CG 的能量最小化及 (133.5) 的能量对应关系，得到 PCG 的能量最优性等式：
$$
\|x_*-x_k\|_A=\min_{x\in\mathcal V_k}\|x_*-x\|_A.
\tag{134.3}
$$
因此预条件改变了 Krylov 搜索空间，但保持了原方程的能量误差度量。设 $B=M^{-1}A$、$z_0=M^{-1}r_0$；由 (134.3) 的能量投影性质，原残差满足 $v^{\mathsf T}r_k=0$ 对所有 $v\in\mathcal K_k(B,z_0)$ 成立。这是 PCG 在原坐标中的 Galerkin 条件。若 $r_0\ne0$，设 $s$ 为 $B$ 相对于 $z_0$ 的最小多项式次数。由 $M^{-1/2}\widehat A^j\widehat r_0=B^jz_0$ 及 $M^{-1/2}$ 可逆，两个初始向量的相对零化多项式相同；由第130章的精确终止结论，首次得到精确解的步数恰为 $s$。若采用随步数变化的预条件矩阵，或仅近似求解 $Mz_k=r_k$，上述等价性未必成立，有限步终止与正交性结论须另外论证。

## 134.3 谱等价条件下的能量误差界

**定理 134.3（预条件共轭梯度的能量误差估计）。** 若实对称正定矩阵 $A,M$ 满足
$$
aM\preceq A\preceq cM,\qquad 0<a<c,
$$
则 PCG 的能量误差满足
$$
\|x_*-x_k\|_A\le
2\left(\frac{\sqrt{c/a}-1}{\sqrt{c/a}+1}\right)^k
\|x_*-x_0\|_A
\qquad(k\ge1).
\tag{134.4}
$$
若迭代已提前终止，约定后续近似向量均为精确解。若 $a=c$，PCG 一步即可得到精确解。

**证明。** 由定理 133.2，$\widehat A$ 的谱包含于 $[a,c]$。对变换后方程应用第130章的普通 CG 能量误差界，得到 $\|y_*-y_k\|_{\widehat A}$ 的对应估计。再使用 (133.5) 将两端能量范数转换到原坐标，得到 (134.4)。当 $a=c$ 时，合同变换得 $\widehat A=aI$，普通 CG 至多一步得到精确解，故 PCG 亦然。$\square$

该误差界依赖于变换后系统的条件数界 $c/a$，而非直接依赖原矩阵的谱条件数。若选用的 $M$ 给出较小的谱条件数上界，则相应误差估计得到改善。反过来，一个与 $A$ 谱等价界较差的预条件矩阵也可能增大条件数，因此任意选取正定 $M$ 并不保证加快收敛。

## 134.4 预条件矩阵整体缩放下的不变性

将预条件矩阵改为 $M'=dM$，其中 $d>0$。变换后的矩阵整体缩放为 $\widehat A'=\widehat A/d$，所以新条件数不变。进一步，精确算术下 PCG 的近似解序列也不变。

**证明。** 对相同的初始解 $x_0$，两种迭代的初始残差相同，缩放后的初始预条件向量为 $z'_0=z_0/d$，搜索方向为 $p'_0=p_0/d$。假设某次迭代满足 $x'_k=x_k,\ r'_k=r_k,\ z'_k=z_k/d,\ p'_k=p_k/d$。代入 (134.1) 可得 $\alpha'_k=d\alpha_k$，故 $\alpha'_kp'_k=\alpha_kp_k$，从而 $x'_{k+1}=x_{k+1}$、$r'_{k+1}=r_{k+1}$。若尚未终止，$z'_{k+1}=z_{k+1}/d$，而 (134.2) 的比值分子分母同时乘 $1/d$，所以 $\beta'_k=\beta_k$，再得 $p'_{k+1}=p_{k+1}/d$。由归纳法得到结论。$\square$

因此，预条件矩阵的整体正比例缩放不改变精确算术下 PCG 的近似解序列；不同特征方向的相对尺度才影响迭代的谱性质。

## 习题

<div data-mb-exercise="ch134-ex01">

**134.1** 对 $A=\operatorname{diag}(4,9)$、$M=\operatorname{diag}(2,3)$、$b=(2,3)^{\mathsf T}$、$x_0=0$，求 PCG 的初始预条件向量、搜索方向、第一步步长及迭代残差。

</div>

<div data-mb-exercise="ch134-ex02">

**134.2** 沿用习题 134.1，计算 $\beta_0$、下一搜索方向和第二步步长，证明第二步获得真实解并直接验证两个搜索方向 $A$ 正交。

</div>

<div data-mb-exercise="ch134-ex03">

**134.3** 对任何正定矩阵 $A$，取 $M=\gamma A$，其中 $\gamma>0$。直接从 PCG 公式证明从任意初值最多一步得到精确解，说明该选择通常不能降低计算成本的原因。

</div>

<div data-mb-exercise="ch134-ex04">

**134.4** 已知 $M\preceq A\preceq4M$，求 (134.4) 给出的四步能量误差比例上界，并说明这个结论需要怎样的预条件求解假设。

</div>

<div data-mb-exercise="ch134-ex05">

**134.5** 用 (134.1) 与 (134.2) 证明当预条件矩阵取为 $M=dI$（$d>0$）时，PCG 与不采用预条件的普通共轭梯度有完全相同的原坐标近似解序列，明确各方向及步长之间的比例。

</div>
