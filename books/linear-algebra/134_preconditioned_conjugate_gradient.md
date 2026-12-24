# 第一百三十四章　预条件共轭梯度法

正定预条件可以将原方程转化为一个谱条件更好的正定问题，但显式构造平方根矩阵并对每个向量作用它通常是没有必要的，也可能破坏原矩阵的简洁结构。我们希望利用这个变量变换的理论优点，在原坐标中只计算矩阵乘法、向量内积和与预条件矩阵有关的线性方程求解。这就是预条件共轭梯度法 PCG。本章从普通共轭梯度的变量变换逐项得到该方法的递推，证明其能量最优性质、有限步终止和谱等价条件下的收敛误差界。

## 134.1 从对称变换到原坐标递推

设 $A,M\in\mathbb R^{n\times n}$ 均实对称正定，方程为 $Ax=b$。如上一章所述，取
$$
\widehat A=M^{-1/2}AM^{-1/2},\qquad
\widehat b=M^{-1/2}b,\qquad y=M^{1/2}x.
$$
在变换后方程 $\widehat Ay=\widehat b$ 上使用第130章的普通共轭梯度法。记它的近似向量、残差和搜索方向为 $y_k,\widehat r_k,\widehat p_k$。将它们映回原坐标，令
$$
x_k=M^{-1/2}y_k,\qquad r_k=b-Ax_k,\qquad
z_k=M^{-1}r_k,\qquad p_k=M^{-1/2}\widehat p_k.
$$
注意 $\widehat r_k=M^{-1/2}r_k$，并由此得到
$$
\|\widehat r_k\|^2=r_k^{\mathsf T}z_k,\qquad
\widehat p_k^{\mathsf T}\widehat A\widehat p_k=p_k^{\mathsf T}Ap_k.
$$

**定理 134.1（PCG 递推）。** 普通共轭梯度在变换后方程上的迭代，在原坐标中等价于以下递推。若 $r_0=0$ 则直接终止，否则求解 $Mz_0=r_0$，令 $p_0=z_0$。对每步未停止的迭代，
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

**证明。** 变换后的普通共轭梯度初始化 $\widehat p_0=\widehat r_0$，左乘 $M^{-1/2}$ 给出 $p_0=M^{-1/2}\widehat r_0=M^{-1}r_0=z_0$。普通 CG 步长为 $\|\widehat r_k\|^2/(\widehat p_k^{\mathsf T}\widehat A\widehat p_k)$，利用上述两个等式得到 (134.1) 的步长。将 $y_{k+1}=y_k+\alpha_k\widehat p_k$ 左乘 $M^{-1/2}$，得到原坐标的更新公式。残差由定义随之满足 $r_{k+1}=r_k-\alpha_kAp_k$。

普通 CG 的下一步系数为 $\|\widehat r_{k+1}\|^2/\|\widehat r_k\|^2$，等价于 (134.2) 中的比值。搜索方向更新 $\widehat p_{k+1}=\widehat r_{k+1}+\beta_k\widehat p_k$ 左乘 $M^{-1/2}$ 即得 $p_{k+1}=z_{k+1}+\beta_kp_k$。变换可逆，因此两套过程逐步完全对应。$\square$

这个实现不要求构造 $M^{-1/2}$ 或 $M^{-1}$ 的矩阵，只需要每步求解一个形如 $Mz_k=r_k$ 的方程。选择了何种预条件矩阵，决定这一步的计算是否足够便宜。

## 134.2 正交性与原空间能量最优

**命题 134.2。** 在精确算术下的 PCG 中，未停止之前的各搜索方向两两 $A$ 正交，各残差两两在 $M^{-1}$ 度量下正交，即对不等的步指标 $i,j$，
$$
p_i^{\mathsf T}Ap_j=0,\qquad r_i^{\mathsf T}M^{-1}r_j=0.
$$
而且 PCG 最迟在 $n$ 步获得精确解。

**证明。** 变换后的普通 CG 搜索方向满足 $\widehat p_i^{\mathsf T}\widehat A\widehat p_j=0$，残差满足 $\widehat r_i^{\mathsf T}\widehat r_j=0$（第130章）。代入 $\widehat p_i=M^{1/2}p_i$、$\widehat r_i=M^{-1/2}r_i$ 即给出原坐标中两条正交关系。因为变换后的矩阵正定，普通 CG 的有限步终止性也适用；变换后残差等于零恰等价于原残差等于零，所以终止步数保证保持不变。$\square$

设 $r_0\ne0$。变换后方程中的第 $k$ 个候选修正空间是
$$
\widehat{\mathcal K}_k
=\operatorname{span}\{\widehat r_0,\widehat A\widehat r_0,\ldots,
\widehat A^{k-1}\widehat r_0\}.
$$
注意对每个非负整数 $j$，
$$
M^{-1/2}\widehat A^j\widehat r_0
=(M^{-1}A)^j M^{-1}r_0,
$$
这可由 (133.2) 的相似关系逐次得到。因此在原坐标中的候选空间为
$$
\mathcal V_k=x_0+\mathcal K_k(M^{-1}A,M^{-1}r_0).
$$
由变换后普通 CG 的能量极小化，加上 (133.5) 的能量对应关系，得到 PCG 的精确最优性：
$$
\|x_*-x_k\|_A=\min_{x\in\mathcal V_k}\|x_*-x\|_A.
\tag{134.3}
$$
这说明预条件既改变了迭代的搜索空间，也保留了原方程所使用的能量评价方式。若使用不固定的预条件矩阵或近似求解 $Mz_k=r_k$，上述逐步等价关系未必保持，此处的有限步和正交保证便不能无条件搬用。

## 134.3 谱等价条件下的误差界

**定理 134.3。** 若实对称正定矩阵 $A,M$ 满足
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
若迭代提前终止，则后续近似理解为精确解。若 $a=c$，PCG 一步即可得到精确解。

**证明。** 由定理 133.2，$\widehat A$ 的谱包含于 $[a,c]$。对变换后方程使用第130章的普通 CG 能量上界，得到 $\|y_*-y_k\|_{\widehat A}$ 的对应估计。再使用 (133.5) 将两端能量范数都变回原坐标，便得 (134.4)。当 $a=c$，合同变换得 $\widehat A=aI$，普通 CG 一步即精确，因此原坐标 PCG 也一样。$\square$

这一误差界包含的是变换后系统的条件数界 $c/a$，而不再直接包含原矩阵的谱条件数。若选用的 $M$ 具有好的谱等价界，收敛估计可随之改善。反过来，一个与 $A$ 谱等价性很差的预条件矩阵也可能使条件数变大，故不能认为插入任意一个正定 $M$ 都会加速。

## 134.4 预条件尺度的自由度

将预条件矩阵改为 $M'=dM$，其中 $d>0$。变换后的矩阵整体缩放为 $\widehat A'=\widehat A/d$，所以新条件数不变。更进一步，精确算术下 PCG 的近似解序列也不变。

**证明。** 对相同的初始解 $x_0$，两个过程的初始残差相同，新的初始预条件向量为 $z'_0=z_0/d$，搜索方向为 $p'_0=p_0/d$。假设某次迭代满足 $x'_k=x_k,\ r'_k=r_k,\ z'_k=z_k/d,\ p'_k=p_k/d$。代入 (134.1) 可得 $\alpha'_k=d\alpha_k$，故 $\alpha'_kp'_k=\alpha_kp_k$，从而 $x'_{k+1}=x_{k+1}$、$r'_{k+1}=r_{k+1}$。如果继续迭代，$z'_{k+1}=z_{k+1}/d$，而 (134.2) 的比值分子分母同时乘 $1/d$，所以 $\beta'_k=\beta_k$，再得 $p'_{k+1}=p_{k+1}/d$。归纳得到结论。$\square$

因此单纯改变预条件矩阵的整体正比例尺度，不会改变 PCG 的精确迭代结果；真正有意义的是它在不同方向上的相对伸缩。

## 习题

<div data-mb-exercise="ch134-ex01">

**134.1** 对 $A=\operatorname{diag}(4,9)$、$M=\operatorname{diag}(2,3)$、$b=(2,3)^{\mathsf T}$、$x_0=0$，求 PCG 的初始预条件残差、搜索方向、第一步步长及迭代残差。

</div>

<div data-mb-exercise="ch134-ex02">

**134.2** 沿用习题 134.1，计算 $\beta_0$、下一搜索方向和第二步步长，证明第二步获得真实解并直接验证两个搜索方向 $A$ 正交。

</div>

<div data-mb-exercise="ch134-ex03">

**134.3** 对任何正定矩阵 $A$，取 $M=\gamma A$，其中 $\gamma>0$。直接从 PCG 公式证明从任意初值最多一步得到精确解，解释这一选择为何通常没有计算上的收益。

</div>

<div data-mb-exercise="ch134-ex04">

**134.4** 已知 $M\preceq A\preceq4M$，求 (134.4) 给出的四步能量误差比例上界，并说明这个结论需要怎样的预条件求解假设。

</div>

<div data-mb-exercise="ch134-ex05">

**134.5** 用 (134.1) 与 (134.2) 证明当预条件矩阵取为 $M=dI$（$d>0$）时，PCG 与不采用预条件的普通共轭梯度有完全相同的原坐标近似解序列，明确各方向及步长之间的比例。

</div>
