# 第二百四十九章 BiCG 的双正交残量、双共轭方向与停机判据

非对称 GMRES 的正交基一般随着迭代不断增长。若希望减少储存量，可以放弃逐步最小残量的条件，改为同时建立原算子与转置算子的两条短递推。双共轭梯度 BiCG 正是这样一种构造。它在精确算术中维持双正交关系，却可能在原方程明明可逆、尚未求解时遇到零分母。因此必须把递推恒等式、成立条件和故障判据放在一起理解。

## 249.1 原方向与影子方向的两条递推

本章先在实数精确算术中讨论。设 $A\in\mathbb R^{n\times n}$ 可逆，$Ax=b$，初始残量 $r_0=b-Ax_0\ne0$。另选影子起始向量 $\widetilde r_0$，假设 $\rho_0=\widetilde r_0^Tr_0\ne0$。令 $p_0=r_0$、$\widetilde p_0=\widetilde r_0$。在第 $j$ 步形成

$$
\rho_j=\widetilde r_j^T r_j,\qquad
d_j=\widetilde p_j^T A p_j,\qquad
\alpha_j=\rho_j/d_j .
$$

暂假设 $\rho_j,d_j$ 非零，更新

$$
\begin{aligned}
x_{j+1}&=x_j+\alpha_j p_j,\\
r_{j+1}&=r_j-\alpha_j Ap_j,\\
\widetilde r_{j+1}&=\widetilde r_j-\alpha_j A^T\widetilde p_j.
\end{aligned}
$$

从 $r_0=b-Ax_0$ 开始归纳可见，精确递推中的 $r_{j+1}$ 就是新点的真实残量。影子递推不需要额外解一个有意义的物理方程；它主要提供与原搜索空间配对的检验向量。

若 $r_{j+1}=0$，原方程已经求解，可以停止。否则需要检查下一步的 $\rho_{j+1}$。在非零的条件下，令

$$
\beta_j=\frac{\widetilde r_{j+1}^T r_{j+1}}{\rho_j},
\qquad
p_{j+1}=r_{j+1}+\beta_jp_j,\quad
\widetilde p_{j+1}=\widetilde r_{j+1}+\beta_j\widetilde p_j .
$$

每一步主要需要一次 $A$ 作用与一次 $A^T$ 作用，并保存有限数量的向量。与 GMRES 不同，残量并未在原 Krylov 空间中直接极小化欧氏范数，因此这种储存优势伴随着不同的收敛行为和失效方式。

## 249.2 双正交与双共轭的精确归纳

假定截至所讨论步骤，所需分母均非零，且尚未得到零残量。我们证明

$$
\widetilde r_i^T r_j=0\ (i\ne j),\qquad
\widetilde p_i^T A p_j=0\ (i\ne j).
$$

称前者为双正交，后者为双共轭。为便于归纳，也同时维持 $r_j$ 对所有旧 $\widetilde p_i$ 正交，以及 $\widetilde r_j$ 对所有旧 $p_i$ 正交，即 $i<j$。

第0步无需核对旧方向。假设在第 $j$ 步之前已有这些性质。由 $\widetilde p_j=\widetilde r_j+\beta_{j-1}\widetilde p_{j-1}$（$j=0$ 时直接相等），可知 $\widetilde p_j^T r_j=\rho_j$。于是对 $i<j$，

$$
\widetilde p_i^T r_{j+1}
=\widetilde p_i^T r_j-\alpha_j\widetilde p_i^T A p_j=0 .
$$

当 $i=j$ 时，右侧等于 $\rho_j-\alpha_jd_j=0$，故 $r_{j+1}$ 垂直于全部 $\widetilde p_0,\ldots,\widetilde p_j$。同理，应用影子更新并交换原、影子角色，得到 $\widetilde r_{j+1}$ 垂直于全部 $p_0,\ldots,p_j$。由于每个影子残量都能由当步及前一步影子方向表示，且原残量同样能由原方向表示，便获得新残量与所有旧对应残量的双正交关系。

还需核对新增搜索方向的双共轭。由影子残量更新，对于 $i\le j$ 有

$$
\widetilde p_i^T A r_{j+1}
=\frac{(\widetilde r_i-\widetilde r_{i+1})^T r_{j+1}}{\alpha_i}.
$$

当 $i<j$ 时，两项均由刚证明的残量双正交而为零；当 $i=j$ 时，右侧为 $-\rho_{j+1}/\alpha_j$。考虑 $p_{j+1}=r_{j+1}+\beta_jp_j$，对 $i<j$ 的附加项因旧双共轭关系而为零；对 $i=j$ 有

$$
\widetilde p_j^T A p_{j+1}
=-\rho_{j+1}/\alpha_j+\beta_j d_j=0,
$$

最后一步利用 $\beta_j=\rho_{j+1}/\rho_j$ 和 $\alpha_j=\rho_j/d_j$。同样从原残量的更新出发得到 $\widetilde p_{j+1}^T A p_i=0$。这完成归纳，而没有把 $A$ 当成对称矩阵。

## 249.3 这是一个 Petrov–Galerkin 搜索

由短递推直接归纳，$p_j,r_j\in\mathcal K_{j+1}(A,r_0)$、$\widetilde p_j,\widetilde r_j\in\mathcal K_{j+1}(A^T,\widetilde r_0)$。若 $\rho_i\ne0$ 对 $i=0,\ldots,j$ 成立，则原残量组和影子残量组都线性无关：将原残量的线性组合等于零左乘每一个 $\widetilde r_i^T$，只剩一个非零对角项，故相应系数为零。影子组的证明对称。又因为 $p_i=r_i+\beta_{i-1}p_{i-1}$ 是单位对角的三角基变换，两组原方向和影子方向分别也张成这两个 Krylov 空间。

因此在第 $m$ 步完成后，$x_m-x_0\in\mathcal K_m(A,r_0)$，其残量垂直于 $\mathcal K_m(A^T,\widetilde r_0)$。这是以不同的空间作为校正空间和检验空间的 Petrov–Galerkin 条件。令 $P_m=[p_0,\ldots,p_{m-1}]$、$\widetilde P_m=[\widetilde p_0,\ldots,\widetilde p_{m-1}]$，则投影系数矩阵

$$
\widetilde P_m^T A P_m=\operatorname{diag}(d_0,\ldots,d_{m-1}).
$$

若各 $d_i$ 非零，小投影方程有唯一的系数解。短递推的数学作用就是构造使此投影关系对角化的双向基。若整个过程无故障直到完成 $n$ 步，由 $\rho_i\ne0$ 得到完整的 $n$ 个独立影子方向，最终残量垂直于全空间，只能为零。不过这种有限步结论以没有提前发生失效为前提。

## 249.4 两类真实的故障反例

一类故障是 $d_j=0$ 而 $\rho_j\ne0$，因此无法计算当前 $\alpha_j$。例如

$$
A=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
r_0=\widetilde r_0=e_1,
$$

有 $\rho_0=1$，但 $d_0=e_1^TAe_1=0$。矩阵可逆且残量非零，BiCG 却不能按普通递推继续。这属于投影分母故障，而不是原方程不可解。

另一类是先完成一步，再遇到 $\rho_{j+1}=0$ 而 $r_{j+1}\ne0$。例如

$$
A=\begin{pmatrix}2&1\\0&1\end{pmatrix},\qquad
r_0=\widetilde r_0=(1,1)^T .
$$

有 $\rho_0=2$、$Ap_0=(3,1)^T$、$d_0=4$，所以 $\alpha_0=1/2$。原残量为 $(-1/2,1/2)^T$，但 $A^T\widetilde p_0=(2,2)^T$，影子残量变成零。因此 $\rho_1=0$ 而原方程仍有非零残量。即便初始影子与原残量完全相同，也不能排除此类故障。

数值计算中，还应监测相对很小的分母，例如 $|\rho_j|/(\|\widetilde r_j\|_2\|r_j\|_2)$ 和 $|d_j|/(\|\widetilde p_j\|_2\|Ap_j\|_2)$（分母非零时）。这些量揭示接近正交的内积可能产生的脆弱性。它们并不是原方程条件数的估计，也不能单独给出统一收敛判据。确有故障时应该核对原残量，再采用重新选影子并重启、不同的双 Lanczos 保护策略，或者适合该问题的其他求解方法。

## 249.5 对称正定时怎样回到共轭梯度

若 $A=A^T\succ0$ 且 $\widetilde r_0=r_0$，由两条对称递推归纳可知 $\widetilde r_j=r_j$、$\widetilde p_j=p_j$。此时

$$
\rho_j=\|r_j\|_2^2,\qquad d_j=p_j^TAp_j,
$$

二者在非零残量、非零搜索方向时均为正，BiCG 退化成标准共轭梯度递推。从上一章式的投影观点看，原空间和影子空间也变成同一个空间。这一退化说明短递推在正定情形具有额外的稳定代数结构，但普通非对称问题不应继承这些未经证明的正性及能量误差单调性。

## 习题

<div data-mb-exercise="ch249-ex01">

取 $A=\begin{pmatrix}3&1\\0&2\end{pmatrix}$、$b=(1,1)^T$、$x_0=0$、$\widetilde r_0=e_1$。计算第一步的 $\alpha_0,r_1,\widetilde r_1,\beta_0$，再计算 $p_1,\widetilde p_1$ 及第二步解，并核对双共轭关系。

</div>

<div data-mb-exercise="ch249-ex02">

假设前 $m$ 步均无故障且 $\rho_i\ne0$ 对 $i=0,\ldots,m-1$ 成立，由残量双正交证明 $\{r_0,\ldots,r_{m-1}\}$ 线性无关，并说明它们为何张成 $\mathcal K_m(A,r_0)$。

</div>

<div data-mb-exercise="ch249-ex03">

设 $A=\begin{pmatrix}0&-2\\1&0\end{pmatrix}$、$r_0=(1,0)^T$。比较选择 $\widetilde r_0=e_1$ 与 $\widetilde r_0=(1,1)^T$ 时第一步的 $\rho_0,d_0,\alpha_0$，说明改变影子起点能否解除第一种具体故障。

</div>

<div data-mb-exercise="ch249-ex04">

取 $A=\begin{pmatrix}3&2\\0&1\end{pmatrix}$、$r_0=\widetilde r_0=(1,1)^T$。求第一步原残量和影子残量，判断是否遇到零内积分母故障，以及原方程是否已求解。

</div>

<div data-mb-exercise="ch249-ex05">

若 $A$ 对称正定且 $\widetilde r_0=r_0$，证明当 $r_j\ne0$ 且此前无故障时 $p_j\ne0$，从而 $\rho_j,d_j>0$。为什么这个论证不能应用到对称不定矩阵？

</div>

[本章习题解答](SOLUTIONS.md#第二百四十九章)
