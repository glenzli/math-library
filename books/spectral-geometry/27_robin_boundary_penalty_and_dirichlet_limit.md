# 第二十七章　Robin 边界罚项与 Dirichlet 极限

把一个振型在边界上的位移计入能量，小罚项只会略微改变它，大罚项则会逼它在边界接近零。但“每个固定振型的边界位移趋零”有两个不同强度的含义：只知道几个频率的极限，或能统一控制所有单位外力引起的响应。本章从同一个变分形式出发，分别证明固定编号特征值的单调极限及更强的预解算子范数收敛。

## 27.1　边界项的符号与共同变分空间

设 $\Omega\subset\mathbb R^d$ 为有界连通 $C^2$ 区域，$\nu$ 为外单位法向，记 $\gamma u$ 为 $u\in H^1(\Omega)$ 的边界迹。采用 Sobolev 迹定理和 Rellich 紧嵌入：$\gamma:H^1(\Omega)\to L^2(\partial\Omega)$ 连续，其核为 $H^1_0(\Omega)$，而 $H^1(\Omega)\hookrightarrow L^2(\Omega)$ 紧致。对 $\beta\ge0$，定义
$$
q_\beta[u]=\int_\Omega|\nabla u|^2+\beta\int_{\partial\Omega}|\gamma u|^2,
\qquad u\in H^1(\Omega).
\tag{27.1}
$$
因为加上 $\|u\|_{L^2(\Omega)}^2$ 后给与 $H^1$ 等价的平方范数，形式闭且非负。用它的内积解带单位质量项的弱方程，再借紧嵌入，得到 $L^2$ 上的正紧自伴预解算子。记对应 Robin Laplace 算子为 $H_\beta$，它的特征值依次为 $\lambda_k(\beta)$，按重数排列。对足够光滑的本征函数分部积分，弱边界条件为 $\partial_\nu u+\beta u=0$；本章的正参数对应罚项。更多一般区域上的弱形式可参阅 [Daners 的原文](https://www.maths.usyd.edu.au/u/ResearchReports/Nonlinear/Dan/robin-bound.html)。

## 27.2　每个固定编号的特征值单调上升

**定理 27.1（正 Robin 特征值的极限）。** 令 $\lambda_k^N,\lambda_k^D$ 分别是 Neumann 与 Dirichlet 特征值。则
$$
\lambda_k^N=\lambda_k(0)\le\lambda_k(\beta)\le\lambda_k^D,\qquad
\lambda_k(\beta)\ \uparrow\ \lambda_k^D\quad(\beta\to\infty).
\tag{27.2}
$$

**证明。** 同一个 $H^1$ 空间上，增大 $\beta$ 使所有 Rayleigh 商不减。用于 Robin 极小极大式的试验子空间还可以限制到 $H^1_0$；在这个较小空间上迹为零，得到 Dirichlet 上界。因而 $\lambda_k(\beta)$ 有有限极限 $L\le\lambda_k^D$。

为得反向不等式，取 $\beta_j\to\infty$，并在每个 $\beta_j$ 下选前 $k$ 个 $L^2$ 正交归一的本征函数 $u_{j,1},\ldots,u_{j,k}$。它们的 Dirichlet 能量都至多 $\lambda_k^D$，且边界迹的平方范数至多 $\lambda_k^D/\beta_j$。同时抽取子列后，$u_{j,i}$ 在 $H^1$ 弱收敛、在 $L^2$ 强收敛到 $u_i$。迹的连续性给 $\gamma u_i=0$，强收敛保留彼此正交和归一，故 $u_i$ 张成 $k$ 维 Dirichlet 试验空间。对固定系数 $c_i$，本征函数的形式交叉项为零，给
$$
q_{\beta_j}\left[\sum_{i=1}^k c_i u_{j,i}\right]
\le\lambda_k(\beta_j)\sum_{i=1}^k |c_i|^2.
$$
梯度范数的弱下半连续性使极限组合的能量不超过 $L$ 乘同一个平方系数和。Dirichlet 极小极大式于是给 $\lambda_k^D\le L$。证明没有要求重根的各个本征向量唯一；真正用的是每一步都有那一整组正交向量。

## 27.3　Robin 罚项下的统一预解比较

记 $R_\beta=(H_\beta+1)^{-1}$，$R_D=(H_D+1)^{-1}$，其中 $H_D$ 是 Dirichlet Laplace 算子。

**定理 27.2（预解算子范数收敛）。** 有 $\|R_\beta-R_D\|_{L^2\to L^2}\to0$。

**证明。** 取任意 $\beta_j\to\infty$ 和一列 $L^2$ 范数至多一的外力 $f_j$。经过子列让 $f_j\rightharpoonup f$，置 $u_j=R_{\beta_j}f_j$。在弱方程中以 $u_j$ 作测试，Cauchy–Schwarz 不等式给
$$
\|u_j\|_{H^1}^2+\beta_j\|\gamma u_j\|_{L^2(\partial\Omega)}^2
=\operatorname{Re}\langle f_j,u_j\rangle
\le\|u_j\|_{H^1}.
$$
故 $u_j$ 在 $H^1$ 有界、迹趋零。再取子列使 $u_j$ 在 $L^2$ 强收敛、在 $H^1$ 弱收敛到 $u\in H^1_0$。针对任意 $v\in H^1_0$ 测试，边界项在每个 $j$ 已为零；传到极限就是 Dirichlet 的带质量项弱方程，故 $u=R_D f$。另一方面 $R_D$ 紧，$R_Df_j\to R_D f$ 强收敛。若范数差不趋零，就能选择 $\beta_j,f_j$ 使 $\|(R_{\beta_j}-R_D)f_j\|$ 始终超过一个固定正数，与刚得到的子列极限矛盾。

**例 27.3（区间的第一根）。** 区间 $(-a,a)$ 采用两端相同的罚系数 $\beta>0$。二端的外法向导数符号相反，因此正解可取偶函数 $\cos(kx)$，边界条件为 $k\tan(ka)=\beta$。在 $0<ka<\pi/2$，左端从零严格增至无穷，给唯一根。奇函数 $\sin(kx)$ 的条件是 $k\cot(ka)=-\beta$，在该范围不可能成立。零也不是特征值：能量为零必同时常值且迹为零。反射保持边界条件，故按奇偶分解已涵盖所有可能的更低根，偶根确为第一特征值的平方根。它随 $\beta$ 增长而趋于 $\pi/(2a)$。

## 习题

<div data-mb-exercise="ch27-ex01">

证明当 $\beta\downarrow0$ 时，$\lambda_1(\beta)/\beta\to|\partial\Omega|/|\Omega|$。提示：先用常值试探，再看第一特征函数的梯度。

</div>

<div data-mb-exercise="ch27-ex02">

在例 27.3 的区间上，从根方程求 $\beta\downarrow0$ 的 $\lambda_1(\beta)$ 一阶项，以及 $\beta\to\infty$ 时 $\lambda_1(\beta)$ 与 Dirichlet 第一特征值之差的首项。

</div>

<div data-mb-exercise="ch27-ex03">

将区域整体按长度因子 $s>0$ 放大。给出 $\lambda_k^{\,s\Omega}(\beta)$ 与原区域特征值的精确关系，说明 Robin 系数为什么不能在长度缩放下当作无量纲数。

</div>

<div data-mb-exercise="ch27-ex04">

在固定 $\beta>0$ 下，令 $E_k$ 是前 $k$ 个 Robin 本征函数的张成空间。证明对全部 $u\in E_k$ 同时有 $\|\gamma u\|_{L^2(\partial\Omega)}\le(\lambda_k^D/\beta)^{1/2}\|u\|_{L^2(\Omega)}$。

</div>

<div data-mb-exercise="ch27-ex05">

在区间 $(0,L)$ 只于 $0$ 设置正 Robin 罚项，$L$ 端保持 Neumann。写出第一特征根方程并求其 $\beta\to\infty$ 的极限；比较两端都变 Dirichlet 的情形。

</div>
