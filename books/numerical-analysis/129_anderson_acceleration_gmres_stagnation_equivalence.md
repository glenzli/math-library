# 第一百二十九章 Anderson 加速的线性固定点形式、GMRES 等价与停滞

随机块和异步迭代可以降低更新成本，但有时更重要的是利用过去的迭代信息改善下一步方向。Anderson 加速通过残差最小二乘构造若干过去状态的仿射组合，再对组合做固定点更新。本章在线性情形精确分析它与 Krylov 子空间最小残差法 GMRES 的关系，尤其说明等价性为什么依赖没有发生停滞，不能把两种算法在所有情况下简单等同。

## 129.1 固定点及仿射残差最小化

设 $F:\mathbb R^d\to\mathbb R^d$ 为仿射映射

$$
F(x)=Gx+c,\qquad A=I-G,
$$

假设 $A$ 可逆，故有唯一固定点 $x^\star=A^{-1}c$。采用残差记号

$$
r(x)=F(x)-x=c-Ax .
$$

不假设 $F$ 为收缩映射，因为本章首先研究代数结构。普通 Picard 迭代为 $x^{k+1}=F(x^k)=x^k+r(x^k)$。从一个初值 $x^0$ 出发，定义全记忆 Anderson 迭代：给定 $x^0,\ldots,x^k$，在仿射系数满足 $\sum_{i=0}^k\alpha_i=1$ 下求

$$
\min_{\alpha}\left\|\sum_{i=0}^k\alpha_i r(x^i)\right\|_2,
\quad
\bar x^k=\sum_{i=0}^k\alpha_i x^i,\qquad
x^{k+1}=\sum_{i=0}^k\alpha_i F(x^i).
$$

不要求系数非负，因此这是仿射组合而不是凸组合。在线性情形，仿射条件保证

$$
\sum_i\alpha_i r(x^i)=r(\bar x^k),\qquad
x^{k+1}=F(\bar x^k)=\bar x^k+r(\bar x^k).
$$

所以 $\bar x^k$ 恰是在这些状态的仿射包上使残差范数最小的点。最小点存在且唯一：仿射包是闭仿射子空间，$A$ 可逆，将其映到闭仿射子空间；求残差最小等价于在仿射空间 $A(\operatorname{aff}\{x^i\})$ 中找最近于 $c$ 的点。这个唯一性是关于 $\bar x^k$ 的，系数 $\alpha$ 若遇到仿射依赖，仍可能不唯一。任何最小化系数给同一个组合点及下一步。

## 129.2 小规模最小二乘的差分表示

为计算上述组合，可使用历史差

$$
\Delta x^i=x^{i+1}-x^i,\qquad
\Delta r^i=r(x^{i+1})-r(x^i).
$$

若只保留最近 $m$ 个差（$m\le k$），令

$$
D_k=[\Delta x^{k-m},\ldots,\Delta x^{k-1}],\qquad
Y_k=[\Delta r^{k-m},\ldots,\Delta r^{k-1}].
$$

最近 $m+1$ 个点的仿射包恰为 $x^k+\operatorname{Ran}D_k$，因为从 $x^k$ 减去任一更早状态是一串差的和，反之每个差是两个点的差。因此可将仿射组合写为 $\bar x^k=x^k-D_k\gamma$。相应残差模型 $r(x^k)-Y_k\gamma$，在线性情形恰为 $r(\bar x^k)$，因 $Y_k=-A D_k$。

所以计算步骤为解小规模最小二乘

$$
\gamma_k\in\operatorname*{arg\,min}_{\gamma\in\mathbb R^m}
\|r(x^k)-Y_k\gamma\|_2^2,
$$

再用更新

$$
\boxed{x^{k+1}=x^k+r(x^k)-(D_k+Y_k)\gamma_k.}
$$

若 $m=0$，空矩阵项为零，即普通 Picard 更新。若 $Y_k$ 列满秩，唯一系数为 $(Y_k^\mathsf TY_k)^{-1}Y_k^\mathsf T r(x^k)$；若秩亏，可取 Moore–Penrose 伪逆给的最小范数解。实际计算常用 QR 或 SVD，而不一定形成平方条件数的正规方程。

这个表示也有一种多割线解释。若 $Y_k$ 列满秩，令

$$
H_k=I-(D_k+Y_k)Y_k^\dagger .
$$

则更新为 $x^{k+1}=x^k+H_k r(x^k)$，且 $H_kY_k=-D_k$。由于残差约定是 $r=c-Ax$，理想更新矩阵为 $A^{-1}$，满足 $A^{-1}Y_k=-D_k$，所以 $H_k$ 在已观察到的差方向满足多个近似逆的割线条件。此处没有声称 $H_k$ 始终可逆或其谱始终良好。

## 129.3 Krylov 子空间和线性 GMRES

记 $r_0=r(x^0)$，若它为零则初值已精确解，以下令 $r_0\ne0$。定义

$$
\mathcal K_k=\operatorname{span}\{r_0,Ar_0,\ldots,A^{k-1}r_0\},\qquad
\mathcal K_0=\{0\}.
$$

线性 GMRES 的第 $k$ 步 $z^k$ 定义为

$$
z^k=\operatorname*{arg\,min}_{z\in x^0+\mathcal K_k}\|c-Az\|_2.
$$

由于 $A$ 可逆，它唯一；残差范数随 $k$ 非增，由嵌套子空间直接得到。GMRES 的解等价于在次数至多 $k$ 且 $p(0)=1$ 的多项式中最小化 $\|p(A)r_0\|_2$：任意 $z=x^0+v$ 有 $v=b(A)r_0$、$\deg b\le k-1$，则 $r(z)=(I-Ab(A))r_0$，反过来对任意所述 $p$ 可写 $p(t)=1-tb(t)$。

还需要一个有限终止的代数事实。设 $g$ 是首个满足 $\mathcal K_{g+1}=\mathcal K_g$ 的正整数（Krylov 阶段，至多 $d$）。当它出现，$A\mathcal K_g\subset\mathcal K_g$；因 $A$ 可逆，限制在 $\mathcal K_g$ 上同样单射，有限维推出 $A\mathcal K_g=\mathcal K_g$。又 $r_0\in\mathcal K_g$，所以 $A^{-1}r_0\in\mathcal K_g$，即真正的解 $x^\star=x^0+A^{-1}r_0$ 属于 $x^0+\mathcal K_g$。因此 $z^g=x^\star$。在这之前 $\dim\mathcal K_k=k$，$k\le g$。

## 129.4 全记忆 Anderson 与 GMRES 的精确关系

记 $\mathcal A_k=\operatorname{aff}\{x^0,\ldots,x^k\}$ 为全记忆 Anderson 的历史仿射包。总有

$$
\mathcal A_k\subset x^0+\mathcal K_k .
$$

归纳证明：初始成立。如果 $\bar x^k-x^0\in\mathcal K_k$，则 $x^{k+1}-x^0=(\bar x^k-x^0)+r_0-A(\bar x^k-x^0)\in\mathcal K_{k+1}$，故下一步仍包含关系。

现在设 GMRES 在阶数 $1,\ldots,k$ 严格改善残差范数，即 $\|r(z^j)\|_2<\|r(z^{j-1})\|_2$ 对这些 $j$ 成立。若 $\mathcal A_k=x^0+\mathcal K_k$，则由仿射最小化定义，$\bar x^k=z^k$。关键在于如何继续扩大仿射包。$x^1=x^0+r_0$，所以 $k=1$ 的仿射包等式成立。一般若 $1\le k<g$，且 GMRES 在第 $k$ 步严格降低残差，$z^k-x^0$ 不能在 $\mathcal K_{k-1}$ 内。故可唯一写为

$$
z^k-x^0=\sum_{j=0}^{k-1}\beta_j A^j r_0,\qquad \beta_{k-1}\ne0 .
$$

利用 $\bar x^k=z^k$，Anderson 下一步为

$$
x^{k+1}-x^0=(z^k-x^0)+r_0-A(z^k-x^0).
$$

在 Krylov 基 $r_0,\ldots,A^k r_0$ 中，最高阶系数为 $-\beta_{k-1}\ne0$。因 $k<g$，这些向量线性独立，所以新点不在 $x^0+\mathcal K_k$。历史仿射包至少增加一维，而之前已知它不超过 $x^0+\mathcal K_{k+1}$，两者维数相同，故 $\mathcal A_{k+1}=x^0+\mathcal K_{k+1}$。

这给出精确结论：只要 GMRES 在达到精确解之前没有残差停滞，全记忆 Anderson 满足

$$
\boxed{\bar x^k=z^k,\qquad x^{k+1}=F(z^k)}
$$

直到 GMRES 精确解所在的阶数 $g$。在 $k=g$ 处 $\bar x^g=z^g=x^\star$，故 $x^{g+1}=x^\star$。要注意 $\bar x^k$ 才等于 GMRES 点；实际 Anderson 下一状态多做了一次 $F$，一般不等于同一标号的 GMRES 迭代点。

## 129.5 停滞与一个二维反例

若 GMRES 在第 $k$ 步首次停滞，即残差范数与第 $k-1$ 步相等，且尚未为零，由子空间包含和唯一最小点知 $z^k=z^{k-1}$。在这以前的严格改善保证到第 $k$ 步已有 $\mathcal A_k=x^0+\mathcal K_k$。所以 $\bar x^k=z^k=z^{k-1}$，新的 Anderson 状态

$$
x^{k+1}=F(z^k)=F(z^{k-1})=x^k
$$

重复此前点，历史仿射包不再增加。之后的全记忆最小化总在同一包中，组合点仍为 $z^k$，实际状态继续重复，算法永远停滞。GMRES 本身却可以在更高维 Krylov 空间中继续改善。

取 $A=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$、$c=(1,0)^\mathsf T$、$x^0=0$。初始残差 $r_0=e_1$，$\mathcal K_1=\operatorname{span}\{e_1\}$。对 $z=\tau e_1$，残差 $c-Az=e_1-\tau e_2$，范数最小取 $\tau=0$，故 $z^1=z^0=0$，非零残差停滞。$\mathcal K_2=\mathbb R^2$，GMRES 第二步得到精确解 $A^{-1}e_1=-e_2$。但 Anderson 有 $x^1=e_1$、$\bar x^1=0$、$x^2=e_1=x^1$，永远不能扩大仿射包。

此例的 $G=I-A$ 不是收缩矩阵。它说明即使线性系统可逆，精确算术全记忆 Anderson 与 GMRES 的等价也不能脱离“不停滞”条件。若使用有限记忆、重新启动或数值正则化，则上述全 Krylov 包的归纳本身也不再自动成立。下一章将讨论在非线性收缩映射中如何利用实际残差验收来保留普通固定点迭代的可靠性。

## 习题

<div data-mb-exercise="ch129-ex01">

证明线性 Anderson 的仿射残差最小化和唯一组合点，说明为什么最小化系数可能不唯一。

</div>

<div data-mb-exercise="ch129-ex02">

导出历史差分最小二乘更新，给出列满秩或秩亏时的系数选取，并核对满列秩时多割线关系。

</div>

<div data-mb-exercise="ch129-ex03">

证明 GMRES 残差多项式最小化及有限 Krylov 阶段中的精确终止。

</div>

<div data-mb-exercise="ch129-ex04">

严格证明不发生停滞时全记忆 Anderson 的历史仿射包等于相应 Krylov 包，并推出其和 GMRES 的迭代关系。

</div>

<div data-mb-exercise="ch129-ex05">

计算给定二维旋转矩阵例中的 GMRES 和 Anderson 前三次状态，说明 GMRES 停滞后仍可终止，而全记忆 Anderson 会重复状态。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十九章)
