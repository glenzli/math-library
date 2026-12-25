# 第一百七十四章 锚定近端迭代的 Tikhonov 移动目标跟踪

上一章的静态方程对每个正则化强度都选出唯一点，并证明它们趋于离锚点最近的零点。但是逐步完全求解这些静态方程往往不必要。本章研究每步只求一次近端映射的动态方案，给出收缩、正则化目标漂移与实际求解残差之间的量化关系，说明什么时候能保留静态选择性质。

## 174.1 每步隐式映射与残差证书

沿用实 Hilbert 空间、极大单调算子 $A$、非空零点集合 $Z$ 和锚点 $a$。令 $z_*=P_Za$、$D=\|z_*-a\|$，对 $\varepsilon_k>0$ 定义上一章的 $z_k=z_{\varepsilon_k}$。给定初值 $x_0$ 及步长 $\tau_k>0$，每步隐式迭代解

$$
0\in A x_{k+1}+\varepsilon_k(x_{k+1}-a)
+\frac{x_{k+1}-x_k}{\tau_k}.
$$

合并线性项，等价的单步映射为

$$
T_k x=J_{\frac{\tau_k}{1+\tau_k\varepsilon_k} A}
\left(\frac{x+\tau_k\varepsilon_k a}{1+\tau_k\varepsilon_k}\right).
$$

由预解非扩张性，$T_k$ 定义于整个 $H$ 上且是收缩，收缩因子

$$
q_k=(1+\tau_k\varepsilon_k)^{-1}<1.
$$

又由 $z_k$ 的静态方程知 $T_k z_k=z_k$。这给准确求解时的单步距离 $\|T_kx-z_k\|\le q_k\|x-z_k\|$。

实际求解可不完全。若候选 $x_{k+1}$ 及某个 $w_{k+1}\in A x_{k+1}$ 满足

$$
r_k=w_{k+1}+\varepsilon_k(x_{k+1}-a)
+\frac{x_{k+1}-x_k}{\tau_k},\qquad\|r_k\|\le\rho_k,
$$

设 $y=T_kx_k$ 并取对应的 $w_y\in Ay$，则两关系相减得

$$
r_k=(w_{k+1}-w_y)+(\varepsilon_k+1/\tau_k)(x_{k+1}-y).
$$

与 $x_{k+1}-y$ 取内积，单调性及 Cauchy–Schwarz 蕴含

$$
\boxed{\|x_{k+1}-T_kx_k\|\le
\frac{\tau_k}{1+\tau_k\varepsilon_k}\rho_k=\tau_k q_k\rho_k.}
$$

这是一种残差尺度正确的验收准则：不是直接将图方程残差 $\rho_k$ 当作位置误差。

## 174.2 移动目标跟踪的标量引理

记 $e_k=\|x_k-z_k\|$。上一章给目标漂移

$$
\|z_{k+1}-z_k\|\le
d_k:=D\frac{|\varepsilon_{k+1}-\varepsilon_k|}{\max(\varepsilon_{k+1},\varepsilon_k)}.
$$

三角不等式、残差证书和单步收缩合成

$$
\boxed{e_{k+1}\le q_ke_k+d_k+\tau_k q_k\rho_k.}
$$

将 $b_k=d_k+\tau_k q_k\rho_k$、$\alpha_k=1-q_k\in(0,1)$ 代入。一般地，非负数列满足

$$
e_{k+1}\le(1-\alpha_k)e_k+b_k,\qquad
\sum_{k=0}^\infty\alpha_k=\infty,\qquad
\frac{b_k}{\alpha_k}\to0,
$$

则 $e_k\to0$。证明：任取 $\eta>0$，充分大的 $k$ 有 $b_k\le\eta\alpha_k$，故

$$
(e_{k+1}-\eta)_+\le(1-\alpha_k)(e_k-\eta)_+.
$$

连乘因子趋零，因为 $\log(1-\alpha_k)\le-\alpha_k$；于是 $\limsup e_k\le\eta$，再令 $\eta\downarrow0$ 得结论。这里没有假设 $\sum b_k<\infty$：小扰动相对于每步收缩不足的比例趋零已够。

## 174.3 选择定理与典型下降日程

假设 $\varepsilon_k\to0$ 且

$$
\sum_k\frac{\tau_k\varepsilon_k}{1+\tau_k\varepsilon_k}=\infty,\qquad
\frac{d_k}{1-q_k}\to0,\qquad
\frac{\rho_k}{\varepsilon_k}\to0.
$$

注意残差比有精确恒等式

$$
\frac{\tau_k q_k\rho_k}{1-q_k}=\frac{\rho_k}{\varepsilon_k}.
$$

这组条件正好使第2节标量引理适用，所以 $e_k\to0$。再由静态强选择 $z_k\to z_*$，得到

$$
\boxed{x_k\to P_Z a\quad\text{强收敛}.}
$$

例如取 $0<r<1$，

$$
\varepsilon_k=\varepsilon_0(k+1)^{-r},\qquad
0<\tau_{\min}\le\tau_k\le\tau_{\max}<\infty.
$$

存在常数 $c>0$ 使 $\alpha_k\ge c(k+1)^{-r}$，所以收缩量总和发散。参数相对漂移满足

$$
\frac{\varepsilon_k-\varepsilon_{k+1}}{\varepsilon_k}
=1-(1+1/(k+1))^{-r}\le\frac{r}{k+1},
$$

最后一步由函数 $t\mapsto(1+t)^{-r}$ 的导数模不超过 $r$ 得出。因此漂移与收缩之比为 $O((k+1)^{r-1})\to0$。只要 $\rho_k=o(\varepsilon_k)$，全部条件成立。这里 $r=1$ 虽保证累计收缩量发散，但这个具体漂移上界并不能保证比值趋零；本证明不判断其一般收敛性。

## 174.4 多项式跟踪率与静态误差的合成

仍用第3节日程，额外假设 $\rho_k=O((k+1)^{-1})$。于是存在 $C<\infty$ 使充分大的 $k$ 有

$$
e_{k+1}\le[1-c(k+1)^{-r}]e_k+\frac{C}{k+1}.
$$

可以取 $c$ 较小以使括号非负。令候选上界 $M(k+1)^{r-1}$，若 $e_k$ 不超过它，则

$$
e_{k+1}\le M(k+1)^{r-1}-\frac{cM-C}{k+1}.
$$

另一方面由中值定理

$$
M[(k+1)^{r-1}-(k+2)^{r-1}]
\le M(1-r)(k+1)^{r-2}.
$$

取起始指标足够大使 $(1-r)(k+1)^{r-1}\le c/2$，再取 $M\ge2C/c$ 且覆盖该起始点的实际误差。则归纳成立，得到

$$
\boxed{e_k=O((k+1)^{r-1}).}
$$

若还具备上一章的局部零点误差界，则静态选择偏差 $O(\sqrt{\varepsilon_k})$，故

$$
\|x_k-z_*\|=O((k+1)^{r-1}+(k+1)^{-r/2}).
$$

在这一估计内，$r=2/3$ 平衡两项，得 $O(k^{-1/3})$。若零点唯一，上一章的静态偏差改为 $O(\varepsilon_k)$，同理取 $r=1/2$ 得 $O(k^{-1/2})$。它们是在已证明的上界内选取指数的结果，而非对全部算子与算法的最优复杂度声明。

## 174.5 两个不能忽略的失败机制

取 $H=\mathbb R$、$A=0$，此时全部点为零点，指定最近点是 $a$。若 $\tau_k=1$、$\varepsilon_k=2^{-k-1}$，从 $x_0\ne a$ 开始的准确迭代为

$$
x_k-a=(x_0-a)\prod_{j=0}^{k-1}(1+\varepsilon_j)^{-1}.
$$

由于 $\sum_j\log(1+\varepsilon_j)\le\sum_j\varepsilon_j<\infty$，连乘趋于一个严格正数，极限不是锚点。可见静态路径恒为锚点也不保证动态收缩量积累足够。

其次仍令 $A=0$，用满足累计收缩量发散的日程，但设每步带方向固定的残差 $r_k=\varepsilon_k b$，其中常数 $b\ne0$。代入残差方程，实际更新为

$$
x_{k+1}=q_kx_k+(1-q_k)(a+b).
$$

同样的连乘论证给 $x_k\to a+b$。此时 $\rho_k=\varepsilon_k|b|\to0$，但 $\rho_k/\varepsilon_k=|b|$ 不趋零；残差刚好可以把锚定目标移走。两个例子都发生于最简单的极大单调算子，显示收缩累计和残差相对尺度的重要性。

## 习题

<div data-mb-exercise="ch174-ex01">

从隐式正则近端方程推导单步预解公式及收缩因子，验证静态正则解是唯一不动点。

</div>

<div data-mb-exercise="ch174-ex02">

建立图方程残差的单步位置误差证书和移动目标标量递推，证明选择定理。

</div>

<div data-mb-exercise="ch174-ex03">

验证多项式下降日程的收缩量发散和漂移比例趋零；当残差为 $O((k+1)^{-1})$ 时证明上述跟踪率。

</div>

<div data-mb-exercise="ch174-ex04">

对零算子构造正则化总收缩量不足和残差移动锚点两个反例，写出确切的极限。

</div>

<div data-mb-exercise="ch174-ex05">

结合局部零点误差界，计算一般和唯一零点两种情形下平衡已得收敛率的日程指数。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十四章)
