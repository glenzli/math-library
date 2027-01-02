# 第一百七十四章 锚定近端迭代的 Tikhonov 移动目标跟踪

第173章建立了静态 Tikhonov 正则化路径的强收敛性。本章研究动态锚定近端迭代，在每次迭代中仅应用一次正则化近端映射。通过分析单步收缩、相邻正则化目标之间的距离及数值求解残差，建立动态迭代的强收敛选择定理及相应的收敛率。

## 174.1 每步隐式映射与残差证书

沿用实 Hilbert 空间、极大单调算子 $A$、非空零点集合 $Z$ 和锚点 $a$。令 $z_*=P_Za$、$D=\|z_*-a\|$，对 $\varepsilon_k>0$ 定义上一章的 $z_k=z_{\varepsilon_k}$。给定初值 $x_0$ 及步长 $\tau_k>0$，每次迭代求解以下隐式包含式

$$
0\in A x_{k+1}+\varepsilon_k(x_{k+1}-a)
+\frac{x_{k+1}-x_k}{\tau_k}.
$$

合并线性项，等价的单步映射为

$$
T_k x=J_{\frac{\tau_k}{1+\tau_k\varepsilon_k} A}
\left(\frac{x+\tau_k\varepsilon_k a}{1+\tau_k\varepsilon_k}\right).
$$

由预解非扩张性，$T_k$ 定义于整个 $H$ 上且为收缩映射，其收缩因子为

$$
q_k=(1+\tau_k\varepsilon_k)^{-1}<1.
$$

又由 $z_k$ 的静态方程知 $T_k z_k=z_k$。由此得到精确单步更新的距离估计 $\|T_kx-z_k\|\le q_k\|x-z_k\|$。

允许采用非精确求解。若候选 $x_{k+1}$ 及某个 $w_{k+1}\in A x_{k+1}$ 满足

$$
r_k=w_{k+1}+\varepsilon_k(x_{k+1}-a)
+\frac{x_{k+1}-x_k}{\tau_k},\qquad\|r_k\|\le\rho_k,
$$

设 $y=T_kx_k$ 并取对应的 $w_y\in Ay$，则两个包含关系相减得

$$
r_k=(w_{k+1}-w_y)+(\varepsilon_k+1/\tau_k)(x_{k+1}-y).
$$

与 $x_{k+1}-y$ 取内积，单调性及 Cauchy–Schwarz 蕴含

$$
\boxed{\|x_{k+1}-T_kx_k\|\le
\frac{\tau_k}{1+\tau_k\varepsilon_k}\rho_k=\tau_k q_k\rho_k.}
$$

这是一种残差到位置误差的定量估计：不能直接将图方程残差 $\rho_k$ 当作位置误差。

## 174.2 移动目标跟踪的标量引理

记 $e_k=\|x_k-z_k\|$。上一章给目标漂移

$$
\|z_{k+1}-z_k\|\le
d_k:=D\frac{|\varepsilon_{k+1}-\varepsilon_k|}{\max(\varepsilon_{k+1},\varepsilon_k)}.
$$

三角不等式、残差估计和单步收缩给出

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

乘积因子趋于零，因为 $\log(1-\alpha_k)\le-\alpha_k$；于是 $\limsup e_k\le\eta$，再令 $\eta\downarrow0$ 得结论。上述证明无须假设 $\sum b_k<\infty$：扰动量与每步收缩量之比趋于零即为充分条件。

## 174.3 选择定理与典型下降日程

假设 $\varepsilon_k\to0$ 且

$$
\sum_k\frac{\tau_k\varepsilon_k}{1+\tau_k\varepsilon_k}=\infty,\qquad
\frac{d_k}{1-q_k}\to0,\qquad
\frac{\rho_k}{\varepsilon_k}\to0.
$$

注意残差与收缩量之比满足恒等式

$$
\frac{\tau_k q_k\rho_k}{1-q_k}=\frac{\rho_k}{\varepsilon_k}.
$$

由此可应用第2节的标量引理，故 $e_k\to0$。再由静态选择定理 $z_k\to z_*$，得到

$$
\boxed{x_k\to P_Z a\quad\text{强收敛}.}
$$

例如，取 $0<r<1$，

$$
\varepsilon_k=\varepsilon_0(k+1)^{-r},\qquad
0<\tau_{\min}\le\tau_k\le\tau_{\max}<\infty.
$$

存在常数 $c>0$ 使 $\alpha_k\ge c(k+1)^{-r}$，故收缩量之和发散。参数的相对变化量满足

$$
\frac{\varepsilon_k-\varepsilon_{k+1}}{\varepsilon_k}
=1-(1+1/(k+1))^{-r}\le\frac{r}{k+1},
$$

最后一个不等式由函数 $t\mapsto(1+t)^{-r}$ 的导数绝对值不超过 $r$ 得出。因此目标变化量与收缩量之比为 $O((k+1)^{r-1})\to0$。若 $\rho_k=o(\varepsilon_k)$，全部条件成立。当 $r=1$ 虽然仍保证累积收缩量发散，但上述目标变化量上界并不能保证比值趋于零；因此此证明不能判定该情形下的一般收敛性。

## 174.4 多项式跟踪率与静态误差的合成

仍用第3节日程，额外假设 $\rho_k=O((k+1)^{-1})$。于是存在 $C<\infty$ 使充分大的 $k$ 有

$$
e_{k+1}\le[1-c(k+1)^{-r}]e_k+\frac{C}{k+1}.
$$

可以取 $c$ 较小以使括号非负。令归纳上界 $M(k+1)^{r-1}$，若 $e_k$ 不超过它，则

$$
e_{k+1}\le M(k+1)^{r-1}-\frac{cM-C}{k+1}.
$$

另一方面由中值定理

$$
M[(k+1)^{r-1}-(k+2)^{r-1}]
\le M(1-r)(k+1)^{r-2}.
$$

取起始指标足够大使 $(1-r)(k+1)^{r-1}\le c/2$，再取 $M\ge2C/c$ 且使归纳假设在起始指标处成立。则归纳成立，得到

$$
\boxed{e_k=O((k+1)^{r-1}).}
$$

若还具备上一章的局部零点误差界，则静态选择偏差 $O(\sqrt{\varepsilon_k})$，故

$$
\|x_k-z_*\|=O((k+1)^{r-1}+(k+1)^{-r/2}).
$$

在上述误差估计中，$r=2/3$ 使两项达到相同收敛阶，得 $O(k^{-1/3})$。若零点唯一，上一章的静态偏差估计改为 $O(\varepsilon_k)$，同理取 $r=1/2$ 得 $O(k^{-1/2})$。这些指数是针对所得上界的优化结果，而非对全部算子与算法的最优复杂度声明。

## 174.5 两个不能忽略的失败机制

取 $H=\mathbb R$、$A=0$，此时全部点为零点，指定最近点是 $a$。若 $\tau_k=1$、$\varepsilon_k=2^{-k-1}$，从 $x_0\ne a$ 开始的准确迭代为

$$
x_k-a=(x_0-a)\prod_{j=0}^{k-1}(1+\varepsilon_j)^{-1}.
$$

由于 $\sum_j\log(1+\varepsilon_j)\le\sum_j\varepsilon_j<\infty$，乘积收敛至一个严格正数，极限不是锚点。可见静态路径恒等于锚点也不保证动态迭代的收缩量之和发散。

其次仍令 $A=0$，用满足累计收缩量发散的日程，但设每步带方向固定的残差 $r_k=\varepsilon_k b$，其中常数 $b\ne0$。代入残差方程，实际更新为

$$
x_{k+1}=q_kx_k+(1-q_k)(a+b).
$$

同样的乘积论证得 $x_k\to a+b$。此时 $\rho_k=\varepsilon_k|b|\to0$，但 $\rho_k/\varepsilon_k=|b|$ 不趋于零；残差可以改变极限所选择的锚点。两个例子都发生于最简单的极大单调算子，说明选定点收敛需要控制累积收缩量与相对残差。

## 习题

<div data-mb-exercise="ch174-ex01">

从隐式正则近端方程推导单步预解公式及收缩因子，验证静态正则解是唯一不动点。

</div>

<div data-mb-exercise="ch174-ex02">

建立图方程残差的单步位置误差估计和移动目标标量递推，证明选择定理。

</div>

<div data-mb-exercise="ch174-ex03">

验证多项式参数递减序列的收缩量发散和目标变化量与收缩量之比趋于零；当残差为 $O((k+1)^{-1})$ 时证明上述跟踪率。

</div>

<div data-mb-exercise="ch174-ex04">

对零算子构造正则化总收缩量不足和残差移动锚点两个反例，写出确切的极限。

</div>

<div data-mb-exercise="ch174-ex05">

结合局部零点误差界，计算一般和唯一零点两种情形下平衡所得收敛率的日程指数。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十四章)
