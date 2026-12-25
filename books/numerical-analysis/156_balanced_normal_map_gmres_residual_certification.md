# 第一百五十六章 平衡后怎样认证 Krylov 内层的精度

对非对称 Newton 矩阵，线性求解器告诉我们“残差已经降了一个数量级”，却没说降的是哪一个方程的残差。如果实际内层求的是平衡过的系统，残差还要通过恢复算子才能变成外层可用的证据。反过来，平衡也为内层带来了一个实质好处：不必假设矩阵正规或可对角化，只用强单调下界就能给最小残差迭代一个明确的收缩速度。两步连起来，可以事先给出内层预算，最后仍用原方程验收。

## 156.1 先用一次定步迭代给出可保证的速度

设 $M\in\mathbb R^{n\times n}$（$n\ge1$），$v^TMv\ge\gamma\|v\|^2$、$\|M\|\le\Lambda$ 对所有 $v\in\mathbb R^n$，其中 $0<\gamma\le\Lambda$。这些条件也适用于[第155章](155_square_root_balancing_normal_map_newton_systems.md)的平衡矩阵，不要求对称。定义

$$
q_\omega=\sqrt{1-2\omega\gamma+\omega^2\Lambda^2},\qquad \omega>0 .
$$

展开平方得

$$
\|(I-\omega M)v\|^2
=\|v\|^2-2\omega v^TMv+\omega^2\|Mv\|^2
\le q_\omega^2\|v\|^2 .
$$

于是 $0<\omega<2\gamma/\Lambda^2$ 时 $q_\omega<1$。在可由该估计认证的参数里，取 $\omega_*=\gamma/\Lambda^2$ 使二次式最小，得 $q_*=\sqrt{1-\gamma^2/\Lambda^2}$。这不是声称找到了实际矩阵的最佳迭代步长，只是优化了这条只用 $\gamma,\Lambda$ 的上界。

给定右端 $b$ 和初值 $y^0$，记 $r^0=b-My^0$。固定步长更新 $y^{j+1}=y^j+\omega(b-My^j)$ 后，残差满足 $r^{j+1}=(I-\omega M)r^j$，故 $\|r^j\|\le q_\omega^j\|r^0\|$。这个迭代无需作为最终选择；它会成为能在 Krylov 空间中明确展示的候选。

## 156.2 最小残差法不会差于这个候选

对整数 $j\ge1$，定义 $\mathcal K_j=\operatorname{span}\{r^0,Mr^0,\ldots,M^{j-1}r^0\}$，并约定 $\mathcal K_0=\{0\}$。这里 GMRES 指在 $y^0+\mathcal K_j$ 上精确最小化 $\|b-My\|$ 的迭代。最小点存在，因为仿射空间在有限维闭，且 $\|b-My\|\ge\gamma\|y\|-\|b\|$；范数平方沿不同 $y$ 严格凸，因为 $M$ 可逆，故最小点唯一。$r^0=0$ 时可以立即返回 $y^0$。

**定理（只靠强单调性的 GMRES 残差界）。** 以上假设下，GMRES 的第 $j$ 步残差范数不超过 $q_*^j\|r^0\|$。若分为多轮重启，每轮以当前残差重新建空间，则相同的界适用于所有轮中实际累积的步数。在 $q_*=0$ 的退化情形，一步已能使残差为零；$j=0$ 时按原范数理解。

**证明。** 第156.1节的定步候选满足 $r^i=(I-\omega M)^i r^0$，是关于 $M$ 的次数至多 $i$ 的多项式作用到 $r^0$。所以它的第 $j$ 个点与初值之差为 $\omega\sum_{i=0}^{j-1}r^i\in\mathcal K_j$。GMRES 的最小残差不大于这个候选；选择 $\omega=\omega_*$ 即得结论。每轮重启以自己的 $r^0$ 重复同一论证，轮与轮的因子相乘，指数等于累计步数。若 $q_*=0$，第一次候选残差已经为零；GMRES 也达到零。证毕。

这里不使用矩阵特征向量的条件数，也不需要讨论非正规矩阵的谱暂态。另一方面，精确最小化模型不是浮点计算的自证：若正交化受舍入影响，最终仍要直接再计算一次实际残差。

## 156.3 从辅助范数决定内层何时停

回到 $G=I+BD$、$E=D^{1/2}$ 的 Newton 系统，要解 $Gp=r$。取 $b=Er$、$M=I+EBE$。只要能应用 $E$ 与 $A$，乘 $M$ 可按 $v\mapsto v+EB(Ev)$ 计算，不需要求出 $E^{-1}$；例如光滑象限的对角 $D$ 中，两次 $E$ 都是逐坐标乘法。内层 GMRES 中采用 $b-My$ 的残差号差，恢复 $\widetilde p=r-BE\widetilde y$ 后，[第155章](155_square_root_balancing_normal_map_newton_systems.md)的等式写成

$$
G\widetilde p-r=BE(b-M\widetilde y),\qquad
\|G\widetilde p-r\|\le \kappa_E\|b-M\widetilde y\|,\quad \kappa_E=\|BE\|\le\|B\|.
$$

若外层要求实际线性残差不超过 $\xi>0$，$\kappa_E=0$ 时 $G=I$（由 $BD=(BE)E=0$），直接返回 $p=r$。如果 $\kappa_E>0$，只要 $\|b-M\widetilde y\|\le\xi/\kappa_E$ 就够了，用已知的 $\kappa_E$ 上界替代也安全。

在精确算术、$0<q_*<1$ 时，从初始残差 $r^0$ 给出的充分内层步数是满足

$$
q_*^j \kappa_E\|r^0\|\le\xi
$$

的最小非负整数。如果初始证书已达标，取 $j=0$；否则取 $\lceil\log(\kappa_E\|r^0\|/\xi)/(-\log q_*)\rceil$。若 $q_*=0$ 且初值未达标，$j=1$ 足够。这个预算可能保守；若已实际算得 $BE(b-M\widetilde y)$，它比传递范数上界更精确。当用于上一章的光滑尺度续算时，$\xi$ 应取当前尺度许可的绝对线性误差，而不是把各阶段都强行求同样的绝对残差。

## 156.4 第一轮下降为何还不够

令 $A=\begin{pmatrix}1&-3\\3&1\end{pmatrix}$、$a=1$、$D=\operatorname{diag}(1,1/4)$。则

$$
G=\begin{pmatrix}1&-3/4\\3&1\end{pmatrix},\qquad
M=\begin{pmatrix}1&-3/2\\3/2&1\end{pmatrix}.
$$

平衡矩阵的对称部分为 $I$，且 $M^TM=(13/4)I$，所以可用 $\gamma=1,\ \Lambda=\sqrt{13}/2$，据此 $q_*=3/\sqrt{13}$。取 $r=(2,0)^T,y^0=0$，内层右端为 $Er=(2,0)^T$。一步 GMRES 搜索 $(u,0)^T$，使 $(2-u)^2+(3u/2)^2$ 最小；求导给 $u=8/13$。内层残差为 $(18/13,-12/13)^T$，范数 $6/\sqrt{13}$，恰为上述上界，且小于初始范数2。

然而，恢复到原方程得到 $\widetilde p=(2,-24/13)^T$，实际残差 $(18/13,54/13)^T$，其范数 $18\sqrt{10}/13$ 大于原右端范数2。这里并没有违反任何内层收缩结论：**两个范数观测的是不同的残差**。只有把恢复算子的作用算进去，才能决定这一步是否足以作为外层的近似 Newton 解。

## 习题

<div data-mb-exercise="ch156-ex01">

独立重做第156.1节的平方估计，求出使上界最小的 $\omega$。若 $\gamma=\Lambda$，应怎样理解 $q_*=0$？证明此时的矩阵实际上等于 $\gamma I$。

</div>

<div data-mb-exercise="ch156-ex02">

对第156.4节的算例，验证两步 Krylov 空间已经是整个 $\mathbb R^2$，求辅助系统的精确解，并恢复原系统的 $p$。比较它与一步 GMRES 的恢复值，指出原系统残差大主要来自哪个被遗漏的辅助坐标。

</div>

<div data-mb-exercise="ch156-ex03">

设 $\gamma=3/5,\Lambda=1,\kappa_E=2$、$\|r^0\|=1$，要求 $\|G\widetilde p-r\|\le1/20$。只用统一收缩界求保证通过所需的最小步数。若每四步重启一次，是否改变这个累计步数上界？

</div>

<div data-mb-exercise="ch156-ex04">

取 $a=1,A=\begin{pmatrix}2&1\\-1&2\end{pmatrix}$、$D=\operatorname{diag}(1,0)$、$r=(2,3)^T$。找出一个辅助残差非零的 $\widetilde y$，使恢复步仍精确满足 $Gp=r$。用残差传递等式解释为何这一现象不与内层严格收敛条件矛盾。

</div>

<div data-mb-exercise="ch156-ex05">

在第154章的不精确续算中，若 $K=2,\eta=1/3$、下一平滑尺度为 $1/10$，且只知 $\kappa_E\le3$，给出一个可用于内层停止的平衡方程残差阈值。若直接算得原残差已低于外层阈值但辅助残差未达到这个阈值，是否必须继续内迭代？

</div>

[本章习题解答](SOLUTIONS.md#第一百五十六章)
