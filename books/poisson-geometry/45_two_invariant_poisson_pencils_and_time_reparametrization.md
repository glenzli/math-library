# 第四十五章　两份守恒量怎样交换角色，改变括号又会不会改变走一圈的时间

若一条轨迹必须同时留在两张等值面上，它的速度只能沿两张面的交线。但“走同一条线”没有规定走得多快。三维叉积括号能将第一个等值面当成 Casimir、第二个量当成 Hamilton 函数；交换两者仍能得到同一运动。若分别给两个括号加一个随位置变化的因子，轨迹方向可能不变，两个括号却未必还能合起来，测得的周期也要重算。

## 45.1　用同一条交线产生两套相容的括号

在 $\mathbb R^3$ 的开集上给两个光滑函数 $C,H$，记
$$
           V=\nabla C\times\nabla H .
$$
取三个维度固定的叉积约定与上一章的 Hamilton 符号。若 $B_0=\nabla C,B_1=\nabla H$，两者都满足 Jacobi；更强地，任意常数 $a,b$ 组合 $aB_0+bB_1=\nabla(aC+bH)$ 也满足 Jacobi。这样的一族叫 Poisson 铅笔（线性组合仍为 Poisson）。

对 $B_0$，用 $H$ 作 Hamilton 函数给 $X_H^{(B_0)}=V$；对 $B_1$，改用 $-C$ 作 Hamilton 函数也给 $X_{-C}^{(B_1)}=V$。在第一种写法里 $C$ 是 Casimir，在第二种里 $H$ 是 Casimir。对自由转动的刚体，在共同选定的量纲中写 $C(M)=|M|^2/2$、$H(M)=\frac12\sum_i M_i^2/I_i$（主惯量 $I_i>0$），则 $V=M\times\nabla H$，恰为 Euler 刚体方程，相轨迹被限制在能量椭球与角动量球面的交线上。

## 45.2　分别乘上位置函数后，相容性如何检验

设 $\sigma,\tau$ 是正的光滑函数，取 $B_0=\sigma\nabla C$、$B_1=\tau\nabla H$。每个单独都给 Poisson 括号，因为旋度 $\nabla\sigma\times\nabla C$ 或 $\nabla\tau\times\nabla H$ 与自己的梯度正交。

**定理 45.1（两个因子的相容性条件）。** 常系数线性组合 $aB_0+bB_1$ 全都给 Poisson 括号，当且仅当
$$
                         V\cdot\nabla(\tau/\sigma)=0.
\tag{45.1}
$$
在 $dC,dH$ 独立的邻域，这等价于 $\tau/\sigma$ 局部只依赖 $C,H$（不依赖沿它们交线的位置）。

**证明。** 在 $B\cdot\nabla\times B$ 中展开 $aB_0+bB_1$。单独的平方项都为零，混合项系数为
$$
 \begin{aligned}
  B_0\cdot\nabla\times B_1+B_1\cdot\nabla\times B_0
    &=\sigma\,\nabla C\cdot(\nabla\tau\times\nabla H)
                       +\tau\,\nabla H\cdot(\nabla\sigma\times\nabla C)\\
    &=(\tau\nabla\sigma-\sigma\nabla\tau)\cdot V
                         =-\sigma^2\nabla(\tau/\sigma)\cdot V .
 \end{aligned}
$$
用定理 44.1 即得相容性。若 $dC,dH$ 独立，可局部补一个坐标，令 $C,H$ 是前两个坐标；$V$ 沿第三坐标且不为零，所以 (45.1) 恰要求比值不依赖第三个坐标。若等值交线有多个连通分支，不应把这个局部说法提升为单个全局的两变量函数。$\square$

例如取 $C=x_1,H=x_2$，交线平行于第三轴。$\sigma=e^{x_3},\tau=1$ 时，比值沿交线变化，两个括号虽然各自有效，却不相容；若取 $\tau=e^{x_1+x_3}$，比值只依赖 $x_1$，则相容。

## 45.3　共同的因子改变速度，不改变正则轨道

若两边都乘同一个正因子 $\lambda$，则 (45.1) 自动成立；两条交换了 Hamilton 角色的写法都给同一个场 $\lambda V$。密度 $\rho=1/\lambda$ 使 $\rho B_0=\nabla C$、$\rho B_1=\nabla H$ 都闭，故同一份正体积由两套括号的所有 Hamilton 局部流保持。对正则交线，若原时钟记为 $s$，改用 $\lambda V$ 的时钟记为 $t$，沿轨迹有 $ds/dt=\lambda(x(t))$。它只改变速率，不改变方向或轨道。

若某个正则连通分支是一条闭的光滑曲线 $\Gamma$，且 $V$ 在上面处处非零，则乘因子后的周期为
$$
                         T_\lambda=\int_\Gamma
                                \frac{d\ell}{\lambda(x)|V(x)|}.
\tag{45.2}
$$
其中 $d\ell$ 是弧长。只有 $\lambda$ 在该轮上恒定时，才能直接用原周期除以一个常数。若进入 $V=0$ 的奇点附近，不能用这里的正则闭轨道假设担保周期有限。

## 习题

<div data-mb-exercise="ch45-ex01">

**45.1　沿交线变化的比值会破坏相容性。** 取 $C=x_1,H=x_2,\sigma=1$。分别令 $\tau=e^{x_1}+e^{x_2}$ 和 $\tau=e^{x_3}$，用 (45.1) 判断相容性，并对不相容的 $B_0+B_1$ 直接计算 $B\cdot\nabla\times B$。

</div>

<div data-mb-exercise="ch45-ex02">

**45.2　半径因子怎样改刚体周期。** 对刚体的 $C=|M|^2/2,H=\sum M_i^2/(2I_i)$，两括号都乘 $\lambda=1+|M|^2$。说明守恒量是否改变，写出共同不变的体积密度，并求正则闭轨道新周期与旧周期之比。

</div>

<div data-mb-exercise="ch45-ex03">

**45.3　交换 Hamilton 角色时的负号。** 对上一题未乘因子的刚体，写出 $V$ 的第一分量。检查在 $B_1=\nabla H$ 的括号里，取 Hamilton 函数 $C$ 与取 $-C$ 分别对应哪一个方向。

</div>

<div data-mb-exercise="ch45-ex04">

**45.4　慢的那一段为什么占更多时间。** 取 $C=(x_1^2+x_2^2)/2,H=x_3$，正则闭轨道为单位圆 $x_3=0$。用共同因子 $\lambda=2+x_1$（在半径小于二的柱形区域为正）。证明新周期为 $2\pi/\sqrt3$，可用半角正切换元。

</div>

<div data-mb-exercise="ch45-ex05">

**45.5　两套括号共同保持的密度。** 在连通开集内设 $dC,dH$ 处处独立、$\lambda>0$。证明对于 $B_0=\lambda\nabla C$、$B_1=\lambda\nabla H$，任何共同不变的光滑正密度都形如 $\rho=\text{常数}/\lambda$。

</div>

[查看本章题解](SOLUTIONS.md#第四十五章)
