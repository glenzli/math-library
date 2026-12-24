# 第十七章　单量子位的测量，能拿到哪一块矩阵信息

在单量子位中，状态可以向 Bloch 球的三个坐标方向改变。沿半径变化和沿切线变化的量纲看起来一样，最佳测量灵敏度却不同。将各方向按自己的最佳灵敏度归一化以后，可以精确划出一台测量允许的范围；其中每个允许矩阵，还能用随机选择几个普通投影测量来实现。

## 17.1 Bloch 坐标下的 SLD 信息

记 $\sigma=(\sigma_x,\sigma_y,\sigma_z)$ 为 Pauli 矩阵，基点为 $\rho=(I+r\cdot\sigma)/2$，其中 $r\in\mathbb R^3$，$|r|<1$。这里 $I$ 表示作用于二维态空间的单位矩阵，$I_{\mathrm{cl}}$ 表示在三个实参数上的经典信息矩阵；不混用这两个记号。对任意实方向 $u$，切向量 $X_u=(u\cdot\sigma)/2$。将 $L_u$ 写成 $aI+b\cdot\sigma$，由 Pauli 反交换关系
$$
 (u\cdot\sigma)(v\cdot\sigma)+(v\cdot\sigma)(u\cdot\sigma)
   =2(u\cdot v)I
$$
可知 SLD 方程等价于 $a+r\cdot b=0,\ b+ar=u$。所以
$$
 a=-\frac{r\cdot u}{1-|r|^2},\qquad
 b=u+\frac{r\cdot u}{1-|r|^2}r .
$$
由 $\operatorname{Tr}(X_uL_v)=u\cdot b_v$，得到
$$
 J=I_3+\frac{rr^{\mathsf T}}{1-|r|^2},\qquad J^{-1}=I_3-rr^{\mathsf T}.
 \tag{17.1}
$$
因此沿切线的单位方向有信息一，而沿非零 $r$ 的单位径向有信息 $(1-|r|^2)^{-1}$。以下仍只处理严格内点与单份状态的有限广义测量，不把式子在纯态边界的发散解释为可以同时精确读取全部参数。

## 17.2 归一化后，不止有一个矩阵上界

**定理 17.1（满秩单量子位的测量信息区域）。** 固定任一 $|r|<1$。一个实对称矩阵 $I_{\mathrm{cl}}$ 能作为某个有限广义测量在此基点的经典 Fisher 信息，当且仅当
$$
 I_{\mathrm{cl}}\succeq0,\qquad
 \operatorname{tr}(J^{-1} I_{\mathrm{cl}})\le1.
 \tag{17.2}
$$
等价地，按最佳单方向灵敏度归一化的矩阵 $F=J^{-1/2}I_{\mathrm{cl}}J^{-1/2}$，恰能取所有迹不超过一的正半定三阶矩阵。

**证明。** 每个非零效应可唯一写为 $M_a=w_a(I+n_a\cdot\sigma)$，其中 $w_a>0$、$|n_a|\le1$。正性来自特征值 $w_a(1\pm|n_a|)$，完备性 $\sum M_a=I$ 等价于 $\sum_a w_a=1,\ \sum_a w_an_a=0$。概率及其关于 $r$ 的梯度为
$$
 p_a=w_a(1+r\cdot n_a),\qquad
 \nabla p_a=w_a n_a .
$$
代入 Fisher 信息，得到
$$
 I_{\mathrm{cl}}=\sum_a\frac{w_an_an_a^{\mathsf T}}{1+r\cdot n_a},\qquad
 \operatorname{tr}(J^{-1}I_{\mathrm{cl}})
 =\sum_a w_a\frac{|n_a|^2-(r\cdot n_a)^2}{1+r\cdot n_a}.
$$
每个分母严格为正。用 $|n_a|^2\le1$，相应项至多 $w_a(1-r\cdot n_a)$，求和正好为一。正半定性直接来自和式。若这里的迹上界取等，每个非零效应都必须有 $|n_a|=1$，即它为秩一。

反过来，对任意单位向量 $n$，测 $n\cdot\sigma$ 的两个谱结果，即取 $M_\pm=(I\pm n\cdot\sigma)/2$，得到
$$
 I(n)=\frac{nn^{\mathsf T}}{1-(r\cdot n)^2},\qquad
 J^{-1/2}I(n)J^{-1/2}=xx^{\mathsf T},\qquad
 x=\frac{J^{-1/2}n}{\|J^{-1/2}n\|}.
$$
给定任意单位 $x$，可取 $n=J^{1/2}x/\|J^{1/2}x\|$ 得到这个归一化秩一矩阵。因此若给定 $F\succeq0$、$\operatorname{tr}F\le1$，将其写成谱分解 $F=\sum_i\lambda_i x_ix_i^{\mathsf T}$。以概率 $\lambda_i$ 使用实现 $x_i$ 的投影测量并记录测量设定与结果，以余下概率 $1-\sum_i\lambda_i$ 使用只报告固定结果的无信息测量。展开成一组有限效应，就是把每个投影乘其设定概率，并加入余下概率乘单位矩阵。设定概率不依赖 $r$，故 Fisher 信息正是各测量信息的相应加权和，得到所求的 $F$。不记录使用哪一组设定，一般不能这样直接相加。

## 17.3 各方向都想保留一些，有没有最佳比例

如果要求在每个方向都至少保留单方向最优信息的比例 $\eta$，它等价于 $I_{\mathrm{cl}}\succeq\eta J$，即 $F\succeq\eta I_3$。于是 (17.2) 给 $3\eta\le1$。取 $F=I_3/3$，用三个正交的归一化方向分别以概率三分之一测量，就恰好达到 $\eta=1/3$。这与上一章 “同时全部取等不可实现” 一致；这里还给出了精确的折中比例。若测量任务只强调某个方向，则不需要平均分配，可以取秩一的 $F$。

这里的区域是给定满秩基点处、单份状态的局部经典信息区域。它不是对联合量子测量、任意多次自适应测量或全参数未知时如何估计的无条件结论。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**17.1** 若 $r=(0,0,s)$，$0<|s|<1$，分别对 $u=e_x,e_z$ 求 SLD，并算出两个方向的 $J$。比较两方向为什么不具有相同的单参数灵敏度。

</div>

<div data-mb-exercise="ch17-ex02">

**17.2** 在 $r=0$ 处，以相等概率测 $\sigma_x$ 或 $\sigma_y$，并保留使用哪种测量的记录。求 $I_{\mathrm{cl}}$。它是否已经用尽 (17.2) 的迹预算，是否在所有三方向有非零信息？

</div>

<div data-mb-exercise="ch17-ex03">

**17.3** 当 $r=(0,0,s)$ 时，对 $\sigma_x,\sigma_y,\sigma_z$ 分别以概率 $1/5,3/10,1/2$ 测量。算出实际 $I_{\mathrm{cl}}$，以及按 $J$ 归一化后的 $F$。为何径向项的两种计量不同？

</div>

<div data-mb-exercise="ch17-ex04">

**17.4** 在 $r=0$ 时取一组两个效应 $M_\pm=(I\pm\lambda\sigma_z)/2$，$0\le\lambda<1$。求该测量信息和归一化迹，指出与正交投影测量相比，哪个假设未满足而使迹界不取等。

</div>

<div data-mb-exercise="ch17-ex05">

**17.5** 在可达区域内最大化 $\det(I_{\mathrm{cl}})/\det J$，求最大值与实现它的 $F$。可对 $F$ 的三个非负特征值用算术—几何平均不等式。

</div>
