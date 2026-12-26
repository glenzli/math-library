# 第一章　先收缩的系数怎样校正一次

一份合成回归数据里，能用的列比观测数还多，而真正有贡献的列只占少数。用 Lasso 可以拟合这组数据，但较小的系数会被收缩，留下的系数也会向零移动。要给某个指定坐标作推断，需要从估计值和残差中找回一部分信息。本章先算初始估计的总误差，再把一次校正后的误差拆成一个线性噪声项和一个可控制的余量。

## 1.1　固定设计和一个明确的最小化规则

给定 $X\in\mathbb R^{n\times p}$，其中 $n,p\ge1$，设计矩阵视为确定的。观测模型为

$$
Y=X\beta+\varepsilon,
$$

其中真系数 $\beta\in\mathbb R^p$，噪声 $\varepsilon\in\mathbb R^n$。本章的确定性结果只要求一个后面写明的噪声界。令 $G=X^\top X/n$，$\lambda>0$。Lasso 最小化

$$
L_Y(b)=\frac{\|Y-Xb\|_2^2}{2n}+\lambda\|b\|_1 .
$$

该目标连续且随 $\|b\|_1\to\infty$ 趋于无穷，所以最小解存在。以下确定性界对每个最小解都成立。若出现并列并需要将估计写成数据的函数，可在最优集合中唯一选取欧氏范数最小的解 $\widehat\beta$。

这种选择是可测的。具体地，在目标中再加 $\eta\|b\|_2^2$，$\eta>0$，得唯一最小解。固定 $\eta$ 时它随 $Y$ 连续，因为数据收敛时，与 $b=0$ 比较可使所有最小解有界，任一聚点都满足极限目标的最小化不等式。令 $\eta\downarrow0$，与原来的最小范数解比较，新的最小解的范数不超过它，任一聚点都最小化原目标且有最小范数。唯一性给出所需极限。取一列固定 $\eta\downarrow0$，便把 $\widehat\beta$ 写成连续函数的点态极限。

## 1.2　兼容条件怎样把预测误差变成系数界

记真支撑为 $S=\{j:\beta_j\ne0\}$，大小 $s=|S|$。对向量 $h$，$h_S$ 表示在 $S$ 上保留的分量，$h_{S^c}$ 类似。定义噪声事件

$$
\mathcal E_\lambda=
\left\{\left\|\frac{X^\top\varepsilon}{n}\right\|_\infty\le\frac{\lambda}{2}\right\}.
$$

当 $s\ge1$ 时，称设计在 $S$ 上有兼容常数下界 $\kappa>0$，如果对所有满足 $\|h_{S^c}\|_1\le3\|h_S\|_1$ 的 $h$，有

$$
h^\top G h\ge \frac{\kappa^2}{s}\|h_S\|_1^2.
$$

它只在这部分方向上比较预测二次型与活跃坐标误差，即使 $G$ 在整个空间上不可逆，条件也可能成立。

**定理 1.1（Lasso 的确定性误差界）。** 写 $\Delta=\widehat\beta-\beta$。在 $\mathcal E_\lambda$ 上，

$$
\Delta^\top G\Delta+\lambda\|\Delta_{S^c}\|_1
\le3\lambda\|\Delta_S\|_1 .
$$

若 $s=0$，则 $\Delta=0$。若 $s\ge1$ 且兼容条件以 $\kappa$ 成立，则

$$
\frac{\|X\Delta\|_2^2}{n}\le\frac{9s\lambda^2}{\kappa^2},
\qquad
\|\Delta\|_1\le\frac{4s\lambda}{\kappa^2}.
$$

**证明。** 由 $L_Y(\widehat\beta)\le L_Y(\beta)$，代入 $Y=X\beta+\varepsilon$ 后展开平方，得到

$$
\frac12\Delta^\top G\Delta
\le \frac{\varepsilon^\top X\Delta}{n}
+\lambda(\|\beta\|_1-\|\beta+\Delta\|_1).
$$

在噪声事件上，第一项至多为 $(\lambda/2)\|\Delta\|_1$。因为 $\beta$ 在 $S^c$ 为零，三角不等式给出第二个括号至多为 $\|\Delta_S\|_1-\|\Delta_{S^c}\|_1$。代入并乘二，得到所述基本不等式。若 $s=0$，其右端为零，非负的左端含 $\lambda\|\Delta\|_1$，因此 $\Delta=0$。

设 $s\ge1$。基本不等式先给出 $\|\Delta_{S^c}\|_1\le3\|\Delta_S\|_1$，故可用兼容条件。记 $q=(\Delta^\top G\Delta)^{1/2}$，则 $\|\Delta_S\|_1\le\sqrt s\,q/\kappa$。舍去基本不等式的非负惩罚项，得 $q^2\le3\lambda\sqrt s\,q/\kappa$。在 $q=0$ 或 $q>0$ 两种情形下都给出预测界。

再把 $\lambda\|\Delta_S\|_1$ 加到基本不等式两端，得到

$$
\lambda\|\Delta\|_1\le4\lambda\|\Delta_S\|_1-q^2
\le4c q-q^2\le4c^2,\qquad c=\lambda\sqrt s/\kappa.
$$

最后一步由 $4cq-q^2=4c^2-(q-2c)^2$ 得到。除以 $\lambda$ 即是系数界。

## 1.3　对一个坐标做一步修正

固定目标坐标 $j$，令 $e_j$ 是第 $j$ 个坐标向量，选择一个方向 $m\in\mathbb R^p$。用残差作一步校正，

$$
\widetilde\beta_j=\widehat\beta_j+
m^\top\frac{X^\top(Y-X\widehat\beta)}{n}.
$$

因为 $Y-X\widehat\beta=\varepsilon-X\Delta$，逐项代入可得恒等式

$$
\widetilde\beta_j-\beta_j
=m^\top X^\top\varepsilon/n+(e_j-Gm)^\top\Delta .
$$

第一项是固定方向上的噪声投影。第二项度量 $Gm$ 对目标方向 $e_j$ 的逼近误差。设 $\mu_j=\|Gm-e_j\|_\infty$。由逐坐标三角不等式，其绝对值至多 $\mu_j\|\Delta\|_1$。若 $s\ge1$，在兼容条件和 $\mathcal E_\lambda$ 上进一步至多 $4\mu_js\lambda/\kappa^2$。若实际 $Gm=e_j$，任意初估的误差都在这一步中精确抵消。

例如只有一列且 $G=1$，取 $\lambda=1$、$X^\top Y/n=2$。忽略与系数无关的常数，目标是 $(b-2)^2/2+|b|$。在 $b>0$ 的部分令导数为零得 $b=1$，它也是严格凸目标的唯一最小点。取 $m=1$ 后，一步修正给 $1+(2-1)=2$。这个例子显示了完全匹配的方向怎样消除收缩，相关设计中则要控制余量。[第二章](02_finite_gaussian_intervals_and_direction_constraints.md)将用实际噪声分布给出有限样本区间。

## 习题

<div data-mb-exercise="ds-01-01">

**1.1　完全正交时的收缩和校正。** 取 $G=I_2$，并设 $X^\top Y/n=(3,-1/2)^\top$、$\lambda=1$。利用目标可逐坐标最小化这一点求 $\widehat\beta$。分别取 $m=e_1,e_2$ 作校正，求两个结果。

</div>

<div data-mb-exercise="ds-01-02">

**1.2　真系数全零。** 当 $\beta=0$ 时，证明只要 $\|X^\top Y/n\|_\infty<\lambda$，零向量就是唯一 Lasso 最小解。解释为什么不必要求 $n\ge p$。

</div>

<div data-mb-exercise="ds-01-03">

**1.3　两个相关列的兼容常数。** 设 $G=\begin{pmatrix}1&\rho\\ \rho&1\end{pmatrix}$，$|\rho|\le1$，真支撑是 $S=\{1\}$。求满足兼容条件的最大 $\kappa^2$。当 $\rho=1/2$ 且用 $m=e_1$ 修正第一坐标，算 $\mu_1$ 及 $\mathcal E_\lambda$ 上的余量界。

</div>

<div data-mb-exercise="ds-01-04">

**1.4　不可逆设计在某个支撑上仍兼容。** 令 $G=\operatorname{diag}(1,J_2)$，其中 $J_2$ 是二阶全一矩阵。证明 $S=\{1\}$ 的最大 $\kappa^2$ 等于一，而 $S=\{2\}$ 没有正的兼容常数。

</div>

<div data-mb-exercise="ds-01-05">

**1.5　余量中的对偶范数界可取等号。** 设 $G=\operatorname{diag}(1,1/4)$，$\beta=(0,1)^\top$，$\varepsilon=0$，$\lambda=1/2$。求 Lasso 初估，再用 $m=e_2$ 修正第二坐标。逐项验证余量正好达到 $\mu_2\|\Delta\|_1$ 的绝对值。

</div>
