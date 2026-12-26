# 第三十六章　同样的产出，投入能按同一比例减到多少

在一个虚构的台架实验中，每份运行记录都包含几种投入的用量以及合格试件的读数。要比较一份记录，可以先保持每种产出都达到它原来的水平，再问各项投入是否能按同一比例减少。比较需要说明哪些记录可以混合、怎样处理多余的产出。把这两点写成集合，便可以用线性规划求出这个比例，并检查按比例已经无法继续缩小时还有没有单项余量。

## 36.1 用观测方案建立比较集合

设有 $n\ge1$ 个观测方案，第 $j$ 个记录为 $(x^j,y^j)\in\mathbb R_+^m\times\mathbb R_+^s$，其中 $m,s\ge1$，$x^j$ 记录投入，$y^j$ 记录产出。用 $X$ 与 $Y$ 分别记这些投入列和产出列组成的矩阵。令

$$
\Delta_n=\{\lambda\in\mathbb R^n:\lambda\ge0,\ \mathbf1^{\mathsf T}\lambda=1\}.
$$

允许把已有记录按 $\lambda\in\Delta_n$ 混合，得到 $(X\lambda,Y\lambda)$。再采用**自由处置**的约定：多使用一些投入或只保留一部分产出，仍落在比较集合内。由此定义

$$
\mathcal T=
\{(x,y)\in\mathbb R_+^m\times\mathbb R_+^s:
   X\lambda\le x,\ Y\lambda\ge y\ \text{对某个 }\lambda\in\Delta_n\}.
$$

这里采用的是**规模报酬可变**的包络模型，权重满足总和为 $1$。$\mathcal T$ 是包含全部观测方案的最小凸且自由处置的集合。确实，两组实现权重按同一比例混合后仍在单纯形中，所以 $\mathcal T$ 凸，处置性质直接来自不等式。反过来，任何包含原记录的凸自由处置集合都必须包含记录的凸组合及其所有自由处置点，因此包含 $\mathcal T$。这个集合也闭：若一列可行的投入产出对收敛，可在紧单纯形内对相应权重取收敛子列，线性约束沿之保持。

固定评价记录 $o$，假定它的各项投入 $x^o_i$ 都严格为正。**投入导向的径向效率**是使 $(\theta x^o,y^o)\in\mathcal T$ 的最小比例 $\theta$。按定义，这就是下列数据包络分析的线性规划：

$$
\begin{aligned}
\theta_o=\min_{\theta,\lambda}\ &\theta\\
\text{使得}\quad
 &X\lambda\le\theta x^o,\qquad Y\lambda\ge y^o,\qquad
 \mathbf1^{\mathsf T}\lambda=1,\qquad \lambda\ge0.
\end{aligned}
$$

这里可把 $\theta$ 看成自由变量，因为非负投入的凸组合和 $x^o_i>0$ 已迫使 $\theta\ge0$。取 $\lambda=e_o$ 可行且 $\theta=1$，因此 $\theta_o\le1$。对任何产出达标的 $\lambda$，允许的最小 $\theta$ 是 $\max_i (X\lambda)_i/x_i^o$。它在紧的非空集合 $\{\lambda\in\Delta_n:Y\lambda\ge y^o\}$ 上连续，故最优比例达到。由 $(\theta_o x^o,y^o)\in\mathcal T$ 得到的是同方向收缩后的比较点，其实现权重可以来自多份记录。

## 36.2 用投入和产出的乘子认证比例

**命题 36.1（带自由截距的乘子证书）。** 上述包络问题的对偶为

$$
\begin{aligned}
\max_{v,u,\alpha}\ &u^{\mathsf T}y^o+\alpha\\
\text{使得}\quad
 &v^{\mathsf T}x^o=1,\qquad
 v^{\mathsf T}x^j\ge u^{\mathsf T}y^j+\alpha\quad (1\le j\le n),\\
 &v\in\mathbb R_+^m,\qquad u\in\mathbb R_+^s,\qquad \alpha\in\mathbb R .
\end{aligned}
$$

最优值等于 $\theta_o$ 且达到。任意可行的包络权重给比例上界，任意可行的乘子给比例下界；同值的一对即可认证精确比例。

**证明。** 对最小化问题，将 $v\ge0$ 乘在 $X\lambda-\theta x^o\le0$ 上，将 $u\ge0$ 乘在 $y^o-Y\lambda\le0$ 上，再将实数 $\alpha$ 乘在 $1-\mathbf1^{\mathsf T}\lambda=0$ 上。拉格朗日式为

$$
(1-v^{\mathsf T}x^o)\theta+u^{\mathsf T}y^o+\alpha
+\sum_j\lambda_j(v^{\mathsf T}x^j-u^{\mathsf T}y^j-\alpha).
$$

在自由的 $\theta$ 和非负的 $\lambda$ 上取下确界，有限的条件正是 $v^{\mathsf T}x^o=1$ 及每个 $\lambda_j$ 的系数非负。满足条件时，下确界等于 $u^{\mathsf T}y^o+\alpha$。这也可由[第三章的有限线性规划对偶](03_linear_programming_duality_small_dimensions.md)得到：把最小化转为最大化 $-\theta$，分拆 $\theta=\theta^+-\theta^-$，把权重总和的等式写成两条不等式。两项 $\theta^\pm$ 的对偶约束合成归一化等式，权重总和的两个非负乘子之差给自由的截距。有限最优已在上一节验证，故定理 3.5 保证对偶也达到同值。

更具体地，对于任意一对可行点，

$$
\begin{aligned}
\theta-(u^{\mathsf T}y^o+\alpha)
  ={}&v^{\mathsf T}(\theta x^o-X\lambda)
     +u^{\mathsf T}(Y\lambda-y^o)\\
     &+\sum_j\lambda_j(v^{\mathsf T}x^j-u^{\mathsf T}y^j-\alpha).
\end{aligned}
$$

右边每项非负，故两边证书确给上、下界。这也说明在最优的同值证书中，凡被赋予正权重的测量记录，都要在乘子不等式中取等，且任何正乘子都使相应的投入或产出松弛为零。$\square$

## 36.3 比例不再变小，单项仍可以改进

对任意 $(x,y)\in\mathcal T$，若不存在 $(\bar x,\bar y)\in\mathcal T$ 满足 $\bar x\le x,\ \bar y\ge y$ 且至少一个分量严格改进，称 $(x,y)$ **Pareto 有效**。因为评价记录的各项投入为正，$\theta_o<1$ 时，$(\theta_o x^o,y^o)$ 在保持产出的同时严格减少全部投入，所以 Pareto 有效的记录一定有 $\theta_o=1$。

当 $\theta_o=1$ 时，给定任一最优比较权重 $\lambda$，记投入松弛 $s^-=x^o-X\lambda$、产出松弛 $s^+=Y\lambda-y^o$。此时若至少一项松弛严格为正，凸组合 $(X\lambda,Y\lambda)$ 就支配原记录。反过来，若有 $\mathcal T$ 中的一个点支配原记录，取实现该点的 $\lambda$。由于 $X\lambda\le\bar x\le x^o$、$Y\lambda\ge\bar y\ge y^o$，至少一项严格不等式传给松弛。这个 $\lambda$ 与 $\theta=1$ 是一对最优比较解。因此在 $\theta_o=1$ 时，Pareto 有效等价于**每一对最优比较解的全部松弛都为零**。

**例 36.2。** 两种投入与一种产出的合成记录如下。各列都在本列的同一单位下测量。

| 记录 | 投入一 | 投入二 | 产出 |
| --- | ---: | ---: | ---: |
| $o$ | $2$ | $2$ | $1$ |
| $A$ | $2$ | $1$ | $2$ |
| $B$ | $3$ | $1$ | $3$ |

评价 $o$。任意比较组合的投入一都至少为 $2$，故 $\theta_o\ge1$，取 $\lambda=e_A$ 以 $\theta=1$ 可行。等价的乘子证书取 $v=(1/2,0)^{\mathsf T}$、$u=0$、$\alpha=1$，对三条记录均可行且目标值为 $1$。然而 $A$ 在保持第一投入的同时减少了第二投入，并增加了产出。对应的 $s^-=(0,1)^{\mathsf T}$、$s^+=1$。径向比例已到 $1$，这份记录却仍被支配。

## 练习

<div data-mb-exercise="ch36-ex01">

**习题 36.1。** 一种投入和一种产出的观测为 $A=(1,1)$、$B=(3,2)$、$o=(6,3/2)$，括号中依次是投入与产出。求评价 $o$ 时的最优比例，给等值的包络权重和乘子。若误将截距规定为非负，求此时能得到的最大乘子值。

</div>

<div data-mb-exercise="ch36-ex02">

**习题 36.2。** 给每种投入、产出分别换单位，这等价于把所有投入列左乘同一个正对角矩阵 $D_x$，把所有产出列左乘另一个正对角矩阵 $D_y$。证明每份观测的径向效率不变，并写出原乘子 $(v,u,\alpha)$ 在新单位下的对应乘子。

</div>

<div data-mb-exercise="ch36-ex03">

**习题 36.3。** 仍用例 36.2 的数据。求评价 $o$ 时全部最优的 $\lambda$ 以及它们的投入和产出松弛。判断 $A$ 本身是否 Pareto 有效，并证明你的结论。

</div>

<div data-mb-exercise="ch36-ex04">

**习题 36.4。** 仍假设所评价记录的投入各项都严格为正，但其他记录的投入可以为零。证明 $\theta_o=0$ 当且仅当若干零投入记录的凸组合能满足所需产出。若每份记录至少有一种投入严格为正，用投入总和给 $\theta_o$ 一个严格正的下界。

</div>

<div data-mb-exercise="ch36-ex05">

**习题 36.5。** 观察两种投入和两种产出，取 $x^o=(4,4)^{\mathsf T},y^o=(2,2)^{\mathsf T}$；另有 $A$ 的投入、产出分别为 $(1,3)^{\mathsf T},(3,1)^{\mathsf T}$，$B$ 的投入、产出分别为 $(3,1)^{\mathsf T},(1,3)^{\mathsf T}$。给出原、对偶同值证书，求评价 $o$ 的最优比例和全部最优比较权重。只用一份其他观测记录能否达标？

</div>
