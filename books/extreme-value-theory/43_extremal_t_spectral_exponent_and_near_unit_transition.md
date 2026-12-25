# 第四十三章　共同尺度的最大值极限：从极值 t 到近完全相关

上一章问的是两路读数超过同一个高阈值的概率。若重复测量很多次，分别只保留每路的最大值，就要处理两个可能不一样的阈值，而且两路最大值不一定来自同一次观测。共同尺度提供了一种简单的最大值极限：先比较各方向按阈值缩放后的正部，再把方向积分掉。用同一套式子还可观察改变尾指数和相关系数时，极端依赖如何过渡。

## 43.1　最大值的指数，来自单次至少有一路越界

使用[上一章](42_common_heavy_scale_and_student_tail_dependence.md)的共同尺度模型，并取 $n$ 个独立同分布副本 $X^{(k)}$。令 $M_{n,i}=\max_{1\le k\le n}X_i^{(k)}$，$a_n=(n c m_\alpha)^{1/\alpha}$。对 $x_1,x_2>0$，由上一章的“至少一边越界”结论，

$$
n\Pr(X_1>a_nx_1\ \text{或}\ X_2>a_nx_2)
 \longrightarrow
V_\alpha(x_1,x_2)=m_\alpha^{-1}\mathbb E
\left[\max\left\{\frac{Z_1^+}{x_1},\frac{Z_2^+}{x_2}\right\}^\alpha\right].
$$

独立副本使两路都没越过各自门槛的概率成为单次不越界概率的 $n$ 次方，故

$$
\Pr(M_{n,1}\le a_nx_1,\ M_{n,2}\le a_nx_2)
\longrightarrow e^{-V_\alpha(x_1,x_2)} .
$$

边缘换成单位 Fréchet 单位时，阈值写 $x_i=y_i^{1/\alpha}$。此时指数为 $\mathbb E\max(W_1/y_1,W_2/y_2)$，其中 $W_i=(Z_i^+)^\alpha/m_\alpha$ 的均值为一。这就是共同尺度模型的谱表示：它把边缘尾阶和方向相关分别放在阈值单位与谱权重里。

## 43.2　比较两者谁先跨门槛，指数写成两个 Student 分布函数

在第一项获胜且为正的区域，贡献是 $x_1^{-\alpha}(Z_1^+)^\alpha$，限制是 $Z_2/Z_1\le x_2/x_1$；第二项获胜对称。两项都为零时不贡献，正值并列在 $|\rho|<1$ 下概率为零。用第一坐标倾斜与第二坐标倾斜分别算两部分，记 $\nu=\alpha+1$，便得

$$
\begin{aligned}
V_\alpha(x_1,x_2)
={}&x_1^{-\alpha}F_\nu\!\left(
\frac{x_2/x_1-\rho}{\sqrt{(1-\rho^2)/\nu}}\right)\\
 &+x_2^{-\alpha}F_\nu\!\left(
\frac{x_1/x_2-\rho}{\sqrt{(1-\rho^2)/\nu}}\right).
\end{aligned}
$$

该最大值极限称为二元极值 t 型。虽然它有相同的 Student 分布函数，统计对象已从一次观测的 Student 向量变为最大值的极限；不要把极值累积分布直接写成两路 Student 的联合累积分布。取相同单位 Fréchet 阈值，指数系数 $\theta=V_\alpha(1,1)$ 满足

$$
\theta=2F_\nu\!\left(\sqrt{\frac{\nu(1-\rho)}{1+\rho}}\right)
=2-\chi.
$$

也能直接从谱式看出这个关系，因为 $\max(W_1,W_2)+\min(W_1,W_2)=W_1+W_2$。$\theta$ 在一与二之间：一是两路完全相同的极值，二是单位 Fréchet 极值独立。

## 43.3　怎样趋近高斯，极端相关的结果并不唯一

若让 $\alpha$ 增大却把 $\rho$ 固定在 $(-1,1)$，在单位 Fréchet 尺度上，$(y_2/y_1)^{1/\alpha}\to1$，两个 Student 分布函数的自变量都趋向正无穷。由于 $T_{\alpha+1}$ 依分布趋于标准正态（卡方比值趋一），族是紧的，两个分布函数值都趋一，得到独立的极值指数 $1/y_1+1/y_2$。

若同时 $\rho=\rho_\alpha\uparrow1$，满足 $\alpha(1-\rho_\alpha)\to\tau\in(0,\infty)$，要展开的是方向比和相关系数共同趋近一的差：

$$
\sqrt{\frac{\alpha+1}{1-\rho_\alpha^2}}
  \bigl[(y_2/y_1)^{1/\alpha}-\rho_\alpha\bigr]
\longrightarrow
\frac{\tau+\log(y_2/y_1)}{\sqrt{2\tau}}.
$$

于是单位 Fréchet 指数趋于

$$
\frac1{y_1}\Phi\!\left(\frac{\tau+\log(y_2/y_1)}{\sqrt{2\tau}}\right)
+\frac1{y_2}\Phi\!\left(\frac{\tau+\log(y_1/y_2)}{\sqrt{2\tau}}\right).
$$

这与[近单位相关高斯极值章](17_husler_reiss_near_unit_correlations.md)中的 Hüsler–Reiss 形状一致。这里先在每组固定的 $(\alpha,\rho)$ 下取样本最大值极限，然后才对这些极值律改参数。若未经一致性检验，不可把这套两步极限当成 $\alpha$、$\rho$ 和样本量同时变化的结论。

## 43.4　边缘一样，不代表最大值的依赖也一样

例如在相同单位 Fréchet 阈值 $y$，二者均不越界的概率极限为 $\exp(-\theta/y)$，而两路分别的概率都为 $\exp(-1/y)$。两个模型可以边缘都校准、平常时甚至两路方向不相关，却给出不同的同时越界概率。检查两路风险时，与其只核对每个坐标的返回水平，不如检查谱指数对“一路特别高、一路只是中等高”这类不对称门槛的响应。

## 习题

<div data-mb-exercise="ch43-ex01">

在单位 Fréchet 阈值 $y=(y_1,y_2)$ 下，证明谱指数对共同尺度 $s>0$ 满足 $V(sy_1,sy_2)=s^{-1}V(y_1,y_2)$，并证明一侧阈值趋于无穷时退化到另一侧的单位 Fréchet 指数。

</div>

<div data-mb-exercise="ch43-ex02">

沿用标准方向 $Z$。若 $\rho=1$ 或 $-1$，不用 Student 分布函数，直接从谱期望求两种退化边界的指数。解释为什么完全反相关方向给出独立的上极值。

</div>

<div data-mb-exercise="ch43-ex03">

证明对 $x_1,x_2>0$，
$\max(x_1^{-\alpha},x_2^{-\alpha})\le V_\alpha(x_1,x_2)\le x_1^{-\alpha}+x_2^{-\alpha}$。
若 $|\rho|<1$，证明两个不等号都是严格的。

</div>

<div data-mb-exercise="ch43-ex04">

在共同尺度模型中，记 $C_n$ 为 $n$ 次测量中至少有一边超过其各自阈值 $a_nx_i$ 的次数。推导 $C_n$ 的极限分布，解释第 43.1 节的联合指数与它有什么关系。

</div>

<div data-mb-exercise="ch43-ex05">

只看两路相同单位 Fréchet 门槛。在 $\alpha\to\infty$ 时，分别令 $\alpha(1-\rho_\alpha)\to0$、$\tau\in(0,\infty)$、无穷，求极值系数的极限。最后一种情形可假设 $-1<\rho_\alpha<1$，不必另要求 $\rho_\alpha\to1$。

</div>
