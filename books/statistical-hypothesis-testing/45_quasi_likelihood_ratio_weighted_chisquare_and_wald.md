# 第四十五章　似然比还可以算，为什么原来的卡方临界值不能照抄

在上一章的工作似然中，点估计仍然可能相合，方差需要用真实得分波动校准。现在比较两种拟合：一种允许参数自由变化，另一种要求某个关系成立。完整拟合拿到的准则不会更低，所以差值依然可以作为检验统计量；不过“差值应与哪条曲线比较”是另一回事。正确设定时，拟合曲率与得分波动相同，经过缩放恰好产生标准卡方。模型错设以后，这两个方向会错开。本章从局部二次式看清错开如何进入每一个自由方向，并说明何时用一个乘数补救仍不够。

## 45.1　点原假设：从二次型读出加权卡方

沿用第 44 章的正则假设，进一步设 $B\succ0$。记

$$
Z_n=\sqrt n\,\nabla L_n(\theta^\star)
  \Longrightarrow Z\sim\mathcal N(0,B).
$$

对任意有界的局部参数 $u=\sqrt n(\theta-\theta^\star)$，Taylor 展开及 Hessian 的局部一致收敛给

$$
n[L_n(\theta^\star+u/\sqrt n)-L_n(\theta^\star)]
=Z_n^\top u-\frac12 u^\top A u+o_P(1),
$$

其中余项在每个固定有界集合内一致。由第 44 章，$\widehat u=\sqrt n(\widehat\theta-\theta^\star)=A^{-1}Z_n+o_P(1)$，故代入有界概率的 $\widehat u$ 合法。若要检验 $H_0:\theta^\star=\theta_0$，则在原假设下

$$
2n[L_n(\widehat\theta)-L_n(\theta_0)]
\Longrightarrow Z^\top A^{-1}Z
\ \overset{d}{=}\ \sum_{j=1}^d\lambda_j\xi_j^2,
$$

其中 $d$ 是参数维数，$\xi_j$ 为独立标准正态，$\lambda_j$ 为 $A^{-1/2}BA^{-1/2}$ 的特征值。最后的同分布由 $A^{-1/2}Z$ 的协方差正交对角化得到。只有当有关特征值都为 1 时，才得到未校正的 $\chi_d^2$；这是比较拟合的准则，不是检验真实分布整个落在工作模型族里的拟合优度检验。

**例。** 用工作方差 $d_0^2$ 的正态拟合均值，此统计量精确等于 $n(\overline X-\mu_0)^2/d_0^2$。若真实方差为 $\tau^2$，其极限为 $(\tau^2/d_0^2)\chi_1^2$。工作方差取得太小，用普通卡方临界值时便会过度拒绝原假设。多个方向的失配程度不同时，不能指望用一个公用倍数把所有方向的权重一起改对。

## 45.2　检验部分线性限制时，投影的曲率与波动仍应分开

设原假设是 $R\theta^\star=r$，$R$ 是满行秩的 $q\times d$ 矩阵。令 $\widehat\theta_R$ 为受限样本最大点，假设其也相合、位于可行仿射集的相对内部。记

$$
L=RA^{-1}R^\top,\qquad
\Omega=RA^{-1}BA^{-1}R^\top.
$$

二者都正定。**命题 45.1（仿射限制下的工作似然比）。** 在原假设下，

$$
2n[L_n(\widehat\theta)-L_n(\widehat\theta_R)]
\Longrightarrow (RA^{-1}Z)^\top L^{-1}(RA^{-1}Z).
$$

这个二次型是以 $L^{-1/2}\Omega L^{-1/2}$ 的特征值为权重的 $q$ 项卡方和。作为对照，令 $\widehat\Omega=R\widehat A^{-1}\widehat B\widehat A^{-1}R^\top$，则

$$
n(R\widehat\theta-r)^\top\widehat\Omega^{-1}(R\widehat\theta-r)
\Longrightarrow \chi_q^2.
$$

**证明。** 先对受限估计量在 $\ker R$ 的一组正交坐标上写第 44 章的一阶展开，因 $A$ 在子空间上仍正定，受限的局部误差也有界于概率；若子空间只有零点，此结论直接成立。展开的一阶项分别是对二次准则 $Z_n^\top u-u^\top Au/2$ 作不受限与 $Ru=0$ 的最大化。完整论证是：一阶条件的 Hessian 在一致极限中为 $-A$；沿子空间解出来的受限局部误差，与上述约束二次式最优点相差 $o_P(1)$。对二次式配方后，差值是 $\tfrac12$ 乘从无约束最优点 $u_0=A^{-1}Z_n$ 到约束面的平方 $A$-距离。满足 $Ru=0$ 且使这距离最小的修正是

$$
u_0-u_R=A^{-1}R^\top L^{-1}R u_0.
$$

它满足所需的限制，而且在 $A$-内积下和每个 $v\in\ker R$ 正交，故确为最近点。代回并取极限得到第一式；再对相应 Gaussian 二次型对角化即可读出权重。对 Wald 式，用上一章的极限得到 $\sqrt n(R\widehat\theta-r)\Longrightarrow\mathcal N(0,\Omega)$，再用 $\widehat\Omega\to_P\Omega$ 进行学生化，即为标准卡方。∎

如果工作模型正确，$B=A$，因此 $\Omega=L$，两个统计量的大样本分布一致。错设时，漏掉的是限制方向上的真实波动；稳健校准不能由二次式“看起来像”标准似然比就省略。

## 习题

<div data-mb-exercise="ch45-ex01">

用工作方差 $1$ 的正态模型拟合均值，但真实数据独立服从方差为 $4$ 的正态。在均值原假设成立时，求工作似然比统计量的精确分布。若仍用 $\chi_1^2$ 的 $0.95$ 分位数，拒绝概率是大于还是小于 $0.05$？

</div>

<div data-mb-exercise="ch45-ex02">

设点原假设的卡方权重 $\lambda_1,\dots,\lambda_d$ 均正。只用均值与方差证明：如果某个常数 $c>0$ 可把 $c\sum_j\lambda_j\xi_j^2$ 变成 $\chi_d^2$，则所有权重原本必须相同。

</div>

<div data-mb-exercise="ch45-ex03">

设 $A=\mathrm{diag}(2,1)$、$B=\mathrm{diag}(4,4)$，检验限制 $R=(1,1)$ 给出的一个线性组合。求 $L,\Omega$ 及工作似然比的极限权重。

</div>

<div data-mb-exercise="ch45-ex04">

回到练习 45.1，真实方差现在未知，且只假设独立同分布、有限正方差。写出以剩余平方均值估计真实方差的稳健 Wald 统计量，并求其原假设的大样本分布。

</div>

<div data-mb-exercise="ch45-ex05">

当 $B=A$ 时，直接用 $\Omega,L$ 的定义核对限制下的工作似然比极限。为什么卡方自由度是约束矩阵的行秩，而不是完整模型的参数数目？

</div>
