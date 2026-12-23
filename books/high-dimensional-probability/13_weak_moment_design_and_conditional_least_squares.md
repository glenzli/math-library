# 第十三章　只控制稍高于二阶的矩，最小二乘还能有多稳

假如观测向量有长尾，不能用高斯矩阵的谱界照搬到设计表里；但回归也未必需要同时锁住最大和最小两个特征值。首先要确认的是，样本在任意参数方向上都有足够的辨识力。上一章把这个任务交给小球概率，本章用稍高于二阶的矩直接给出这个概率，再把下端界接到条件回归误差。这样可以分开三件事：总体上某个方向有多少变化、这份样本有没有看见它、以及看见之后响应噪声会将估计扰动多少。

## 13.1 弱矩推出不总是很小的投影

记 $\Sigma=\mathbb E[XX^\top]\succ0$，并令白化变量 $Z=\Sigma^{-1/2}X$，使 $\mathbb E ZZ^\top=I_d$。假设存在 $p>1$ 与 $B<\infty$，对任意单位向量都有 $\mathbb E|u^\top Z|^{2p}\le B$。这只要求高于二阶一点的矩；用白化变量是为了陈述假设，并不要求估计器事先知道 $\Sigma$。

**引理 13.1（弱矩的小球下界）。** 在上述条件下，
$$
\Pr(|u^\top Z|\ge 1/\sqrt2)\ge q_p,\qquad
q_p=2^{-p/(p-1)} B^{-1/(p-1)}
$$
对所有单位 $u$ 同时作为总体结论成立。若 $p=2$，可写成 $q_2=1/(4B)$。

**证明。** 固定单位 $u$，设 $V=(u^\top Z)^2$，则 $\mathbb EV=1$。事件 $V<1/2$ 对均值的贡献至多 $1/2$。其余贡献用 Hölder 控制：
$$
1/2\le \mathbb E[V\mathbf1_{\{V\ge1/2\}}]
    \le (\mathbb EV^p)^{1/p}\Pr(V\ge1/2)^{1-1/p}
    \le B^{1/p}\Pr(V\ge1/2)^{1-1/p}.
$$
解这个不等式即可。 $p=2$ 时正是对非负 $V$ 用二阶矩小球论证得到的常数。 $\square$

**定理 13.2（将样本曲率下界搬回原坐标）。** 取 $t=1/(2\sqrt2)$、$q=q_p$，令 $\widehat\Sigma=n^{-1}\sum_i X_iX_i^\top$。若
$$
n\ge \max\!\left\{ (16/(tq))^2 d,\quad 8q^{-2}\log(1/\delta)\right\},
$$
则以概率至少 $1-\delta$，有
$$
\widehat\Sigma\succeq c_*\Sigma,\qquad c_*=t^2q/2=q/16 .
$$
特别地，当 $p=2$ 时 $c_*=1/(64B)$。

**证明。** 将[第十二章](12_small_ball_empirical_quadratic_lower_bounds.md)定理 12.2 用于独立的白化样本。它们满足 $\mathbb E\|Z\|^2=d$，且引理 13.1 给所需门槛 $2t$ 的小球概率。样本量的两个条件使定理中的两个扣除项分别不超过 $q/4$，所以白化的经验二阶矩至少为 $(t^2q/2)I_d$。该矩正是 $\Sigma^{-1/2}\widehat\Sigma\Sigma^{-1/2}$，左右同乘 $\Sigma^{1/2}$ 恢复所述矩阵下界。 $\square$

这个界给的是相对总体坐标的最小曲率，而不是估计 $\widehat\Sigma$ 的完整谱。某些实际模型可得到更小的样本常数，本章保留的是一个用同样假设即可逐步证明的版本。小球法在重尾学习中的原始论证可参见 [Mendelson 的研究](https://proceedings.mlr.press/v35/mendelson14.html)。

## 13.2 条件于设计，噪声只经过一次矩阵逆

设 $(X_i,Y_i)$ 独立同分布，且 $Y_i=X_i^\top\theta_*+\xi_i$，其中 $\mathbb E[\xi_i\mid X_i]=0$、$\mathbb E[\xi_i^2\mid X_i]\le\sigma^2<\infty$。在 $\widehat\Sigma$ 可逆的样本上定义普通最小二乘估计 $\widehat\theta$，若奇异则预先约定用一个任意固定值作报告。下面只对前一种情况验证误差，且不把已知 $\Sigma$ 当作拟合流程的输入。若预测下一个独立且同分布的设计点 $X_{\rm new}$，平均平方预测偏差为
$$
\mathbb E\!\left[(X_{\rm new}^\top(\widehat\theta-\theta_*))^2
 \mid (X_i,Y_i)_{i=1}^n\right]
=\bigl\|\Sigma^{1/2}(\widehat\theta-\theta_*)\bigr\|^2 .
$$

**命题 13.3（好设计上的条件风险）。** 给定一份满足 $\widehat\Sigma\succeq c_*\Sigma$ 的设计，最小二乘参数条件均值为 $\theta_*$，且
$$
\mathbb E\!\left[\bigl\|\Sigma^{1/2}(\widehat\theta-\theta_*)\bigr\|^2\mid X_1,\ldots,X_n\right]
\le\frac{\sigma^2 d}{n c_*}.
$$
若再用定理 13.2，则对 $0<\eta<1$，以至少 $1-\delta-\eta$ 的总概率，平方预测偏差不超过 $\sigma^2 d/(n c_*\eta)$。

**证明。** 正规方程给
$$
\widehat\theta-\theta_*=\widehat\Sigma^{-1}\frac1n\sum_i X_i\xi_i .
$$
给定设计，误差条件均值为零，且不同样本的误差仍条件独立。条件协方差因而至多为
$$
\frac{\sigma^2}{n^2}\widehat\Sigma^{-1}\left(\sum_i X_iX_i^\top\right)\widehat\Sigma^{-1}
=\frac{\sigma^2}{n}\widehat\Sigma^{-1}.
$$
与总体预测矩配对取迹，得到上界 $(\sigma^2/n)\operatorname{tr}(\Sigma^{1/2}\widehat\Sigma^{-1}\Sigma^{1/2})$。在好设计事件上，谱下界使迹至多 $d/c_*$，得到条件风险。若 $\sigma>0$，给定每份好设计用 Markov 不等式，超过所述门槛的条件概率至多 $\eta$；若 $\sigma=0$，好设计上参数误差直接为零。再合并坏设计概率至多 $\delta$。 $\square$

这是好设计上的条件结论。若要给所有抽样结果上的无条件均方保证，还需要控制罕见的近奇异设计上的误差，或改用在这些样本上也稳定的估计程序。它也没有声称在响应误差只有有限方差时得到了指数级尾概率；这里对响应噪声用了条件二阶矩和 Markov 界。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 若 $Z$ 的坐标是独立公平符号，展开 $\mathbb E(u^\top Z)^4$，说明可以取 $B=3$ 与 $p=2$，给出定理 13.2 的 $q$ 和 $c_*$。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 对每个单位 $u$ 只知道 $\mathbb E|u^\top Z|^3\le2$，并且 $Z$ 已白化。代入引理 13.1 求一个统一阈值概率，再给出定理 13.2 对应的相对谱下界常数。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 回到上一章练习 12.3 的正负坐标样本。求其四阶投影矩上确界 $B$，比较引理 13.1 给出的 $q$ 与在坐标方向上实际越过 $1/\sqrt2$ 的概率。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 设 $\Sigma=\operatorname{diag}(1,100)$，某次设计满足 $\widehat\Sigma\succeq\Sigma/4$。用命题 13.3 给两个坐标参数误差的条件方差上界和整体预测风险上界。为什么第二个原始坐标的参数方差较小不意味着它对预测也不重要？

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 固定第 1、2 个设计向量为 $(1,0)^\top$，第 3 个为 $(0,2)^\top$，给定设计的三个响应误差独立同方差 $\sigma^2$ 且均值为零。直接求最小二乘误差和协方差；若新设计点恰是各向同性，求条件平方预测风险。

</div>
