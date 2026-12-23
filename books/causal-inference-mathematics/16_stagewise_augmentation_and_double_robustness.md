# 第十六章　两个时间点的模型分别错一点，会怎样影响政策估计

评价两次维护的政策时，可以拟合设备结果再沿时间向后推，也可以估计每次行动原有的概率再重加权。前一种方法怕结果模型偏，后一种方法怕行动概率偏，尤其怕罕见行动的权重太大。如果把预测留下的误差也带进去，错误不会简单地逐个相加：在每一阶段，行动概率的错误要遇上该阶段预测的错误才会留下偏差。本章把这种抵消写成可逐项验证的恒等式，并说明在哪些条件下还可用它做推断。

## 16.1 把后推读数与两次加权残差放在一起

沿用[第十五章](15_longitudinal_g_formula_and_policy_weights.md)的可识别政策。写
$$
\begin{aligned}
Q_1(H_1)&=\sum_b g_1(b\mid H_1)\mu_1(H_1,b),
&\mu_0(H_0,A_0)&=\mathbb E[Q_1(H_1)\mid H_0,A_0],\\
Q_0(H_0)&=\sum_a g_0(a\mid H_0)\mu_0(H_0,a),
&\psi(g)&=\mathbb E Q_0(H_0).
\end{aligned}
$$
候选结果回归记为 $\widetilde\mu_0,\widetilde\mu_1$，并按政策取平均得到 $\widetilde Q_0,\widetilde Q_1$。候选行动概率记为 $\widetilde e_0,\widetilde e_1$，相应政策权重记为 $\widetilde W_j=g_j(A_j\mid H_j)/\widetilde e_j(A_j\mid H_j)$。初步把这些候选函数看作固定，并要求它们在政策使用的行动上分母有正下界、结果项可积。定义单条记录的增广读数
$$
D_{\widetilde\eta}(O)=
 \widetilde Q_0(H_0)
 +\widetilde W_0\{\widetilde Q_1(H_1)-\widetilde\mu_0(H_0,A_0)\}
 +\widetilde W_0\widetilde W_1\{Y-\widetilde\mu_1(H_1,A_1)\}.
$$
第一项是基线预测，第二项修正从基线到中途的预测，第三项修正中途到最终结果的预测。到达第二项只需执行第一行动，所以第二项只乘第一阶段的权重。

## 16.2 偏差是两项逐阶段乘积

记 $\delta_j=\widetilde\mu_j-\mu_j$，并定义
$$
B_j(h)=\sum_a g_j(a\mid h)
\left(1-\frac{e_j(a\mid h)}{\widetilde e_j(a\mid h)}\right)\delta_j(h,a).
$$

**定理 16.1（精确偏差与逐阶段稳健性）。** 对上述固定候选函数，
$$
\mathbb E D_{\widetilde\eta}(O)-\psi(g)
=\mathbb E B_0(H_0)+\mathbb E[\widetilde W_0 B_1(H_1)].
$$
所以每一阶段若行动模型或该阶段结果回归至少有一个正确，两项均为零。这两个阶段允许采用不同的正确分支。

**证明。** 写 $\widetilde Q_j-Q_j=\sum_a g_j(a\mid H_j)\delta_j(H_j,a)$。因 $\mathbb E[Y-\mu_1(H_1,A_1)\mid H_1,A_1]=0$，末项取条件期望只余 $-\widetilde W_0\mathbb E[\widetilde W_1\delta_1(H_1,A_1)\mid H_1]$。第二项中 $\widetilde W_0\{Q_1(H_1)-\mu_0(H_0,A_0)\}$ 的均值为零，故扣掉 $\psi$ 后，剩下
$$
\mathbb E[(\widetilde Q_0-Q_0)-\widetilde W_0\delta_0(H_0,A_0)]
+\mathbb E\!\left[\widetilde W_0\bigl\{
(\widetilde Q_1-Q_1)-\mathbb E[\widetilde W_1\delta_1(H_1,A_1)\mid H_1]
\bigr\}\right].
$$
第一括号按观测行动概率 $e_0$ 展开条件期望，得到 $B_0$；第二括号按 $e_1$ 展开，得到 $B_1$。若在某阶段 $\widetilde e_j=e_j$，乘积第一个因子为零；若 $\widetilde\mu_j=\mu_j$，则第二个因子为零。 $\square$

第一阶段的正确结果模型是对**真实**后推读数 $Q_1$ 作条件平均所得到的 $\mu_0$。若拿一份有误的 $\widetilde Q_1$ 去回归，即使把这个回归拟合得很精确，也不自动等于正确的 $\mu_0$。双重稳健是在模型条件成立时获得的性质，而不是说任何两个拟合步骤都能为彼此兜底。纵向增广估计的背景可读 [Bang 与 Robins 的原论文](https://doi.org/10.1111/j.1541-0420.2005.00377.x)。

例如候选分母在使用的行动上都至少为 $\epsilon>0$，用 $\nu_j(dh,da)=P_{H_j}(dh)g_j(da\mid h)$ 定义二范数，则由 Cauchy–Schwarz，
$$
\left|\mathbb E D_{\widetilde\eta}-\psi(g)\right|
\le
\epsilon^{-1}\|\widetilde e_0-e_0\|_{\nu_0,2}\|\delta_0\|_{\nu_0,2}
+\epsilon^{-2}\|\widetilde e_1-e_1\|_{\nu_1,2}\|\delta_1\|_{\nu_1,2}.
$$
第二项多一个 $\epsilon^{-1}$ 是因为外面还有第一行动权重。于是模型都不必无误，但它们的误差乘积必须够小；权重接近分母零边界时，这个控制会变差。

## 16.3 把拟合和评估分开，才好解释经验平均的误差

用一份训练样本拟合候选函数，再在独立的 $m$ 条记录上平均增广读数，得到 $\widehat\psi=P_mD_{\widetilde\eta}$。令 $D_\eta$ 表示所有函数正确时的读数，并记 $P$ 为一个新记录的总体分布。如果 $D_\eta$ 有有限二阶矩、训练所得 $D_{\widetilde\eta}$ 满足 $\|D_{\widetilde\eta}-D_\eta\|_{P,2}=o_{\mathbb P}(1)$，且上面的两项偏差之和为 $o_{\mathbb P}(m^{-1/2})$，则
$$
\sqrt m(\widehat\psi-\psi(g))\Rightarrow N(0,\operatorname{Var}(D_\eta(O))).
$$
确实，写
$$
\widehat\psi-\psi(g)=(P_m-P)D_\eta
 +(P_m-P)(D_{\widetilde\eta}-D_\eta)
 +(PD_{\widetilde\eta}-\psi(g)).
$$
第二项给定训练样本后均值为零，乘根号 $m$ 的条件方差不超过 $\|D_{\widetilde\eta}-D_\eta\|_{P,2}^2$，故趋零依概率；第三项按偏差假设也可忽略。第一项是正确读数的独立均值，应用通常中心极限定理即可。误差各为 $O_{\mathbb P}(m^{-1/4})$ 只保证乘积是 $O_{\mathbb P}(m^{-1/2})$，不足以直接使用这个零偏的极限。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 只评估第一阶段总取行动一的情形，将第二阶段设为没有选择。真行动一的概率为 $1/2$，候选概率为 $1/4$；候选结果回归在行动一处比真值高 $1/5$。求该增广读数的偏差。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 用第十五章二值设备例子，政策总设 $(A_0,A_1)=(1,0)$。候选第一行动一概率为 $1/4$、候选第一回归正确；第二行动模型正确，但候选 $\widetilde\mu_1(H_1,0)=L_1+1$。直接算增广读数的三项期望。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 若第一行动模型正确、第二结果回归正确，但另两个候选函数均可能有误，证明偏差仍为零。为什么不能据此说，估计量对所有数据生成机制都无偏？

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 在候选分母统一远离零时，设两阶段的行动模型及回归误差均为 $O_{\mathbb P}(m^{-1/4})$。判断单凭此速率能否推出根号尺度偏差消失。若每阶段分别有一个误差速率 $m^{-1/3}$、另一个 $m^{-1/4}$，又有什么不同？

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 只考虑一次行动，基线固定，$A\sim\operatorname{Bernoulli}(1/4)$，政策总取一；给定 $A=1$，$Y$ 是均值 $1/2$ 的 Bernoulli 读数。用真函数求普通逆概率读数和增广读数各自的均值与方差。

</div>
