# 第四十一章　经典测量误差与回归衰减

在线性回归模型中，解释变量存在加性测量误差时，基于观测变量的总体最小二乘斜率可能不同于潜在解释变量的响应系数。本章研究经典测量误差下的衰减系数、潜在斜率的可识别性，以及观测变量下的最优线性预测，并讨论 Berkson 型测量误差下的总体斜率。

## 41.1 经典加性测量误差的总体斜率

设潜在解释变量为 $X$，观测变量为 $W=X+U$，响应变量为 $Y=\alpha+\beta X+\varepsilon$。假定各变量均有有限二阶矩，$U$ 与 $X$ 独立，$\mathbb EU=0$，且 $\mathbb E[\varepsilon\mid X,U]=0$。令 $s_X^2=\operatorname{Var}X>0$、$s_U^2=\operatorname{Var}U$。总体上，以常数及 $W$ 张成的线性空间为投影空间，将 $Y$ 作线性投影所得的回归斜率为
$$
 b_W=\frac{\operatorname{Cov}(W,Y)}{\operatorname{Var}W}
     =\beta\frac{s_X^2}{s_X^2+s_U^2}
     =\beta\lambda_X .
 \tag{41.1}
$$
因为 $\operatorname{Cov}(W,Y)=\beta s_X^2$，读数的分母却多出一项 $s_U^2$。若记录独立同分布，样本最小二乘斜率以大数定律趋于 $b_W$。更多样本缩小估计 $b_W$ 的误差，并不能自动把 $b_W$ 变成 $\beta$。这里“变平”是绝对值减小；$\beta<0$ 时，斜率估计反而向数值更大的方向移动。

若已知测量误差方差，则可用矩关系
$$
 \beta=\frac{\operatorname{Cov}(W,Y)}{\operatorname{Var}W-s_U^2}.
 \tag{41.2}
$$
分母为潜在解释变量的方差。该方差较小时，通过两个方差之差恢复它可能造成数值敏感性。将分子、分母中的总体矩以相应的样本矩代替，得到一个估计规则；若估计的潜在方差非正，则此时不能据该规则进行有效的斜率校正，而不是潜在方差实际为负。 对独立同分布的成对观测，由 Cauchy–Schwarz 不等式，$W^2$、$WY$ 可积，对这些项与样本均值应用[第四十六章](46_integrable_iid_strong_law_by_truncation_and_maximal_control.md)的可积变量强大数定律，得样本方差与样本协方差几乎必然收敛于总体矩。因此在误差方差已知、$s_X^2>0$ 时，校正后分母最终几乎必然为正，且比率估计几乎必然收敛于 $\beta$。

## 41.2 潜在斜率的不可识别性

**命题 41.1（即使联合正态，单读数也未必识别真实斜率）。** 存在不同的 $\beta$ 和误差方差，使 $(W,Y)$ 的整个观测分布相同。

**证明。** 取相互独立的中心正态变量 $X,U,\varepsilon$，令 $\operatorname{Var}W=2$、$\operatorname{Var}Y=2$、$\operatorname{Cov}(W,Y)=1$。对任意 $t\in(1/2,2)$，设
$$
  s_X^2=t,\qquad s_U^2=2-t,\qquad \beta=1/t,\qquad
  \operatorname{Var}\varepsilon=2-1/t .
$$
上述方差均为正，代入得 $\operatorname{Var}Y=\beta^2t+2-1/t=2$、$\operatorname{Cov}(W,Y)=\beta t=1$，且 $\operatorname{Var}W=t+2-t=2$。中心联合正态分布由其协方差矩阵确定，故不同的 $t$ 对应相同的观测分布，但潜在响应系数不同。因此，仅凭该观测分布不能识别真实响应系数。

## 41.3 观测变量下的最优线性预测

若预测时仍可观测具有相同测量误差机制的 $W$，则用 $W$ 预测 $Y$ 的最优线性斜率为 $b_W$。将潜在响应系数 $\beta$ 直接乘以含误差的观测值，将其视为 $X$，一般不能得到最优线性预测。若 $X,U$ 均服从正态分布，由联合正态的条件均值公式得
$$
 \widetilde X(w)=\mathbb E[X\mid W=w]
               =\mu_X+\lambda_X(w-\mu_X),\qquad
 \mathbb E[Y\mid W=w]=\alpha+\beta\widetilde X(w),
 \tag{41.3}
$$
其中 $\mu_X=\mathbb EX$。响应误差 $\varepsilon$ 的条件均值假设保证第二式成立，而无须假定响应误差服从正态分布。先以 $\widetilde X$ 校准潜在解释变量，再代入真实响应系数，所得预测与最优线性预测相同。若不要求 $X,U$ 服从正态分布，则 $\widetilde X$ 的右端仍给出最优线性校准，但不一定等于条件均值。对于非线性响应，一般也不能以响应函数在条件均值处的取值替代其条件期望；例如 $\mathbb E[X^2\mid W]$ 还包含条件方差项。

## 41.4 Berkson 测量误差

若每份材料的设定温度为准确记录的 $W$，实际温度偏离设定值，模型可能是 $X=W+U$，且 $\mathbb E[U\mid W]=0$、$\mathbb E[\varepsilon\mid W]=0$。这种误差通常称为 Berkson 型。此时
$$
 \mathbb E[Y\mid W]=\mathbb E[\alpha+\beta(W+U)+\varepsilon\mid W]
                  =\alpha+\beta W.
$$
响应变量对设定值的总体斜率不衰减；未观测的温度偏差进入残差项。两类测量误差模型的区别在于 $W$ 是预先确定的输入设定值，还是潜在解释变量的含误差观测。因此仅依据测量误差方差不能确定适用的回归斜率校正方法。下一章讨论经典测量误差模型中如何通过重复测量获得（41.2）所需的附加矩信息。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 经典测量误差模型中，已知 $s_X^2=3,s_U^2=1,\beta=2$。求 $Y$ 关于 $W$ 的总体回归斜率。若仍使用相同的含误差观测值作最优线性预测，是否应采用斜率 $\beta$？

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 在（41.3）的正态假设下，取 $\mu_X=4$、$s_X^2=s_U^2=1$、$\alpha=1,\beta=2$。若观测值为 6，求校准后的解释变量取值与响应变量的条件均值，并与将观测值直接代入真实响应模型所得的预测比较。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 在命题 41.1 中分别取 $t=3/4$ 与 $t=3/2$，列出各自的真实响应系数及两项误差方差，验证对应观测变量的协方差矩阵相同。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 在 Berkson 型模型，$\beta=3$、$\operatorname{Var}U=2$、$\operatorname{Var}\varepsilon=1$，且两个误差独立于设定值、彼此也独立。求 $Y$ 对设定值的斜率及条件残差方差。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 已知观测矩 $\operatorname{Var}W=5,\operatorname{Cov}(W,Y)=6$。分别设测量误差方差为 2 和 $5/2$，用（41.2）估计 $\beta$。求在误差方差等于 2 处斜率关于误差方差的导数，并说明误差方差的取值接近 5 时斜率估计的敏感性。

</div>
