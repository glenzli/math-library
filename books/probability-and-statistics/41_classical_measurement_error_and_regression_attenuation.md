# 第四十一章　横坐标也有误差时，回归斜率为什么会变平

一批材料在不同真实温度下发生形变，但每次温度只能用有误差的探头读取。对实测温度和形变直接画回归线，斜率比实际物理关系小，并不奇怪：探头把横坐标扩散了，却没有让它和形变同比例地多变。本章先算这个差额，再把“根据同一探头预测形变”与“估温度真正的响应”分开。若记录的是设备设定值而不是探头读数，看似相同的误差大小还会得到不同结论。

## 41.1 经典加性测量误差的总体斜率

设真实输入为 $X$，记录读数 $W=X+U$，结果 $Y=\alpha+\beta X+\varepsilon$。假定所有量有二阶矩，$U$ 与 $X$ 独立、$\mathbb EU=0$，且 $\mathbb E[\varepsilon\mid X,U]=0$。令 $s_X^2=\operatorname{Var}X>0$、$s_U^2=\operatorname{Var}U$。在总体中，用截距与 $W$ 线性投影 $Y$ 的斜率是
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
分母是潜在输入变异。若输入变化本来就很小，仅靠两个较大方差相减恢复它会很敏感。把分子、分母中的总体矩以样本量代替只给一个估计规则；若算出非正的潜方差，是此规则当下无法用，并非真的测到了负方差。

## 41.2 为什么一套读数本身不够

**命题 41.1（即使联合正态，单读数也未必识别真实斜率）。** 存在不同的 $\beta$ 和误差方差，使 $(W,Y)$ 的整个观测分布相同。

**证明。** 取 $X,U,\varepsilon$ 独立中心正态，想让 $\operatorname{Var}W=2$、$\operatorname{Var}Y=2$、$\operatorname{Cov}(W,Y)=1$。对任一 $t\in(1/2,2)$，令
$$
  s_X^2=t,\qquad s_U^2=2-t,\qquad \beta=1/t,\qquad
  \operatorname{Var}\varepsilon=2-1/t .
$$
这些方差正，代入可核对 $\operatorname{Var}Y=\beta^2t+2-1/t=2$，$\operatorname{Cov}(W,Y)=\beta t=1$，而 $\operatorname{Var}W=t+2-t=2$。中心联合正态由这个协方差矩阵决定，因此各 $t$ 给同一观测律，却有不同的真实响应。再深的回归算法也不能靠这份观测律单独区分它们。

## 41.3 对读数做预测，并不总要“纠正”斜率

如果部署时仍看到含同样误差的 $W$，用 $W$ 预测 $Y$ 的最佳线性斜率恰是 $b_W$。拿真实斜率 $\beta$ 直接乘探头读数，把读数当成 $X$，反而一般不是最佳线性预测。若 $X,U$ 还都是正态，由联合高斯的条件均值得
$$
 \widetilde X(w)=\mathbb E[X\mid W=w]
               =\mu_X+\lambda_X(w-\mu_X),\qquad
 \mathbb E[Y\mid W=w]=\alpha+\beta\widetilde X(w),
 \tag{41.3}
$$
其中 $\mu_X=\mathbb EX$。这里 $\varepsilon$ 的条件均值假设使第二式成立，即使它本身不正态。先把读数变成校准后的 $\widetilde X$，再用真实斜率，给回同一个最佳预测。若不要求 $X,U$ 正态，$\widetilde X$ 的右侧仍为最佳**线性**校准，但未必等于真正的条件均值；若响应是非线性的，也不能一般地把条件均值塞进非线性响应替代条件期望，例如 $\mathbb E[X^2\mid W]$ 还包含条件方差。

## 41.4 设定值与真实温度的关系反过来时，结果也不同

若每份材料的设定温度为准确记录的 $W$，实际温度偏离设定值，模型可能是 $X=W+U$，且 $\mathbb E[U\mid W]=0$、$\mathbb E[\varepsilon\mid W]=0$。这种误差通常称为 Berkson 型。此时
$$
 \mathbb E[Y\mid W]=\mathbb E[\alpha+\beta(W+U)+\varepsilon\mid W]
                  =\alpha+\beta W.
$$
对设定值的斜率不衰减，只是未观测的温度偏离进入残差。要判断误差类型，先问 $W$ 是事前设定的输入，还是对已有真实输入的有噪观测。仅凭一个仪器“误差大小”的数字，不能替两者选同一修正。下一章回到经典读数误差，看看重复测量怎样提供（41.2）缺失的信息。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 经典误差下已知 $s_X^2=3,s_U^2=1,\beta=2$。求 $W$ 对 $Y$ 的总体回归斜率。如果把任务改成用同一探头读数作最佳线性预测，应改回 $\beta$ 吗？

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 在（41.3）的正态条件下，取 $\mu_X=4$、$s_X^2=s_U^2=1$、$\alpha=1,\beta=2$。若读数为 6，求校准后的输入与结果的条件均值，并与把读数直接当成真实输入比较。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 在命题 41.1 中分别取 $t=3/4$ 与 $t=3/2$，列出各自的真实斜率及两项误差方差，核对它们给相同的观测协方差。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 在 Berkson 型模型，$\beta=3$、$\operatorname{Var}U=2$、$\operatorname{Var}\varepsilon=1$，且两个误差独立于设定值、彼此也独立。求 $Y$ 对设定值的斜率及条件残差方差。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 观测矩为 $\operatorname{Var}W=5,\operatorname{Cov}(W,Y)=6$。假定测量误差方差先取 2、再取 $5/2$，分别用（41.2）估 $\beta$。算在误差方差为 2 处的导数，并说明为什么估计减去的方差越接近 5，斜率越不稳定。

</div>
