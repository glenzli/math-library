# 第三十六章　低秩高斯似然漏掉的部分怎样用迹补回来

上一章说明，只把诱导点解释出的协方差放进似然，会把剩余场当成零。换一种做法：保留给定诱导点时的剩余分布，只近似诱导点经过数据更新后的分布。对有限高斯模型，最优的这种近似可直接计算；似然下界比分别算出的低秩似然多扣一项，正好是按观测噪声量纲折算的剩余总方差。

## 36.1 只改变诱导值的后验，不改变剩余场先验

沿用[上一章](35_gaussian_inducing_points_and_residual_uncertainty.md)的 $F=BU+V$，$U\sim N(0,K_{S,S})$、$V\sim N(0,R)$ 相互独立，$Q=B K_{S,S} B^\top$。观测模型为 $Y=H(BU+V)+\varepsilon$，$\varepsilon\sim N(0,D)$，$D\succ0$。定义两个观测协方差部分
$$
 A=D+H Q H^\top,\qquad E=H R H^\top .
 \tag{36.1}
$$
因此真观测密度是 $p(y)=N(y;0,A+E)$。这里 $N(y;\mu,\Sigma)$ 表示高斯密度在 $y$ 的值。$A$ 正定，$E$ 半正定，故两个所用高斯密度均定义良好。

令 $p_U,p_V$ 表示先验测度。用近似联合后验 $q_U(du)\,p_V(dv)$，即只容许 $U$ 的分布因数据而变化。对相对于 $p_U$ 绝对连续且使下式各项有限的 $q_U$，定义
$$
 \mathcal L_y(q_U)
 =\mathbb E_{q_U p_V}\log p(y\mid U,V)-D_{\rm KL}(q_U\|p_U).
 \tag{36.2}
$$
$V$ 即使退化，也不必写 Lebesgue 密度：只需相对先验乘积测度使用密度比。Bayes 公式给
$$
 \log p(y)-\mathcal L_y(q_U)
 =D_{\rm KL}\bigl(q_U p_V\,\|\,p_{U,V\mid y}\bigr)\ge0 .
 \tag{36.3}
$$
具体是把右侧的对数密度比展开成 $\log(dq_U/dp_U)-\log p(y\mid U,V)+\log p(y)$，再取近似后验下的均值。此处 KL 是从近似后验到真后验的方向，不是比较两个观测分布的 KL。

## 36.2 求出该近似族中的最优值

**定理 36.1（低秩边际似然减去剩余迹）。** 在上述近似族中，
$$
 \sup_{q_U}\mathcal L_y(q_U)
 =\log N(y;0,A)-\tfrac12\operatorname{tr}(D^{-1}E).
 \tag{36.4}
$$
最大点为忽略 $V$ 的模型 $y=HBU+\varepsilon$ 对 $U$ 的高斯后验。该后验再与先验剩余场 $V$ 组成近似，仍有给定诱导点后的剩余协方差 $R$。

**证明。** 条件于 $U=u$，以 $V$ 的零均值和协方差计算对数似然二次项：
$$
 \begin{aligned}
 \mathbb E_{p_V}[(y-HBu-HV)^\top D^{-1}(y-HBu-HV)]
 &= (y-HBu)^\top D^{-1}(y-HBu)+\operatorname{tr}(D^{-1}E).
 \end{aligned}
$$
交叉项均值为零。故 $\mathcal L_y(q_U)+\tfrac12\operatorname{tr}(D^{-1}E)$ 等于 $\mathbb E_{q_U}\log N(y;HBU,D)-D_{\rm KL}(q_U\|p_U)$。令 $q_U^*$ 为密度比与 $N(y;HBu,D)$ 成比例的 $p_U$ 倾斜，即低秩模型的后验。再用 Bayes 公式展开，上式等于 $\log\int N(y;HBu,D)\,p_U(du)-D_{\rm KL}(q_U\|q_U^*)$。积分是高斯边际密度 $N(y;0,A)$，而 KL 非负并在 $q_U=q_U^*$ 时取零。这个后验均值与协方差有限，属于允许的近似族，因而（36.4）取到。

例如若只观测 $U$ 的线性组合，则 $HV=0$ 几乎处处，因而 $E=0$。后验不会改变 $V$，本节的最优值恰为真似然，没有需要扣掉的剩余迹。相反，即使 $y$ 恰好很小，观测仍可能会更新残差方差；于是变分差值未必为零。

## 36.3 从一次观察差值到平均差值

记 $\mathcal L_y^*$ 为（36.4）。将两个高斯对数密度逐项相减得
$$
 \begin{aligned}
 \log p(y)-\mathcal L_y^*
 &=\tfrac12\operatorname{tr}(D^{-1}E)
   -\tfrac12\log\det(I+A^{-1/2}EA^{-1/2})\\
 &\quad +\tfrac12 y^\top\bigl(A^{-1}-(A+E)^{-1}\bigr)y.
 \end{aligned}
 \tag{36.5}
$$
第二项非正、第三项非负，因为 $A+E\succeq A$，逆矩阵序反向。这也可以在 $A$ 的白化坐标中逐特征值检查。两项并存说明只比较剩余迹并不能确定某一份读数上的下界质量。

**命题 36.2（真实模型平均下的迹界）。** 若 $Y\sim N(0,A+E)$，则
$$
 \begin{aligned}
 \mathbb E[\log p(Y)-\mathcal L_Y^*]
 &=\tfrac12\operatorname{tr}(D^{-1}E)
 +\tfrac12\left(\operatorname{tr}(A^{-1}E)-
       \log\det(I+A^{-1/2}EA^{-1/2})\right).
 \end{aligned}
 \tag{36.6}
$$
因此平均差在 $\tfrac12\operatorname{tr}(D^{-1}E)$ 与 $\operatorname{tr}(D^{-1}E)$ 之间。

**证明。** 对（36.5）的二次项用 $\mathbb E[YY^\top]=A+E$ 得迹
$$
 \operatorname{tr}((A^{-1}-(A+E)^{-1})(A+E))
 =\operatorname{tr}(A^{-1}E),
$$
给等式。令 $\lambda_j\ge0$ 为 $A^{-1/2}EA^{-1/2}$ 的特征值，括号等于 $\sum_j[\lambda_j-\log(1+\lambda_j)]\ge0$，且不超过 $\sum_j\lambda_j=\operatorname{tr}(A^{-1}E)$。由 $A\succeq D$ 得 $A^{-1}\preceq D^{-1}$；用 $E^{1/2}$ 作合同并取迹给 $\operatorname{tr}(A^{-1}E)\le\operatorname{tr}(D^{-1}E)$，上下界成立。

取两个独立场值，方差为 1 与 4，只保留第一个，而第二个读数被噪声方差 1 测量。这时 $A=1,E=4$；似然下界为 $\log N(y;0,1)-2$，真似然是 $\log N(y;0,5)$。在 $y=0$ 处，两者之差为 $2-\tfrac12\log5$，低于平均差 $4-\tfrac12\log5$；因为这次没有明显的读数，二次项未贡献，平均时却不能省掉。

## 36.4 选择一个新诱导点时，迹能给什么依据

上一章命题 35.3 给出 $E=HRH^\top$ 的秩一变化。若目的是减少平均差的易算上界 $\operatorname{tr}(D^{-1}E)$，可以在所有未保留坐标 $j$ 中挑使
$$
 \frac{(H R_{:,j})^\top D^{-1}(H R_{:,j})}{R_{jj}}
$$
最大的一个。它算的是**这一步的迹减少量**，不是任意数据上似然下界的最大改善。如果读数只在某个局部形成了一次很大的波动，式（36.5）的二次项会偏重该方向，取点判断就可能与迹目标不同。

同理，使用（36.4）时不应把近似联合后验当成真后验：残差 $V$ 的协方差仍然是其先验值，而真数据一般通过 $HV$ 告诉了我们关于残差的信息。这与上一章直接删掉 $V$ 的低秩后验不同，不能把两种近似混成同一条不确定性保证。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 假设 $H$ 只取保留坐标的线性组合。证明真实后验对 $V$ 不作更新，并计算（36.4）与真对数似然之差。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 对第二节末所说现象，用第三节的标量例求 $y=0$ 的具体差值，并给出在真实数据律下的期望差。为什么两者不同？

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 取 $D=I_2,A=\operatorname{diag}(2,3),E=\operatorname{diag}(1,2)$。计算（36.6），与仅用剩余迹的上下界比较。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 给定当前 $R=\operatorname{diag}(0,4,1)$，只有第三个位置被方差 1 的噪声测量。选择第二或第三点作为下一诱导点，分别减少多少观测迹？和只挑剩余方差最大的位置有何不同？

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 两个独立场值的方差分别为 4 与 1，二者都以独立方差 1 噪声观测。只保留一个诱导点，观测为 $y=(0,10)^\top$。分别计算两种选择的迹和实际差值，指出迹较小的选择是否在这份数据上有更紧的下界。

</div>
