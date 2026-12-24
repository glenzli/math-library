# 第四十一章　Poisson 后验矩的边际概率比率与贝叶斯决策

一系列独立计数实验的潜在发生强度可能各不相同。若某次实验读到很少的计数，并不意味着它的真实强度就等于计数，尤其在低计数时随机误差很大。一个先验分布可以描述这些潜强度之间的差异；但先验本身也往往未知。本章证明，对于 Poisson 观测，潜强度的后验矩可以直接由观测计数的边际概率比率表示。这使得估计边际频数便有可能近似最优贝叶斯决策，并为下一章的经验贝叶斯误差分析提供精确基准。

## 41.1 潜在强度与观测概率表

令 $\Lambda\ge0$ 为潜强度随机变量，具有任意概率分布 $G$，假设其取有限实值。给定 $\Lambda=\lambda$，计数 $X$ 服从 Poisson$(\lambda)$。对不同实验，潜强度相互独立且同分布，条件计数也独立。边际概率为
$$
 p_x=P(X=x)=\int_0^\infty e^{-\lambda}\frac{\lambda^x}{x!}\,G(d\lambda),
 \quad x=0,1,\ldots.
$$
对 $\lambda=0$ 的零计数，按 $0^0=1$ 处理；$p_0>0$ 恒成立，若 $G$ 在 $(0,\infty)$ 上有正质量，则每个 $p_x$ 都严格正。若 $G$ 恒为零，则所有正计数的边际概率都是零，在这些未发生状态上不需指定有统计含义的后验。

**命题 41.1（后验密度相对先验的形式）。** 对 $p_x>0$，
$$
 G_x(d\lambda)=P(\Lambda\in d\lambda\mid X=x)
 =\frac{e^{-\lambda}\lambda^x}{x!p_x}\,G(d\lambda).
 \tag{41.1}
$$
这是以先验测度为参照写出的后验，不要求 $G$ 有 Lebesgue 密度。

**证明。** 对任意 Borel 集合 $E\subseteq[0,\infty)$，$P(\Lambda\in E,X=x)=\int_Ee^{-\lambda}\lambda^x/x!\,G(d\lambda)$，除以 $p_x$ 即得条件概率。该表达也说明，给定任何正概率计数，用后验求有限阶强度矩必有限：对整数 $r\ge0$，$e^{-\lambda}\lambda^{x+r}$ 在非负实轴上有界，且后验归一分母严格正。

## 41.2 边际概率如何编码后验矩

**定理 41.2（Poisson 后验矩比率）。** 对非负整数 $r$ 及 $p_x>0$，
$$
 \mathbb E(\Lambda^r\mid X=x)
 =\frac{(x+r)!}{x!}\frac{p_{x+r}}{p_x}.
 \tag{41.2}
$$
特别地，记 $\delta(x)=\mathbb E(\Lambda\mid X=x)$、$v(x)=\operatorname{Var}(\Lambda\mid X=x)$，则
$$
 \delta(x)=(x+1)\frac{p_{x+1}}{p_x},\qquad
 v(x)=(x+1)(x+2)\frac{p_{x+2}}{p_x}-\delta(x)^2 .
 \tag{41.3}
$$

**证明。** 用后验（41.1）计算 $r$ 阶矩，积分为
$$
 \frac1{x!p_x}\int_0^\infty e^{-\lambda}\lambda^{x+r}G(d\lambda)
 =\frac{(x+r)!p_{x+r}}{x!p_x}.
$$
这便是（41.2），依次取 $r=1,2$ 和方差恒等式即得（41.3）。

这与[第三十一章](31_tweedie_identity_and_gaussian_bayes_risk.md)高斯观测中的边际分数恒等式角色相近；Poisson 的计数是离散的，所以使用相邻概率比而不是对连续密度求导。

**推论 41.3（后验均值随计数的单调性）。** 若 $P(\Lambda>0)>0$，则 $\delta(x)>0$，且
$$
 \delta(x+1)-\delta(x)=\frac{v(x)}{\delta(x)}\ge0 .
 \tag{41.4}
$$

**证明。** 比较（41.1）的相邻两个后验，归一化常数和（41.3）给
$$
 G_{x+1}(d\lambda)=\frac{\lambda}{\delta(x)}G_x(d\lambda).
$$
对正强度有正先验质量，故 $\delta(x)>0$（该质量经严格正的似然加权仍正）。于是 $\delta(x+1)=\mathbb E(\Lambda^2\mid X=x)/\delta(x)$，减去 $\delta(x)$ 正是方差除以后验均值。该证明也解释了单调性：新增一个计数使后验再按潜强度大小加权，故后验均值不能下降。若先验恒为零，仅 $x=0$ 有意义，此处后验均值和方差均为零，不使用除法式（41.4）。

**例题 41.4（两个可能的强度）。** 令 $\Lambda=1,3$ 各以概率一半出现。在计数为零时，后验权重与 $e^{-1},e^{-3}$ 成比例，故
$$
 \delta(0)=1+\frac{2}{1+e^2}.
$$
即使没有观测到事件，最优强度估计也不等于零；若计数为二，两个后验权重则与 $e^{-1},9e^{-3}$ 成比例，高强度的后验相对权重增为原来的九倍。直接使用计数作强度估计并没有利用先验异质性。

## 41.3 平方损失下的最优风险

以估计潜强度为目标，而非下一次计数本身。假设 $\mathbb E\Lambda^2<\infty$。对平方可积的估计函数 $a(X)$，定义先验平均风险 $R(a)=\mathbb E(a(X)-\Lambda)^2$。

**定理 41.5（条件平方投影与风险分解）。** 最优贝叶斯估计为 $\delta(X)$（观测几乎必然意义下唯一）。且
$$
 R(a)=\mathbb E v(X)+\mathbb E(a(X)-\delta(X))^2.
 \tag{41.5}
$$

**证明。** 写 $a(X)-\Lambda=(a(X)-\delta(X))+(\delta(X)-\Lambda)$。第一项对 $X$ 可测，第二项给 $X$ 的条件均值为零，故交叉期望消失。剩余第二项平方期望为 $\mathbb E v(X)$，得到（41.5）。风险有限使计算合法；条件均值平方可积由 Jensen 得到。非负的附加项恰在 $a(X)=\delta(X)$ 几乎必然时为零，故最优性以及唯一性成立。

**推论 41.6（直接计数估计的精确额外代价）。** 令 $a(X)=X$。则
$$
 \mathbb E(X-\Lambda)^2=\mathbb E\Lambda,\qquad
 \mathbb E\Lambda-\mathbb E v(X)
 =\mathbb E(X-\delta(X))^2 .
 \tag{41.6}
$$

**证明。** 给 $\Lambda$ 条件，$X$ 有均值及方差 $\Lambda$，所以条件平方误差恰为 $\Lambda$，取期望得到第一式。由于 $\mathbb E X^2=\mathbb E\Lambda+\mathbb E\Lambda^2<\infty$，可应用定理 41.5，移项得第二式。它表明贝叶斯收缩能节约多少平均风险，等于直接读数和最优后验均值的平方差。

**例题 41.7（Gamma 先验的显式风险）。** 先验 $\Lambda\sim\operatorname{Gamma}(a,b)$，其中 $a>0$ 是形状、$b>0$ 是速率（密度比例 $\lambda^{a-1}e^{-b\lambda}$）。乘 Poisson 似然可得后验 $\operatorname{Gamma}(a+x,b+1)$，故
$$
 \delta(x)=\frac{a+x}{b+1},\qquad v(x)=\frac{a+x}{(b+1)^2}.
$$
先验均值 $\mathbb E\Lambda=a/b$，因而 $\mathbb EX=a/b$，
$$
 R(\delta)=\frac{a+a/b}{(b+1)^2}=\frac{a}{b(b+1)}.
$$
直接计数估计风险为 $a/b$，比最优风险多 $a/(b+1)$。若 $a=2,b=1$，直接读数的平均风险为二，后验均值 $(2+x)/2$ 的平均风险为一；这些是先验平均风险，不是对每个固定强度都严格减少误差的保证。

## 41.4 相同潜强度的未来计数预测

设在相同 $\Lambda$ 下再做一次实验得到 $Y$，给定 $\Lambda$，$X,Y$ 独立同分布 Poisson$(\Lambda)$。这与重新从总体抽取另一份独立强度做实验不同。

**命题 41.8（预测均值、方差与损失区别）。** 对正概率 $X=x$，
$$
 \mathbb E(Y\mid X=x)=\delta(x),\qquad
 \operatorname{Var}(Y\mid X=x)=\delta(x)+v(x).
 \tag{41.7}
$$
当 $\mathbb E\Lambda^2<\infty$ 时，对未来计数预测的最小平方风险为 $\mathbb E\Lambda+\mathbb E v(X)$；对潜强度本身的最小风险仅为 $\mathbb E v(X)$。

**证明。** 给定 $X,\Lambda$，未来 $Y$ 的均值和方差均为 $\Lambda$，由迭代条件期望得到预测均值，再用条件全方差公式得到（41.7）。平方损失下最优预测为该条件均值，风险为条件方差的期望。在（41.7）取期望并用 $\mathbb E\delta(X)=\mathbb E\Lambda$，得到预测风险式；潜强度估计的风险由（41.5）给出。差额 $\mathbb E\Lambda$ 是未来计数实验本身新增的随机波动，即使已经知道真实强度也无法消去。

对于例题 41.7 的 Gamma 先验，$a=2,b=1$ 时首次观测后的强度最小平均风险为一，而再次计数的最小预测风险为三。相同预测均值并不代表这两种任务具有相同的不确定性。

## 41.5 小结：估计边际概率也能恢复后验均值

Poisson 后验矩的相邻边际比率具有精确的条件概率解释，适用于不要求有密度的先验。平方损失下的最优估计及其风险来自条件期望投影，而预测未来计数还需额外加入观测方差。实际问题若无法事先提供先验，可以尝试从独立计数数据估计边际概率表，但稀有计数使比率分母很小，需要考虑稳定化及误差保证，下一章将处理这一点。

## 习题

[查看本章题解](SOLUTIONS.md#第四十一章)

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 若 $\Lambda$ 恒等于 $\lambda_0>0$，利用 Poisson 边际概率比计算 $\delta(x),v(x)$，说明与已知强度情形一致。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 若 $\Lambda$ 以等概率为零或二，求 $\delta(0),v(0)$；当 $X>0$ 时后验均值与方差为何？

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 对 Gamma$(3,2)$ 先验（速率参数二），观察 $X=4$，求后验均值、方差、先验平均贝叶斯风险及对同强度未来计数的预测方差。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 仅根据三个正概率 $p_x,p_{x+1},p_{x+2}$，证明 $(x+2)p_xp_{x+2}\ge(x+1)p_{x+1}^2$。它和后验均值单调性怎样联系？

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 若真正的目标是另一个实验的独立新强度 $\Lambda'$ 及其计数 $Y'$, 它们与原实验独立同分布，说明观察 $X$ 后是否能改善 $\Lambda'$ 的平方风险，比较与命题 41.8 的区别。

</div>
