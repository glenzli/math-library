# 第四十四章　弱工具为什么会给出柯西尾，又为什么区间会无界

在很大的样本里，结果的平均波动可以很小，但若工具对处理的主导效应也小到同一量级，比率估计仍像用一份噪声除以另一份噪声。与其事后删去离谱的估计，不如先算清这个比率在弱工具模型下是什么。本章给出一个精确高斯例子，再回到上一章的检验反演，量化“区间无界”何时反倒是正常表现。

## 44.1　让第一阶段与随机误差留在同一个尺度

取无额外控制的一维工具 $z\in\mathbb R^n$，固定且满足 $z^{\mathsf T}z=n$，模型为
$$
D_i=\pi_n z_i+v_i,\qquad Y_i=\beta D_i+\varepsilon_i .
$$
各对 $(v_i,\varepsilon_i)$ 独立同分布、中心化联合高斯，方差为 $\sigma_v^2,\sigma_\varepsilon^2>0$，相关系数 $\rho\in(-1,1)$。单工具比率估计是 $\widehat\beta=z^{\mathsf T}Y/(z^{\mathsf T}D)$。将它与真值作差，
$$
\widehat\beta-\beta=\frac{E_n}{\sqrt n\,\pi_n+V_n},\qquad
E_n=\frac{z^{\mathsf T}\varepsilon}{\sqrt n},\quad
V_n=\frac{z^{\mathsf T}v}{\sqrt n}.
\tag{44.1}
$$
由于工具归一化，$(V_n,E_n)$ 的联合律正好等于单对 $(v_i,\varepsilon_i)$ 的联合律。若固定 $\pi_n=\pi\ne0$，则 $\sqrt n(\widehat\beta-\beta)$ 依分布趋于 $N(0,\sigma_\varepsilon^2/\pi^2)$。但若令 $\pi_n=c/\sqrt n$，(44.1) 的误差分布在所有 $n$ 下相同，始终是 $E/(c+V)$，不会因多取样而自动集中到零。

## 44.2　分母经过零附近，矩就可能消失

**命题 44.1（精确弱工具下的比率尾部）。** 在上述 $\pi_n=c/\sqrt n$ 的情形，只要两误差的联合协方差正定，$\mathbb E|\widehat\beta-\beta|$ 就是无穷。若 $c=0$，$\widehat\beta$ 恰好为柯西律，其位置与尺度分别是
$$
\beta+\rho\frac{\sigma_\varepsilon}{\sigma_v},\qquad
\frac{\sigma_\varepsilon}{\sigma_v}\sqrt{1-\rho^2}.
$$

**证明。** 条件于 $V=v$，$E$ 为均值 $\rho\sigma_\varepsilon v/\sigma_v$、方差 $\sigma_\varepsilon^2(1-\rho^2)$ 的正态。固定方差时，零均值给最小的期望绝对值（绝对值期望关于均值是偶凸函数），所以 $\mathbb E(|E|\mid V=v)$ 有与 $v$ 无关的正下界。由于 $V$ 的密度在 $-c$ 附近严格为正，积分 $\mathbb E(1/|c+V|)$ 发散；条件积分即给无穷的绝对一阶矩。若 $c=0$，设 $W,G$ 独立标准正态，写 $V=\sigma_v W$、$E=\sigma_\varepsilon(\rho W+\sqrt{1-\rho^2}G)$。比率 $G/W$ 的密度是 $1/[\pi(1+x^2)]$，可由 $(W,G)$ 的圆对称性和角度的正切得到，代入即得精确位置与尺度。∎

这不是说所有实现都出现极端大值，而是小分母的低概率事件足以支配矩。若再用常规正态标准误去概括这个比率，那不是仅仅少加一个高阶误差项，而是拟合了不同性质的尾部分布。

## 44.3　有限的置信集合要有足够强的第一阶段

回到上一章的一般投影记号。将 (43.2) 展开，二次项系数为
$$
A=m\|P D\|^2-cq\|M D\|^2 .
$$
此处 $c$ 专指 AR 使用的 F 临界值，不是前两节的局部强度参数。在 $\|MD\|>0$ 时，$A>0$ 恰等价于第一阶段统计量 $(\|PD\|^2/q)/(\|MD\|^2/m)>c$。$A>0$ 时置信集合有界（可能为空）；$A<0$ 时一定包含足够远的两端、因而无界。边界 $A=0$ 需另看线性项，不能只比较已有点估计与区间中点。这里的第一阶段比较只是解释几何形状，不是先筛选再保证覆盖的步骤。

在第 44.1 节的单工具模型里，用 $a$ 表示局部强度，即 $\pi_n=a/\sqrt n$。这时 $\|PD\|^2=(a+V_n)^2$，而 $\|MD\|^2/(n-1)$ 依概率趋于 $\sigma_v^2$（它是正交残差中的独立同方差高斯平方和除以自由度）。所以第一阶段统计量趋于 $(a/\sigma_v+G)^2$，$G$ 标准正态。对应的 F 临界值趋于 $\chi^2_1$ 的 $1-\alpha$ 分位数 $c_\infty$，故有界概率趋于
$$
\mathbb P\!\left(|a/\sigma_v+G|>\sqrt{c_\infty}\right).
$$
等号的概率在这个模型中为零。特别地，在 $a=0$ 时，第一阶段统计量在每个 $n>1$ 已精确服从 $F_{1,n-1}$，所以有界概率就是 $\alpha$，无界概率就是 $1-\alpha$。同时 AR 在真 $\beta$ 上的覆盖依然是 $1-\alpha$。当数据对系数连方向和有限范围都未必约束住时，保留这些无界候选，比只报一个漂亮的狭窄区间更忠实于试验。

## 习题

<div data-mb-exercise="ch44-ex01">

零第一阶段时，取 $\sigma_v=2,\sigma_\varepsilon=1,\rho=3/5$。求 $\widehat\beta$ 的柯西位置和尺度。若 $\beta=0$，分布的位置是否也是零？

</div>

<div data-mb-exercise="ch44-ex02">

当 $\rho=0$、$c\ne0$ 时，直接用独立性说明为什么比率误差仍没有有限绝对一阶矩。它是否一定是标准柯西分布？

</div>

<div data-mb-exercise="ch44-ex03">

若第一阶段固定 $\pi=2$，且 $\sigma_\varepsilon=3$，求 $\sqrt n(\widehat\beta-\beta)$ 的渐近方差。指出是哪一个收敛使这次可用 Slutsky。

</div>

<div data-mb-exercise="ch44-ex04">

在单工具无第一阶段的精确高斯模型中，若 $\alpha=0.05$，求 AR 集合有界与无界的概率。是否应把无界的结果剔除，再宣称剩余区间仍然有无条件 95% 覆盖？

</div>

<div data-mb-exercise="ch44-ex05">

分别判断如下两条结论：第一阶段 F 没超过 AR 临界值时，任何 $b$ 都不会被拒绝；AR 集合为空时，共同效应一定不存在。用本章或上一章的计算解释。

</div>
