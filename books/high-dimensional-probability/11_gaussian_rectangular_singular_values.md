# 第十一章　一张高斯矩阵把所有方向拉长或缩短多少

把随机矩阵当成一把量尺，测任一个固定方向并不难，难的是同时测全部方向。找最长伸缩只需要在两个球面上都选最有利的方向；找最短伸缩却要先固定一个输入方向，再问该方向的全部输出读数中什么是最大的。把这两个选择的顺序倒过来，得到的已经是另一个量。本章从高斯比较里的协方差差值出发，分别控制最强与最弱的伸缩，并用它判断一张由高斯样本得到的协方差表是否接近单位阵。

## 11.1 两层逼近，分清先选最小还是最大

设 $X_{ij},Y_{ij}$ 分别是两个有限的中心化高斯阵列（不必各自坐标独立）。记协方差差为 $D_{ij,i'j'}=K_X(ij,i'j')-K_Y(ij,i'j')$。

**引理 11.1（一个高斯极小极大比较）。** 若同行的全部协方差差为零，即 $D_{ij,ij'}=0$，而异行的差 $D_{ij,i'j'}\ge0$，则
$$
\mathbb E\min_i\max_j X_{ij}\ \ge\ \mathbb E\min_i\max_j Y_{ij}.
\tag{11.1}
$$

**证明。** 取 $\alpha,\beta>0$，令内部函数 $L_i(z)=\beta^{-1}\log\sum_j e^{\beta z_{ij}}$，外部函数 $\Phi(z)=-\alpha^{-1}\log\sum_i e^{-\alpha L_i(z)}$。记行权重 $p_i=e^{-\alpha L_i}/\sum_{i'}e^{-\alpha L_{i'}}$，记行内权重 $q_{ij}=e^{\beta z_{ij}}/\sum_{j'}e^{\beta z_{ij'}}$。则 $\partial_{ij}\Phi=p_iq_{ij}$。对不同的两行，二阶混合偏导为
$$
\frac{\partial^2\Phi}{\partial z_{ij}\partial z_{i'j'}}
=\alpha p_i p_{i'}q_{ij}q_{i'j'}\ge0 \quad (i\ne i').
$$
一、二阶全部偏导对固定 $\alpha,\beta$ 有界，因为由概率权重及其有界乘积组成。现在使用[高斯插值微分](08_gaussian_interpolation_and_comparison.md)从 $Y$ 向 $X$ 移动：同行项的协方差差为零，异行项两因子皆非负，所以 $\mathbb E\Phi(X)\ge\mathbb E\Phi(Y)$。若阵列有 $I$ 行、$J$ 列，$\Phi$ 与 $\min_i\max_j z_{ij}$ 的误差绝对值至多 $(\log I)/\alpha+(\log J)/\beta$；分别令两个参数趋于无穷即得结论。 $\square$

这只用到了在异行方向上的二阶导数符号。对最大值直接做一次平滑会产生另一种导数符号，得出的比较方向与式（11.1）相反。这正是两种极值不能直接套同一条比较法的原因。

## 11.2 与两个互相独立的高斯球半径比较

令 $G$ 是 $m\times d$ 的独立标准高斯矩阵，$m,d\ge1$。记 $s_+(G)=\sup_{\|v\|=1}\|Gv\|$、$s_-(G)=\inf_{\|v\|=1}\|Gv\|$。如此定义的 $s_-$ 在 $m<d$ 时为零，包括了零空间方向。记 $g_j\sim N(0,I_j)$。

**定理 11.2（长、短伸缩的期望和尾界）。**
$$
\mathbb E s_+(G)\le\mathbb E\|g_m\|+\mathbb E\|g_d\|,
\qquad
\mathbb E s_-(G)\ge\mathbb E\|g_m\|-\mathbb E\|g_d\|.
\tag{11.2}
$$
因此对 $t>0$，以至少 $1-2e^{-t^2/2}$ 的概率同时有
$$
s_+(G)\le\sqrt m+\sqrt d+t,\qquad
s_-(G)\ge(\sqrt{m-1}-\sqrt d-t)_+.
\tag{11.3}
$$

**证明。** 先取输入单位球面与输出单位球面上的有限点集，输入 $v$ 作行、输出 $u$ 作列。引入独立标准标量 $\gamma$ 及独立向量 $g_m,g_d$，比较
$$
X_{v,u}=u^{\mathsf T}Gv+\gamma,\qquad
Y_{v,u}=g_m^{\mathsf T}u+g_d^{\mathsf T}v.
$$
记 $a=v^{\mathsf T}v'$、$b=u^{\mathsf T}u'$。则 $K_X=1+ab$、$K_Y=a+b$，二者之差 $(1-a)(1-b)\ge0$，同行时 $a=1$ 恰为零。两阵的单点方差都是 $2$。引理 11.1 给先取列最大再取行最小的比较；对整个阵列的最大值，因 $X$ 的两点增量方差不超过 $Y$ 的两点增量方差，改用第八章 Sudakov–Fernique 比较，得到 $X$ 的最大值期望不超过 $Y$ 的。$\gamma$ 只是把 $X$ 的所有元素一齐平移，取两个极值后在期望中消失。

让有限网在两个球面上都变密。由紧致性和双线性函数的连续性，离散极值趋向连续极值；例如改变 $u$ 或 $v$ 各至多 $\delta$，$u^{\mathsf T}Gv$ 的变化至多 $2\|G\|_{\mathrm F}\delta$，所以把球面同时换成网是一致逼近。相关的绝对值也被可积变量 $\|G\|_{\mathrm F}+|\gamma|$ 或 $\|g_m\|+\|g_d\|$ 支配。连续球面上，$Y$ 的两个极值分别为 $\|g_m\|+\|g_d\|$、$\|g_m\|-\|g_d\|$，而 $X$ 对应 $s_+(G)+\gamma$、$s_-(G)+\gamma$，因此得到式（11.2）。

Jensen 不等式给 $\mathbb E\|g_j\|\le\sqrt j$。另一方面，应用[高斯 Poincaré 不等式](07_gaussian_lipschitz_concentration.md)于 $g\mapsto\sqrt{\|g\|^2+\epsilon^2}$，其梯度范数不超过 $1$，令 $\epsilon\downarrow0$ 得 $\operatorname{Var}(\|g_j\|)\le1$，故 $\mathbb E\|g_j\|\ge\sqrt{j-1}$。最后，两个伸缩量都是矩阵条目向量的 $1$-Lipschitz 函数：对每个单位向量 $v$，$|\|Gv\|-\|G'v\||\le\|G-G'\|_{\mathrm F}$，取上、下确界都保持该差界。对 $s_+$ 上尾及 $s_-$ 下尾使用第七章的高斯集中，再加总失败概率，即为式（11.3）。 $\square$

这种把两层极值留在同一个比较里的办法，是 [Gordon 的高斯比较](https://doi.org/10.1007/BF02759761)的一种特例。定理给的是一张矩阵同时约束全部方向的概率，不是分别对每个方向给界之后假定它们彼此独立。

## 11.3 样本协方差的最大偏差

将 $G$ 的 $m$ 行当作独立的 $d$ 维标准高斯样本，以已知均值 $0$ 构造 $\widehat\Sigma=G^{\mathsf T}G/m$。取
$$
\delta=\frac{\sqrt d+1+t}{\sqrt m}.
$$
由 $\sqrt m-\sqrt{m-1}\le1$，式（11.3）使 $\widehat\Sigma$ 的最大特征值不超 $(1+\delta)^2$，最小特征值不小于 $(1-\delta)_+^2$。因此在同一事件上
$$
\|\widehat\Sigma-I_d\|_{\mathrm{op}}\le 2\delta+\delta^2.
\tag{11.4}
$$
当 $\delta<1$，最小特征值偏差至多 $2\delta-\delta^2$；当 $\delta\ge1$，这一侧至多为 $1$，仍不大于式（11.4）的右边。该界使用已知零均值下的二阶矩，不是直接给减去样本均值的协方差同一个自由度结论。

## 习题

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 对式（11.2）的两个阵列，直接从 $G$ 的条目独立性算 $K_X( vu,v'u')$。用 $a,b$ 写出 $Y$ 与 $X$ 的两点增量方差差，并说明同行为何与引理 11.1 的约定契合。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 取 $m=1,d=2$。求 $s_-$ 的精确值与 $\mathbb E s_+$，再比较式（11.2）的两个期望界。这里不能把较少的那组非零奇异值误当成所有输入方向的最小伸缩。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 给定 $d\ge1$、目标误差 $\varepsilon>0$ 和失败概率 $0<\alpha<1$。从式（11.4）解出一个足以保证 $\Pr(\|\widehat\Sigma-I_d\|_{\mathrm{op}}>\varepsilon)\le\alpha$ 的显式样本数。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** $m=d$ 时，证明 $G$ 几乎必然可逆。为什么式（11.3）的下界仍可以只是零？“几乎必然非零”与“给定置信水平离零有固定距离”应如何区分？

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 设 $\Sigma$ 是 $d\times d$ 的半正定矩阵，$A=\Sigma^{1/2}$，$M=\|A\|_{\mathrm{op}}$。比较 $u^{\mathsf T}GAv$ 与 $M g_m^{\mathsf T}u+g_d^{\mathsf T}Av$ 的增量方差，证明
$$
\mathbb E\|GA\|_{\mathrm{op}}\le M\sqrt m+\sqrt{\operatorname{tr}\Sigma}.
$$
再用集中不等式得到相应上尾，说明能否仅靠这个上尾推出最小伸缩的正下界。

</div>
