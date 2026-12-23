# 第十二章　把整段读数平滑以后，怎样分摊两种噪声

气温记录一夜之间上下跳了好几次，可能是实际温度在扰动，也可能是温度计读得不稳。先假定两种噪声的大小，再用平滑器重估温度，可以猜出哪些跳动更像前者；但直接把平滑曲线当作真温度，会把我们仍不确定的那部分变化漏掉。本章从平滑器提供的均值、方差和相邻相关出发，把两类残差的期望平方分开汇总，再检查按照这些数字更新噪声后，原始读数的似然确实没有变小。

## 12.1 E 步需要的不仅是各时刻的点估计

取固定已知且正定的初态协方差 $P_0$，初态均值已知。给定已知系数 $F_t,H_t$，模型是
$$
X_t=F_tX_{t-1}+W_t,\qquad Y_t=H_tX_t+V_t,\qquad 1\le t\le T.
$$
初态、各时刻 $W_t,V_t$ 彼此独立；噪声为中心高斯，$W_t$ 共用未知正定协方差 $Q$，$V_t$ 共用未知正定协方差 $R$。观察维数不随时刻变。令 $\theta=(Q,R)$；固定这一步使用的旧参数与全部读数 $y$ 后，记
$$
m_t=\mathbb E_\theta[X_t\mid y],\qquad
P_t^\mathrm{s}=\operatorname{Cov}_\theta(X_t\mid y),\qquad
C_t=\operatorname{Cov}_\theta(X_t,X_{t-1}\mid y).
$$
这些都是**平滑**量，不是只看前 $t$ 条读数的滤波量。均值与对角协方差可由[第三章](03_fixed_interval_gaussian_smoothing.md)求；相邻协方差可由同一回代或[第十一章](11_selected_covariances_and_marginal_likelihood.md)的选块逆公式求。

把完整状态轨迹中的两类残差记为 $r_t=X_t-F_tX_{t-1}$、$s_t=y_t-H_tX_t$。条件二阶矩展开为
$$
\begin{aligned}
\mathbb E_\theta[r_tr_t^\top\mid y]
&=(m_t-F_tm_{t-1})(m_t-F_tm_{t-1})^\top\\
&\quad+P_t^\mathrm{s}+ F_tP_{t-1}^\mathrm{s}F_t^\top
      - C_tF_t^\top - F_tC_t^\top,\\
\mathbb E_\theta[s_ts_t^\top\mid y]
&=(y_t-H_tm_t)(y_t-H_tm_t)^\top+H_tP_t^\mathrm{s}H_t^\top .
\end{aligned}
$$
这里的相邻协方差在状态残差里出现两次，符号都是负号；例如相邻轨迹共同向上偏并不意味着二者的差也会等量向上偏。只把平滑均值代入，得到的是每式第一项，并非完整的期望二阶矩。

## 12.2 M 步求的是平均二阶矩，而非标准差的平均

令 $S_Q,S_R$ 分别为上面两组条件二阶矩的时刻平均。对候选参数 $\widetilde\theta=(\widetilde Q,\widetilde R)$，固定后验仍用旧参数 $\theta$。完整对数密度的条件期望 $\mathcal Q(\widetilde\theta\mid\theta)$，去掉不依赖候选量的项，是
$$
-\frac T2\left[\log\det\widetilde Q+\operatorname{tr}(\widetilde Q^{-1}S_Q)
+\log\det\widetilde R+\operatorname{tr}(\widetilde R^{-1}S_R)\right].
$$

**命题 12.1（共享协方差更新）。** 若 $S_Q,S_R$ 正定，在所有正定的 $Q,R$ 中，这一步的唯一极大值为 $Q^\mathrm{new}=S_Q,\ R^\mathrm{new}=S_R$。

**证明。** 对两部分分别求解。给定正定的 $S$，写候选 $A=S^{1/2}BS^{1/2}$。要最小化的 $\log\det A+\operatorname{tr}(A^{-1}S)$，除了常数 $\log\det S$，等于 $\sum_j(\log b_j+1/b_j)$，其中 $b_j>0$ 为 $B$ 的特征值。标量导数为 $(b_j-1)/b_j^2$，每项唯一最低点在 $b_j=1$，故 $A=S$。 $\square$

在上述模型里，轨迹后验协方差正定，因为初态、转移与观测的联合高斯密度具有正定的状态二次项。每个状态残差算子含对 $X_t$ 的单位系数，行满秩，所以它的条件协方差正定，$S_Q$ 也正定。观测残差未必有这个性质：若某条读数的 $H_t$ 行满秩，该条的 $H_tP_t^\mathrm{s}H_t^\top$ 已正定，因而 $S_R$ 正定；若所有读数在同一方向都为零且对应的 $H_t$ 也无法产生变化，则那一方向的统计量可能为零。$S_R$ 奇异时，沿零特征方向缩小候选协方差会让 $\log\det\widetilde R$ 趋向负无穷，而不增加迹项；在开正定域内没有这个无约束 M 步的有限最大值。若模型规定方差下限或只允许对角协方差，要在相应限制内重新做这一步。

## 12.3 为什么读数似然不会下降

**定理 12.2（精确 EM 的单调性）。** 在两组正定候选参数下，记 $l(\theta)=\log p_\theta(y)$，后验密度记为 $q_\theta(x)=p_\theta(x\mid y)$。则
$$
l(\widetilde\theta)-l(\theta)
=\mathcal Q(\widetilde\theta\mid\theta)-\mathcal Q(\theta\mid\theta)
 + D_{\mathrm{KL}}(q_\theta\|q_{\widetilde\theta}).
$$
因此只要条件期望目标不下降，观测似然便不下降。

**证明。** $p_{\widetilde\theta}(x,y)=p_{\widetilde\theta}(y)q_{\widetilde\theta}(x)$。对候选与旧联合对数密度作差，并对旧后验积分，得到
$$
\mathcal Q(\widetilde\theta\mid\theta)-\mathcal Q(\theta\mid\theta)
=l(\widetilde\theta)-l(\theta)+\mathbb E_{q_\theta}\log(q_{\widetilde\theta}/q_\theta).
$$
最后一项是所述 KL 的相反数；移项即得。各后验都是非退化高斯，所用积分均有限。 $\square$

以上是一个可以核对的验收方式：用新参数重新做前向滤波，以[第十一章](11_selected_covariances_and_marginal_likelihood.md)的创新乘积复算观测对数似然。单调性只保证这一目标不下降，不保证参数收敛到唯一或全局最大点；噪声能不能由读数区分，还需要另外判断。线性状态空间模型中用平滑量进行 EM 的经典研究见 [Shumway 与 Stoffer 的原论文](https://doi.org/10.1111/j.1467-9892.1982.tb00349.x)。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 标量单步模型，$X_0$ 均值零、方差一，$F_1=H_1=1$，旧 $Q=R=1$，观察 $y_1=2$。先求 $(X_0,X_1)$ 的平滑均值与协方差，再给 $Q,R$ 的一次 EM 更新，并直接核对观测似然的变化方向。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 某个标量状态残差有 $F_t=2$，平滑的相邻均值是 $m_{t-1}=1,m_t=3$，方差是 $P_{t-1}^\mathrm{s}=1,P_t^\mathrm{s}=5$，交叉协方差为 $C_t=2$。算残差二阶矩；如果只忘了交叉项，会得到多少？

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 若过程残差的平均二阶矩为 $\begin{pmatrix}3&1\\1&2\end{pmatrix}$，分别求全正定过程协方差与只允许正对角元素的过程协方差的 M 步最优值。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 只有一条标量读数，$H_1=0,y_1=0$。求 $S_R$，说明为何没有严格正方差域内的 M 步最优值；若预先指定 $R\ge r>0$，求受限解。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 若某次候选与旧参数的条件期望目标值相同，而两份对应的一维状态后验分别为 $N(0,1)$ 与 $N(1,1)$，求观测对数似然改变量。若条件期望目标下降，能否仅凭这点断言观测似然下降？

</div>
