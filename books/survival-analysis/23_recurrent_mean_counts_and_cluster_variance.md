# 第二十三章　重复故障不能去重：累计均值与设备内方差

两台设备都在第一周报过一次故障，但第一台随后又坏了三次，第二台整年不再出问题。若只登记「有没有坏过」，两台给出同样的记录；若目标是准备维修工时，这两个记录显然不同。还有一个陷阱：一台容易损坏的设备可能多次报修，不能把它的几次维修当成来自几台独立设备。本章按仍在观察的设备数累计事件，既保留重复次数，也在最后按设备重新把波动合并起来。

## 23.1　估的是每台设备平均发生几次

设 $N_i(t)$ 是第 $i$ 台设备从零到 $t$ 的事件计数，观察到 $C_i$ 为止。设备之间独立同分布；每台设备有一个独立抽取的非负随机倍数 $Z_i$，$\mathbb E Z_i=1$、$\operatorname{Var}(Z_i)=v<\infty$。给定 $Z_i$ 时，$N_i$ 是强度为 $Z_i\lambda(u)$ 的非齐次 Poisson 过程，$\lambda\ge0$ 在固定观察窗 $[0,\tau]$ 上可积。$C_i$ 独立于该设备的 $(Z_i,N_i)$，且分布对所有设备相同。先定义
$$
Y_i(u)=\mathbf1_{\{C_i\ge u\}},\qquad
N_i^{\mathrm{obs}}(t)=\int_0^tY_i(u)\,dN_i(u),\qquad
g(u)=\mathbb P(C_i\ge u).
$$
本章假定 $g(\tau)>0$，即最迟时刻仍有正比例的设备可观察。因为条件强度对时间绝对连续且删失独立，不会正好在删失时刻发生事件；此处端点取法不影响积分。事件后设备并不退出风险集，这和[首次事件的 Nelson–Aalen 公式](02_nelson_aalen.md)使用的风险集不同。目标是 $\Lambda(t)=\int_0^t\lambda(u)\,du=\mathbb E N_i(t)$，它不是「至少一次」的概率，可以大于一。

**命题 23.1（分风险数的累计次数）。** 记 $K_n(u)=\sum_{i=1}^nY_i(u)$，定义
$$
\widehat\Lambda_n(t)=\int_0^t
 \frac{\mathbf1_{\{K_n(u)>0\}}}{K_n(u)}\sum_{i=1}^n dN_i^{\mathrm{obs}}(u),
\tag{23.1}
$$
分母为零处的比值定义为零。条件于全部删失时间，
$$
\mathbb E[\widehat\Lambda_n(t)\mid C_1,\ldots,C_n]
=\int_0^t\mathbf1_{\{K_n(u)>0\}}\lambda(u)\,du .
\tag{23.2}
$$
因此若至少一台被观察到 $t$，给定这些删失时间后估计在 $t$ 点无偏。一般的无条件偏差为 $-\int_0^t(1-g(u))^n\lambda(u)\,du$，仅来自所有设备都已退出的区间。

**证明。** 条件于删失时间，每台观察计数的期望增量为 $Y_i(u)\lambda(u)\,du$，因为它的 $Z_i$ 仍有均值一；相加就是 $K_n(u)\lambda(u)\,du$。风险数正的地方可约掉，没设备时算法确实加零，故得 (23.2)。对条件均值积分，风险数为零的概率由独立性是 $(1-g(u))^n$，得到无条件偏差。这个论证不是拿两个随机量的期望相除；先固定删失以后，分母是已知的时间函数。

## 23.2　同一设备的涨落要放在同一项里

**定理 23.2（设备级线性化与协方差）。** 在前述模型中，定义每台设备的中心化贡献
$$
\psi_i(t)=\int_0^t
   \frac{dN_i^{\mathrm{obs}}(u)-Y_i(u)\lambda(u)\,du}{g(u)} .
\tag{23.3}
$$
在任意有限个观察时点，$\sqrt n(\widehat\Lambda_n-\Lambda)$ 收敛到中心高斯向量，协方差核为
$$
V(s,t)=\int_0^{s\wedge t}\frac{\lambda(u)}{g(u)}\,du
+v\int_0^s\int_0^t
   \frac{\lambda(u)\lambda(w)}{g(u\wedge w)}\,dw\,du .
\tag{23.4}
$$
特别地，无删失时 $V(t,t)=\Lambda(t)+v\Lambda(t)^2$。第二项不应被当成额外的独立小事件方差逐次丢掉。

**证明。** 记 $\bar Y_n=K_n/n$。经验分布函数的一致收敛给 $\|\bar Y_n-g\|_\infty\to0$；这里取的是大于等于，乃同一个经验分布的左极限，也保留一致界。以概率趋于一有 $\bar Y_n(\tau)\ge g(\tau)/2$。在这个事件上，对每个 $t$，用 (23.1) 减去 $\Lambda(t)$ 可把差写成 (23.3) 的样本平均，只是分母 $g$ 换成了 $\bar Y_n$。证明这次换分母的净影响为 $o_p(n^{-1/2})$：给定全部 $C$，令 $a_n(u)=\bar Y_n(u)^{-1}-g(u)^{-1}$，它是已知的有界函数，且其上确界依概率趋零。把各设备的中心计数分成
$$
dN_i^{\mathrm{obs}}(u)-Y_i(u)\lambda(u)\,du
=Y_i(u)\,dM_i(u)+(Z_i-1)Y_i(u)\lambda(u)\,du,
$$
其中 $M_i(u)=N_i(u)-Z_i\Lambda(u)$，给定 $Z_i$ 后为补偿 Poisson 鞅。条件于 $C$，平均的第一项用 Poisson 等距给方差上界 $n^{-1}\Lambda(t)\|a_n\|_\infty^2$；第二项因设备倍数独立、方差 $v$，有方差上界 $n^{-1}v\Lambda(t)^2\|a_n\|_\infty^2$。交叉项为零，因为给定 $C,Z$ 后鞅积分均值为零。条件 Chebyshev 不等式及好事件概率趋于一，得出所需余项。接下来对独立同分布且二阶矩有限的设备贡献应用有限维中心极限定理。

同样分解单设备的 $\psi_i$。Poisson 项的协方差，由重叠积分区间得
$\int_0^{s\wedge t}\mathbb E[Z_iY_i(u)]\lambda(u)/g(u)^2\,du=\int_0^{s\wedge t}\lambda(u)/g(u)\,du$。倍数项的协方差是 $v$ 乘两个暴露积分的乘积期望；由于同一删失时间同时决定两次暴露，
$$
\frac{\mathbb E[Y_i(u)Y_i(w)]}{g(u)g(w)}
=\frac{g(u\vee w)}{g(u)g(w)}
=\frac{1}{g(u\wedge w)}.
$$
两个交叉协方差还是零，合起来即为 (23.4)。这也说明，即使事件均值仍可按 Poisson 的算法计算，正确的误差条可能明显更宽。

## 23.3　用设备的整段残差估标准误

**命题 23.3（可计算的设备级方差）。** 在 $\bar Y_n(\tau)>0$ 时，用
$$
\widehat\psi_i(t)=
\int_0^t\frac{dN_i^{\mathrm{obs}}(u)-Y_i(u)\,d\widehat\Lambda_n(u)}{\bar Y_n(u)},\qquad
\widehat V_n(s,t)=\frac1n\sum_i\widehat\psi_i(s)\widehat\psi_i(t)
\tag{23.5}
$$
给出对 (23.4) 的相合估计。因而 $\widehat\Lambda_n(t)$ 的设备级标准误可取 $\sqrt{\widehat V_n(t,t)/n}$。

**证明。** 在风险比例有正下界的好事件上，先有 $\sup_t|\widehat\Lambda_n(t)-\Lambda(t)|=o_p(1)$。沿用上节分解，保留分母 $\bar Y_n$：条件于全部 $C$，补偿 Poisson 平均的终点二阶矩是 $O(n^{-1})$，Doob 不等式给同阶的最大平方界；倍数项的最大绝对值不超过时变随机漂移的绝对值积分，条件 Cauchy–Schwarz 和各时点的 $O(n^{-1})$ 方差亦给最大平方界 $O(n^{-1})$。这也给了足够的均匀控制。

在 $\widehat\psi_i(t)-\psi_i(t)$ 中，单改倒数所造成的误差至多是 $\|\bar Y_n^{-1}-g^{-1}\|_\infty(N_i^{\mathrm{obs}}(\tau)+\Lambda(\tau))$。这些计数有共同的有限二阶矩，故这项的平均平方趋于零。再改积分中的 $\Lambda$，用到的权重 $Y_i/\bar Y_n$ 在 $C_i$ 之前有界且非降，之后为零，故总变差也一致有界；Stieltjes 分部积分把其误差控制为常数乘 $\sup_t|\widehat\Lambda_n-\Lambda|$。权重的可能跳点是删失时刻，故与积分器的计数跳点几乎必然不相同。两项合起来 $\frac1n\sum_i|\widehat\psi_i(t)-\psi_i(t)|^2\to0$ 依概率。对样本交叉乘积用 Cauchy–Schwarz，再对 $\psi_i(s)\psi_i(t)$ 用大数律，即得结论。数据中的许多行来自同一设备；(23.5) 先把它们相加再平方，这一步正是保留它们的相关性。

## 习题

[查看本章题解](SOLUTIONS.md#第二十三章)

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 四台设备的删失时间固定为 $1,2,2,3$，每台强度恒为一、无随机倍数。给定这些时间，求 $\widehat\Lambda_4(3)$ 的条件均值和条件方差。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 观察到时刻 $2$，基准强度为一。半数概率在时刻 $1$ 退出，否则观察到时刻 $2$；设 $v=1/2$。算出 $V(2,2)$ 的两项。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 无删失，$\Lambda(t)=3,\ v=2/3$。若把所有故障当成独立 Poisson 贡献，得到的标准误是正确结果的多少倍？给出正确的大样本标准误。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 两台设备独立，各自等概率在时刻 $1$ 或 $3$ 退出，$\lambda=1$。用 (23.2) 求 $\mathbb E\widehat\Lambda_2(3)$，解释偏差从哪里来。

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 无删失，$\lambda=2,\ v=1/4$。求 $V(1,3)$ 与同一设备在 $[0,1]$ 与 $(1,3]$ 内计数的协方差。指出两者差异来自哪一项。

</div>

## 继续阅读

Jerald F. Lawless 与 Christian Nadeau，[Some Simple Robust Methods for the Analysis of Recurrent Events](https://doi.org/10.1080/00401706.1995.10484300)，1995，强调用均值模型估计重复事件的累计次数，并按设备处理方差。[下一章](24_gamma_frailty_posterior_and_conditional_event_times.md)将给出一种可精确计算历史强度的共享随机倍数模型。
