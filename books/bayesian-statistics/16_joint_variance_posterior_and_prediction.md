# 第十六章　组内组间方差一起未知时，怎样更新并预测下一组

上一章把同一台仪器的重复误差与不同仪器之间的水平差分开。现在要为一台以前没有测过的仪器做预测，不能只把两笔方差各填一个估计值；训练数据没有说明的那部分分配，会在预测区间里留下痕迹。本章先保留各组真水平，给出四个容易抽样的条件后验，再把水平全部积分掉，检查哪些信息真正进入两种方差的联合后验。最后用下一组的多次读数解释为什么同样的总方差，不一定给出同样的平均读数预测。

## 16.1 四个条件更新各用哪一份信息

沿用[上一章](15_within_and_between_group_variance.md)的模型，设 $M\sim N(m_0,V_0)$、$U\sim\operatorname{IG}(a_u,b_u)$、$T\sim\operatorname{IG}(a_t,b_t)$ 相互独立，其中 $m_0\in\mathbb R$，$V_0,a_u,b_u,a_t,b_t>0$。逆 Gamma 沿用[第四章](04_unknown_normal_variance_and_student_prediction.md)的约定：密度正比于 $v^{-a-1}e^{-b/v}$。这种先验便于写条件抽样，但不是「没有先验信息」的代名词。

**命题 16.1（联合未知方差的条件后验）。** 保留全部潜在水平 $\Theta_j$，给定其余参数及数据，
$$
\begin{aligned}
\Theta_j\mid- &\sim N\!\left(v_j^\theta\left(\frac{n_jz_j}{u}+\frac{\mu}{t}\right),\,v_j^\theta\right),
 & v_j^\theta&=\left(n_j/u+1/t\right)^{-1},\\
M\mid- &\sim N\!\left(v^M\left(\frac{m_0}{V_0}+\frac{\sum_j\theta_j}{t}\right),\,v^M\right),
 & v^M&=\left(1/V_0+J/t\right)^{-1},\\
U\mid- &\sim\operatorname{IG}\!\left(a_u+\frac N2,\ b_u+\frac12\sum_{j,i}(y_{ji}-\theta_j)^2\right),\\
T\mid- &\sim\operatorname{IG}\!\left(a_t+\frac J2,\ b_t+\frac12\sum_j(\theta_j-\mu)^2\right).
\end{aligned}
$$

**证明。** 对给定组水平的第一式，将该组均值的正态似然精度 $n_j/u$ 与层级先验精度 $1/t$ 相加；二次配方给均值。第二式用同样的配方，但观测的是 $J$ 个组水平，其共同精度贡献为 $J/t$。第三式中，与 $u$ 相关的正态因子贡献 $u^{-N/2}\exp[-\sum_{j,i}(y_{ji}-\theta_j)^2/(2u)]$；第四式则是 $J$ 个组水平的贡献 $t^{-J/2}\exp[-\sum_j(\theta_j-\mu)^2/(2t)]$。两项与相应的逆 Gamma 先验相乘，得所列结果。 $\square$

逐块依次抽样是[第九章](09_gibbs_sampling_hierarchical_gaussian.md)那类 Gibbs 更新，其条件核保持同一个联合后验，不表示有限几步就等于独立后验抽样。观测模型若给某种方差分配的信息很少，模拟输出仍会受到先验影响。方差先验如何改变层级推断，可参阅 [Gelman 的原论文](https://sites.stat.columbia.edu/gelman/bayescomputation/Gelman2006.pdf)。

## 16.2 积掉所有水平，检查方差方向上哪些可能性被数据排除

条件于 $(u,t)$，组均值 $z_j$ 对 $M$ 的观测方差为 $v_j=t+u/n_j$，组内离差只给 $u$ 的似然项。用组均值更新 $M$，得到
$$
V_p=\left(1/V_0+\sum_j1/v_j\right)^{-1},\qquad
m_p=V_p\left(m_0/V_0+\sum_jz_j/v_j\right).
$$
写 $C=m_0^2/V_0+\sum_jz_j^2/v_j-m_p^2/V_p$。将关于 $M$ 的平方项配方，积分中的中心部分贡献 $\sqrt{2\pi V_p}$，与先验归一常数相乘给 $\sqrt{V_p/V_0}$。故联合方差后验在正象限上的密度正比于
$$
\pi_U(u)\pi_T(t)\,
u^{-(N-J)/2}e^{-S_W/(2u)}
\left(\prod_jv_j^{-1/2}\right)
\sqrt{V_p/V_0}\,e^{-C/2}.
$$
这给出一个与 Gibbs 不同的数值核对方法：直接在二维 $(u,t)$ 上比较后验密度。后验归一因子确实正且有限，因为积分前的读数似然至多为常数乘 $u^{-N/2}$，而正率逆 Gamma 先验有有限的这一个负矩。

**命题 16.2（单条组记录时的方差分配）。** 若每组 $n_j=1$，令 $\Lambda=U+T$、$\rho=U/(U+T)$。则给定 $\Lambda$ 后，数据不再更新 $\rho$ 的条件分布。

**证明。** 此时 $S_W=N-J=0$，且所有 $v_j=u+t$，故上式除先验外只依赖 $\Lambda$。变量替换 $u=\rho\Lambda,\ t=(1-\rho)\Lambda$ 的 Jacobian 为 $\Lambda$，给定 $\Lambda$ 时它不依赖 $\rho$，而似然也不依赖 $\rho$。因此该比例的后验条件密度等于先验条件密度。 $\square$

即使这条命题成立，$\rho$ 的**边缘**后验也可能改变：数据改变了 $\Lambda$ 的分布，而先验中的 $\rho$ 和 $\Lambda$ 可以相关。若不分辨这两种说法，就会把「在同一个总方差处数据分不开」误写成「所有关于比例的后验图都不动」。

## 16.3 新组的多条读数会平均掉哪一份误差

已有组的未来 $r_0$ 条读数的平均，给定其组水平 $\theta_j$ 与 $u$，服从 $N(\theta_j,u/r_0)$。对一个新组，给定 $M=\mu,u,t$，还要抽新的真水平，因此平均服从 $N(\mu,t+u/r_0)$。若固定 $(u,t)$ 而对 $M$ 继续用上面的后验积分，新组均值为 $N(m_p,V_p+t+u/r_0)$；再对 $(U,T)$ 积分便成为混合分布。新组的组间不确定性 $t$ 不会因重复测同一台而除以 $r_0$。因此只用每组一条读数得到的总方差，即使已经很精确，也不保证能把「下一台测一次」的区间正确换算成「同一台测多次平均」的区间。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 两组读数为 $(0,2)$ 和 $(4)$；某次 Gibbs 更新固定 $\theta_1=1,\theta_2=2,\mu=0$。求 $U,T$ 的两个条件后验的形状和率参数。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 给定 $u=4,t=1$，两组大小为一和四、组均值为 $0,7$。若 $m_0=1,V_0=2$，求共同均值的后验均值及协方差。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 所有组只有一条记录。在 $\Lambda=5$ 处，比较 $(U,T)=(1,4)$ 与 $(3,2)$ 的观测似然。若先验的 $\rho$ 和 $\Lambda$ 相关，解释为何更新 $\Lambda$ 后 $\rho$ 的边缘分布仍可能变化。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 仅对此题改取独立 Gamma 先验 $U\sim\operatorname{Gamma}(a,\beta)$、$T\sim\operatorname{Gamma}(c,\beta)$，共享率 $\beta$。所有组仍只有一条记录。用 Jacobian 求 $\rho=U/(U+T)$ 的边缘后验。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 假定共同均值已知，比较两组可能的方差分配 $(u,t)=(4,1)$、$(1,4)$。分别求新组下一条读数的方差，以及同一个新组连续四条读数平均的方差。

</div>
