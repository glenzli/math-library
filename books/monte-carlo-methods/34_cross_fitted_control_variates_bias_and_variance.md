# 第三十四章　交叉拟合控制变量的无偏性与风险

直接在目标样本上拟合控制变量系数，常常会让拟合误差和该样本的控制均值相互关联，造成偏差。上一章的线性高斯模型提供了一个能够精确计算风险的特殊情形，但实际蒙特卡洛积分未必满足线性条件均值。交叉拟合允许每个样本既参与某些系数估计，又由没有使用它的数据估计的系数进行校正。本章证明这种结构的一般无偏性、双折精确方差公式及多折的一阶风险界。

## 34.1 正交残差与独立先导

设 $(X,Y)$ 有有限二阶矩，$X\in\mathbb R^d$、$\mathbb EX=0$（使用已知均值中心化）、$\operatorname{Cov}(X)=\Sigma>0$，目标均值 $\mu=\mathbb EY$。最佳固定线性控制系数是

$$
 \beta=\Sigma^{-1}\mathbb E[X(Y-\mu)].
$$

记最优残差 $\varepsilon=Y-\mu-\beta^\top X$，则 $\mathbb E\varepsilon=0$、$\mathbb E(X\varepsilon)=0$，其方差记为 $\sigma_*^2=\mathbb E\varepsilon^2$。不要求 $\mathbb E(\varepsilon|X)=0$，也不要求高斯性。对独立于正式样本的随机控制系数 $B$，给定 $B$ 后的控制均值仍无偏，且方差为

$$
 \frac1n[\sigma_*^2+\mathbb E\|B-\beta\|_\Sigma^2],
 \quad \|v\|_\Sigma^2=v^\top\Sigma v,
$$

这里假设系数平方误差可积。它来自给定 $B$ 时写 $Y-B^\top X=\mu+\varepsilon-(B-\beta)^\top X$，用正交残差消去交叉项，再对随机系数取平均。

## 34.2 两折数据相互估计和预测

将总计 $2m$ 个独立观察分为两折 $A,B$，每折 $m$ 个，分别依该折的数据估计系数 $\widehat\beta_A,\widehat\beta_B$，两折采用同一估计规则。对本折中的观察使用另一折估计的系数：

$$
 \widehat\mu_{\rm cf}=
 \frac12\left[\bar Y_A-\widehat\beta_B^\top\bar X_A
               +\bar Y_B-\widehat\beta_A^\top\bar X_B\right].
 \tag{34.1}
$$

令 $\delta_A=\widehat\beta_A-\beta$、$\delta_B=\widehat\beta_B-\beta$，单折系数风险记 $\mathcal R=\mathbb E\|\delta_A\|_\Sigma^2<\infty$，并定义交叉矩矩阵

$$
 K=\mathbb E(\delta_A\bar X_A^\top).
$$

两折独立、采用同一规则，因而另一折的对应矩和风险与上述相同。矩阵 $K$ 可以非对称，且即便系数估计无偏也未必为零。

**定理 34.1（两折交叉拟合的精确风险）。** 估计（34.1）无偏，其风险为

$$
 \operatorname{Var}(\widehat\mu_{\rm cf})
 =\frac{\sigma_*^2}{2m}
   +\frac{\mathcal R}{2m}+\frac12\operatorname{tr}(K^2).
 \tag{34.2}
$$

特别地，

$$
 \frac{\sigma_*^2}{2m}\le
 \operatorname{Var}(\widehat\mu_{\rm cf})
 \le \frac{\sigma_*^2}{2m}+\frac{\mathcal R}{m}.
 \tag{34.3}
$$

**证明。** 将两折的目标平均写成 $\mu+\beta^\top\bar X+\bar\varepsilon$，则

$$
 \widehat\mu_{\rm cf}-\mu=
 \frac{\bar\varepsilon_A+\bar\varepsilon_B}{2}
   -\frac{\delta_A^\top\bar X_B+\delta_B^\top\bar X_A}{2}.
 \tag{34.4}
$$

两个残差均值和两个校正交叉项的均值都为零，后一性质由另一折的控制平均均值零且与系数独立得到。因此无偏。

令 $P=\delta_A^\top\bar X_B,Q=\delta_B^\top\bar X_A$。给定 $\delta_A$，$\bar X_B$ 均值零、协方差 $\Sigma/m$，所以 $\mathbb EP^2=\mathcal R/m$，同样 $\mathbb EQ^2=\mathcal R/m$。利用两折独立性，

$$
 \begin{aligned}
 \mathbb EPQ
 &=\sum_{i,j=1}^d\mathbb E[(\delta_A)_i(\bar X_A)_j]
                  \mathbb E[(\delta_B)_j(\bar X_B)_i]\\
 &=\sum_{i,j}K_{ij}K_{ji}
   =\operatorname{tr}(K^2).
 \end{aligned}
$$

残差均值平均与 $P,Q$ 不相关。比如 $\mathbb E(\bar\varepsilon_A P)=\mathbb E(\bar\varepsilon_A\delta_A)^\top\mathbb E\bar X_B=0$；而 $\mathbb E(\bar\varepsilon_B P)=\mathbb E\delta_A^\top\mathbb E(\bar X_B\bar\varepsilon_B)=0$，后者由最佳线性控制的正交残差关系给出。对 $Q$ 同理。以上乘积可积由二阶矩和 Cauchy–Schwarz 保证。把方差按（34.4）展开，得到（34.2）。

最后，两个校正项之和的方差非负，且由 Cauchy–Schwarz，$|\mathbb EPQ|\le\mathcal R/m$。因此 $\frac14\operatorname{Var}(P+Q)$ 在零与 $\mathcal R/m$ 之间，从而得（34.3）。

这里的 $\operatorname{tr}(K^2)$ 是普通矩阵平方的迹，不是 Frobenius 范数平方 $\sum_{ij}K_{ij}^2$。在向量情形它不必非负，所幸校正项本身的完整方差仍为非负。单控制变量时 $K$ 是标量，其平方才一定非负。

## 34.3 一个完全可算的同样本偏差反例

**例题 34.2（正负一控制与非中心化斜率估计）。** 令 $X$ 为等概率正负一变量，$Y=\mu+\beta X$，这里没有额外残差，故理想控制风险为零。若借助已知 $\mathbb EX^2=1$ 定义斜率估计

$$
 \widehat\beta=\frac1n\sum_iX_iY_i=\beta+\mu\bar X,
$$

它本身无偏。但是直接用同一样本作校正，

$$
 \bar Y-\widehat\beta\bar X
 =\mu(1-\bar X^2),
$$

其均值为 $\mu(1-1/n)$，在 $\mu\ne0$ 时有偏。这个例子并不反驳上一章的带截距最小二乘结论，因为当前拟合规则是另一种没有用样本中心化的斜率计算。

采用两折、每折 $m$ 个观察，仍然在各折按上述规则估计，交叉校正后得

$$
 \widehat\mu_{\rm cf}=\mu-\mu\bar X_A\bar X_B.
$$

两折控制均值相互独立且均值零、方差 $1/m$，故估计无偏且方差 $\mu^2/m^2$。也可独立核对（34.2）：这里 $\sigma_*^2=0$，$\mathcal R=\mathbb E(\mu\bar X_A)^2=\mu^2/m$，而 $K=\mathbb E(\mu\bar X_A^2)=\mu/m$。两个附加项各为 $\mu^2/(2m^2)$，总和正好 $\mu^2/m^2$。

## 34.4 固定多折的风险消失与极限分布

将 $n=Jm$ 个观察分成 $J\ge2$ 个等大小折，$J$ 固定。对第 $j$ 折，用所有其他折数据估计 $\widehat\beta_{-j}$，可以使用任何规则，只须估计系数不依赖第 $j$ 折样本自身，且具有有限的 $\Sigma$ 加权风险。令

$$
 \widehat\mu_J=\frac1J\sum_{j=1}^J
            (\bar Y_j-\widehat\beta_{-j}^\top\bar X_j),
 \qquad
 r_j=\mathbb E\|\widehat\beta_{-j}-\beta\|_\Sigma^2.
$$

**定理 34.3（多折无偏与有限样本风险界）。** 估计量 $\widehat\mu_J$ 无偏，且

$$
 \frac{\sigma_*^2}{n}\le
       \operatorname{Var}(\widehat\mu_J)
 \le \frac{\sigma_*^2}{n}+\frac1n\sum_{j=1}^J r_j.
 \tag{34.5}
$$

若 $J$ 固定，样本数趋于无穷且每折系数风险 $r_j\to0$，则

$$
 n\operatorname{Var}(\widehat\mu_J)\to\sigma_*^2,
 \qquad
 \sqrt n(\widehat\mu_J-\mu)\Longrightarrow N(0,\sigma_*^2).
 \tag{34.6}
$$

**证明。** 写 $\delta_{-j}=\widehat\beta_{-j}-\beta$，则

$$
 \widehat\mu_J-\mu=\bar\varepsilon_{\rm all}-T,\qquad
 T=\frac1J\sum_j \delta_{-j}^\top\bar X_j.
$$

对每个 $j$，系数误差独立于本折的数据，控制均值为零，所以 $\mathbb ET=0$。并且每一折的残差均值与每个校正项都不相关：同折时，由系数独立与 $\mathbb E(\bar\varepsilon_j\bar X_j)=0$ 得到；不同折时，残差均值和训练系数都可由被校正折之外的数据计算，独立于该折的零均值控制平均，故协方差仍为零。于是

$$
 \operatorname{Var}(\widehat\mu_J)
 =\sigma_*^2/n+\mathbb ET^2.
$$

用平方函数凸性（有限和形式的 Jensen）及单折的条件二阶矩，

$$
 \mathbb ET^2\le\frac1J\sum_j
    \mathbb E(\delta_{-j}^\top\bar X_j)^2
 =\frac1{Jm}\sum_jr_j=\frac1n\sum_j r_j.
$$

这给（34.5）；在固定 $J$ 且 $r_j\to0$ 时正好推出 $n\mathbb ET^2\to0$，从而 $\sqrt n T\to0$ 于平方均值和概率。全部残差的普通独立样本均值满足中心极限定理，因此 Slutsky 定理给出（34.6）的正态极限；方差极限已由同一精确分解得到。若 $J$ 随样本数增长，仅由每个单折风险趋零不能保证它们的总和趋零，所以不能把固定折数的结论直接推广到留一法等情形。

## 34.5 小结：交叉拟合维持无偏，而风险还需控制

交叉拟合用独立于本折的训练数据产生控制系数，保留了对真实均值的无偏性；每个观察又参与其他折的训练，不必专门丢掉一份先导样本。两折的有限样本风险包含由相互复用产生的交叉矩，不能视为两个完全独立控制估计的简单平均。固定多折结合控制系数的加权平方风险收敛，可以严格证明与理想控制相同的一阶风险及分布极限。

## 习题

[查看本章题解](SOLUTIONS.md#第三十四章)

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 两折各含 $m=50$ 个观察，最优残差方差为二，系数风险 $\mathcal R=1$，且 $K=0$。求双折交叉拟合的精确风险。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 单控制变量且 $m=20$，$\sigma_*^2=1,\mathcal R=1/2,K=1/10$。核对（34.2）的风险以及（34.3）的通用范围。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 对例题 34.2 固定 $\mu=2$。用总计四个观察直接进行同样本校正，其偏差是多少？若两折各含两个观察，交叉拟合的偏差与方差是多少？

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 五折等大小交叉拟合，总样本数一千、最优残差方差为四，每折的系数风险均不超过 $0.1$。求（34.5）的风险上界。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 固定折数的交叉拟合若最优残差恒为零，且各折系数风险均趋零，证明估计量收敛到真均值的平方风险为 $o(1/n)$。

</div>
