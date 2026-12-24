# 第二十六章　给模型和数据都加渐消，估计方程才对准真值

上一章的稀疏近似假设协方差参数已知，只问怎样预测。现在把问题倒过来：如果参数本来就要从一批空间记录里估计，能否直接把稀疏协方差代进原高斯似然？原始读数的协方差并没有随着代入的模型而改变。参数拟合中有一个二次型正好会看到这处错配。本章通过在经验二阶矩上乘同一张渐消表恢复总体估计目标，然后用重复空间样本解释为什么仍需另算标准误。

## 26.1 两个看上去很相近的估计目标

对固定的 $n$ 个站点，设观测向量 $Y$ 的均值为已知的零，协方差族为正定矩阵 $C_\theta$，真实值 $C_0=C_{\theta_0}$。沿用上一章的固定相关矩阵 $T$，对角为一且不依赖参数或这份读数。记 $K_\theta=C_\theta\circ T$。单渐消准则与双渐消准则分别是
$$
\begin{aligned}
\ell_1(\theta;Y)&=-\tfrac12\big\{\log\det K_\theta+Y^\top K_\theta^{-1}Y\big\},\\
\ell_2(\theta;Y)&=-\tfrac12\big\{\log\det K_\theta+
                    \operatorname{tr}\big[K_\theta^{-1}(YY^\top\circ T)\big]\big\}.
\end{aligned}
$$
对称矩阵有 $\operatorname{tr}(A(B\circ T))=\operatorname{tr}((A\circ T)B)$，从逐项求和即可看出。第二个准则的二次型因此也可写为 $Y^\top(K_\theta^{-1}\circ T)Y$。它并不是在说观测 $Y$ 已被变换成另一份独立坐标，而是将经验乘积按站距重加权。

**命题 26.1（双渐消总体目标）。** 有 $\mathbb E_{\theta_0}\ell_2(\theta;Y)=-\{\log\det K_\theta+\operatorname{tr}(K_\theta^{-1}K_{\theta_0})\}/2$。最大点恰为满足 $K_\theta=K_{\theta_0}$ 的参数。若相同的渐消协方差只对应同一个可行参数，则该准则在总体上唯一识别真值。

**证明。** $\mathbb E(YY^\top\circ T)=C_0\circ T=K_{\theta_0}$。令 $\lambda_i$ 为 $K_\theta^{-1/2}K_{\theta_0}K_\theta^{-1/2}$ 的特征值。总体准则从真值到候选的下降量为 $\tfrac12\sum_i(\lambda_i-1-\log\lambda_i)$，每一项非负且只在 $\lambda_i=1$ 时为零。因此等号要求相对协方差等于单位矩阵。 $\square$

上述总体结论只用二阶矩。对单渐消准则，二次型的期望却是 $\operatorname{tr}(K_\theta^{-1}C_0)$，不一定在 $\theta_0$ 给最优值。两个准则仅在特殊情况下碰巧一致。例如已知相关 $\rho$、未知共同方差 $s$ 的两个站点，真实离对角为 $s\rho$，渐消因子为 $t$。最优单渐消方差的期望相对于 $s$ 的比例为 $(1-t\rho^2)/(1-t^2\rho^2)$，可显著小于一，习题 26.1 中会直接算出。若 $t=0$，倒是重新看准了每站的边际方差，但不能再辨认 $\rho$。

## 26.2 分数均值为零，波动却还来自原来的场

设参数有 $p$ 项，且 $C_\theta$ 二阶连续可微。记 $K_a=\partial_a K_\theta$，所有不带参数的矩阵量以下在真值处计算，写 $K=K_{\theta_0}$、$G_a=K^{-1}K_aK^{-1}$、$Q_a=G_a\circ T$。

**命题 26.2（分数、曲率和协方差）。** 在 $\theta_0$，双渐消分数 $U=\nabla_\theta\ell_2(\theta_0;Y)$ 满足
$$
U_a=\tfrac12\{Y^\top Q_aY-\operatorname{tr}(K^{-1}K_a)\},
\qquad \mathbb EU_a=0.
$$
其负总体 Hessian $H$ 与在 $Y\sim N(0,C_0)$ 时的分数协方差 $J$ 为
$$
H_{ab}=\tfrac12\operatorname{tr}(K^{-1}K_aK^{-1}K_b),
\qquad
J_{ab}=\tfrac12\operatorname{tr}(Q_aC_0Q_bC_0).
$$

**证明。** 对行列式取对数的导数为 $\operatorname{tr}(K_\theta^{-1}\partial_a K_\theta)$。对矩阵逆求导，用 $\partial_a K_\theta^{-1}=-K_\theta^{-1}(\partial_a K_\theta)K_\theta^{-1}$ 和迹的逐项恒等式即得分数。由于 $\operatorname{tr}(Q_a C_0)=\operatorname{tr}(G_aK)=\operatorname{tr}(K^{-1}K_a)$，分数在真值均值为零。

记 $E=K^{-1/2}(K_{\theta_0+h}-K)K^{-1/2}$。对总体准则的下降量，先写成 $\{\log\det(I+E)+\operatorname{tr}[(I+E)^{-1}]-n\}/2$，对 $E$ 的特征值逐个展开得 $\tfrac14\operatorname{tr}(E^2)+o(\|h\|_2^2)$。代入 $E=\sum_a h_aK^{-1/2}K_aK^{-1/2}+o(\|h\|_2)$ 即给 $H$。最后设 $Y=C_0^{1/2}Z$，$Z$ 是独立标准正态向量；展开两二次型的乘积。四次矩配对中，有一项等于两个均值的乘积，其余两项均为 $\operatorname{tr}(Q_aC_0Q_bC_0)$，再乘 $1/4$ 即得 $J_{ab}$。 $\square$

$H$ 仅从渐消协方差族看见的方向判断哪些参数方向有非零的二阶曲率；$J$ 则仍取决于原协方差。例如 $T=I_n$ 时估计只用各站的平方，却不能把这些平方视为独立：原空间正相关仍进入平方的协方差。有些参数方向随远距离项一起消失，此时不能用任何方差修正凭空找回它们。

## 26.3 在固定站网的独立复测下给出夹心方差

考虑 $r$ 次相互独立的高斯空间复测 $Y^{(1)},\ldots,Y^{(r)}$，观测位置和渐消矩阵均不变。站点数 $n$ 不是这里趋于无穷的量。令 $\widehat\theta_r$ 最大化 $r^{-1}\sum_i\ell_2(\theta;Y^{(i)})$。

**定理 26.3（复测极限）。** 设参数集紧，$\theta_0$ 是内点，$C_\theta$ 在该集连续且正定，并在真值某邻域二阶连续可微。若 $K_\theta=K_{\theta_0}$ 只在 $\theta_0$ 成立，且命题 26.2 的 $H$ 正定，则 $\widehat\theta_r\to\theta_0$ 几乎处处，且
$$
\sqrt r(\widehat\theta_r-\theta_0)\Longrightarrow N(0,H^{-1}JH^{-1}).
$$

**证明。** 经验协方差 $\widehat C=r^{-1}\sum_iY^{(i)}Y^{(i)\top}$ 逐项几乎处处收敛到 $C_0$。$\{K_\theta^{-1}\}$ 在紧集上一致有界，故用 $\widehat C$ 和 $C_0$ 得到的准则只差一个一致趋零的迹项。命题 26.1 的最大点唯一，紧性使真值任意邻域之外的最大总体值与最优值有严格间隔，这就给一致性。随着 $\widehat\theta_r$ 进入真值的一个内邻域，估计处的分数等于零。沿真值与估计的连线积分样本 Hessian，其值趋于 $-H$：在该小邻域内 Hessian 的随机部分同样只通过有限矩阵 $\widehat C$ 进入，确定部分连续。于是 $\sqrt r(\widehat\theta_r-\theta_0)$ 等于该平均负 Hessian 的逆乘 $r^{-1/2}\sum_i U(Y^{(i)})$。对后项用独立同分布的多元中心极限定理，再用矩阵逆的连续性即得。 $\square$

若误把双渐消目标当成观测的真实似然，通常会以 $H^{-1}$ 代替夹心矩阵，这并不成立。实际有独立复测时，既可把拟合的原协方差代入 $J$，也可用各次复测的分数外积平均估计它。在单一空间实现下让站网扩大或加密，所需的一致性和正态性须另论；[Kaufman、Schervish 和 Nychka 的原始论文](https://doi.org/10.1198/016214508000000959)讨论了渐消似然和相应的空间渐近问题。固定站网的独立复测是这里明确能够证明的一种制度。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 两站协方差是 $C=s\begin{pmatrix}1&\rho\\\rho&1\end{pmatrix}$，$\rho=3/5$ 已知，只拟合共同方差 $s>0$。渐消时对离对角乘 $t=1/2$。由 $r$ 次独立复测给出两个准则的极大点，并计算各自期望相对于 $s$ 的比例。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 沿用两站方差模型，但令 $0<|\rho|<1$ 为未知，$T=I_2$。说明哪个参数失去可辨识性；对剩余参数 $\vartheta=\log s$，计算 $H$ 与 $J$，并比较夹心方差与朴素曲率方差。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 现在两站的方差固定为一，只拟合相关 $\rho$，真值 $\rho_0=0$，且固定 $0<t\le1$。计算真值处的 $U,H,J$。为什么 $t$ 小会使目标更平，却不改变这个点的渐近相关估计方差？

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 两站单位方差、候选相关 $\rho$、离对角渐消因子固定 $0<t<1$。计算 $(2\pi)^{-1}\exp(\ell_2(\rho;y))$ 对 $y\in\mathbb R^2$ 的积分，并用它判断双渐消准则是不是通常意义的高斯对数似然。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 站点分为两个互不重叠的群组。规定同组不渐消，异组全部置零。写出双渐消准则如何按群组分开，并以两组各只有一个单位方差站点的情形举例说明：准则分开不表示两部分分数独立。

</div>
