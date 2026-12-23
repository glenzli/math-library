# 第二十二章　一个温度能修多宽的误差条，能不能修方向

用两支仪表共同估一张校准表，可能发现第一个方向的误差条合适，第二个方向却只有应有宽度的一半。把整份后验“升温”，即降低每条数据的权重，会同时放宽两个方向；这并不能只修正有问题的那一个。把误差看成椭圆后，还有另一个问题：重复抽样的主轴可能已经和工作后验的主轴不同，缩放甚至无法把椭圆转到正确方向。本章对二次损失精确算出这两种椭圆，给出标量温度何时有效的充要条件，再构造按整张协方差重标的方法。

## 22.1　损失曲率与逐条扰动是两张矩阵

设 $Z_1,\ldots,Z_n$ 独立同分布于固定维度 $\mathbb R^d$，均值为 $\zeta$，正定协方差为 $S$，有有限二阶矩。给定对称正定矩阵 $H$，以
$$
\ell_i(\theta)=\tfrac12\theta^\top H\theta-Z_i^\top\theta
$$
为第 $i$ 条的二次损失。其总体期望有唯一最小点 $\theta_*=H^{-1}\zeta$。给 $\theta$ 取固定先验 $N_d(m_0,J^{-1})$，$J$ 对称正定。将先验密度乘以 $\exp\{-\eta\sum_i\ell_i(\theta)\}$ 并归一，得逆温度 $\eta>0$ 下的 Gibbs 后验；不要求数据真由某个与该损失对应的概率模型生成。

**命题 22.1（精确后验与中心抽样极限）。** 样本平均损失的最小点为 $\widehat\theta=H^{-1}\bar Z$。Gibbs 后验为 $N_d(m_n,V_n)$，其中
$$
V_n=(J+n\eta H)^{-1},\qquad
m_n=V_n(Jm_0+n\eta\bar Z).
\tag{22.1}
$$
固定逆温度时，$nV_n\to(\eta H)^{-1}$，而
$$
\sqrt n(m_n-\theta_*)\ \xrightarrow{\mathcal D}\ N_d(0,B),
\qquad B=H^{-1}S H^{-1}.
\tag{22.2}
$$

**证明。** 对样本平均损失求梯度给 $H\theta-\bar Z$，严格凸性给唯一解。把指数权重与正态先验合并，后验精度就是 $J+n\eta H$，线性系数为 $Jm_0+n\eta\bar Z$，配方给 (22.1)。由于 $nV_n=(J/n+\eta H)^{-1}$，其极限是 $(\eta H)^{-1}$，故 $V_n=O(n^{-1})$。又有 $m_n-\widehat\theta=V_nJ(m_0-\widehat\theta)=O(n^{-1})$ 几乎必然，使用了 $\bar Z\to\zeta$。直接计算 $\operatorname{Cov}(\widehat\theta)=B/n$；多元中心极限定理给 $\sqrt n(\widehat\theta-\theta_*)$ 的正态极限，差额趋于零，得到 (22.2)。

$B$ 之所以称为三明治协方差，是扰动 $S$ 被两侧的曲率逆矩阵夹住：损失曲率 $H$ 越大，给同样的线性扰动，最小点的位移越小。但是在模型设错时，扰动方差 $S$ 没有理由等于曲率。上一章的固定方差正态模型即为一维例子：$H=1/s^2$、$Z_i=X_i/s^2$，所以 $S=\tau^2/s^4$，进而 $B=\tau^2$。

## 22.2　什么时候一个倍数确实够用

**定理 22.2（标量逆温度的适用边界）。** 对非零方向 $a\in\mathbb R^d$，令等尾名义 $1-\alpha$ 区间为 $a^\top m_n\pm z_{1-\alpha/2}\sqrt{a^\top V_n a}$。相对于固定目标 $a^\top\theta_*$，它的极限覆盖率为
$$
2\Phi\!\left(z_{1-\alpha/2}
    \sqrt{\frac{a^\top H^{-1}a/\eta}{a^\top Ba}}\right)-1 .
\tag{22.3}
$$
同一个固定 $\eta$ 使所有非零方向都具有正确的渐近覆盖，当且仅当 $S=H/\eta$。

**证明。** 把 (22.2) 投影到 $a$，得到尺度为 $a^\top Ba>0$ 的一维正态极限；同时区间半宽乘 $\sqrt n$ 趋于 $z_{1-\alpha/2}\sqrt{a^\top H^{-1}a/\eta}$，代入即得 (22.3)。由于 $\Phi$ 严格递增，对某个 $a$ 覆盖正确当且仅当 $a^\top(H^{-1}/\eta-B)a=0$。若对所有 $a$ 成立，极化恒等式推出对称矩阵 $H^{-1}/\eta-B$ 为零。左右乘 $H$ 即 $S=H/\eta$；反方向把这个矩阵条件代回即可。

例如 $H=\operatorname{diag}(4,1)$、$S=\operatorname{diag}(4,4)$，抽样极限协方差为 $\operatorname{diag}(1/4,4)$，工作后验的放缩极限是 $\operatorname{diag}(1/(4\eta),1/\eta)$。第一方向要用 $\eta=1$，第二方向要用 $\eta=1/4$，不能同时满足。若加上非零交叉项，主轴方向也可能不同，问题不只是两根轴长各乘多少。

## 22.3　对已有后验样本做一次线性重标

用 $S_n=n^{-1}\sum_i(Z_i-\bar Z)(Z_i-\bar Z)^\top$ 估计 $S$，记 $B_n=H^{-1}S_nH^{-1}$。对那些 $B_n$ 正定的数据，以对称正定平方根定义
$$
A_n=B_n^{1/2}(nV_n)^{-1/2}.
$$
保持中心 $m_n$，把原后验中的每个抽样值 $\Theta$ 改为 $m_n+A_n(\Theta-m_n)$。两矩阵不一定可交换，乘法顺序是先消除原后验的方向尺度，再应用目标方向尺度。

**命题 22.3（重标椭圆的频率覆盖）。** 上述重标分布恰为 $N_d(m_n,B_n/n)$。令 $c_{d,1-\alpha}$ 是 $\chi^2_d$ 的 $1-\alpha$ 分位点，重标分布质量为 $1-\alpha$ 的中心椭圆
$$
C_n=\{\theta:n(\theta-m_n)^\top B_n^{-1}(\theta-m_n)\le c_{d,1-\alpha}\}
\tag{22.4}
$$
对 $\theta_*$ 的重复抽样覆盖趋于 $1-\alpha$。

**证明。** 线性变换保持正态，协方差为
$$
A_nV_nA_n^\top
=B_n^{1/2}(nV_n)^{-1/2}V_n(nV_n)^{-1/2}B_n^{1/2}
=B_n/n .
$$
用 $B_n^{-1/2}$ 标准化，在该重标分布下 (22.4) 的二次型恰呈 $\chi^2_d$。各 $Z_i$ 有有限二阶矩，故各样本协方差项由强大数律收敛，得 $B_n\to B$ 几乎必然。$B$ 正定且 $d$ 固定，故 $B_n$ 几乎必然最终正定，此后 $B_n^{-1}\to B^{-1}$。用 (22.2) 与 Slutsky 定理，固定 $\theta_*$ 的二次型在真实重复抽样下收敛到 $G^\top B^{-1}G$，其中 $G\sim N_d(0,B)$。它是 $\chi^2_d$，分位点处连续，故覆盖极限正确。若在初期奇异样本上报告无可逆椭圆，该事件的概率趋于零，不改变极限。

这是一种针对所选估计目标和固定维数的校准，不会把重标分布变回原先验的后验，也不会给其他损失或高维小样本自动提供有效区间。例如 $n\le d$ 时样本协方差至多秩 $n-1$，没法靠把矩阵开平方获得一个可靠的全维反向尺度。应先分清缺的是统计信息，还是仅仅归一化刻度有误。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 取 $H=\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$、$J=I$、$m_0=0$、$\eta=1$、$n=4$，且 $\bar Z=(3,0)^\top$。求 $\widehat\theta,m_n,V_n$，具体比较后验中心与经验损失最小点。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 取正文的 $H=\operatorname{diag}(4,1)$、$S=\operatorname{diag}(4,4)$。令 $\eta=1$，求两坐标名义 $95\%$ 区间的极限覆盖率。若改为 $\eta=1/4$，哪个方向恢复、哪个方向又变得过宽？

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 令 $H=\operatorname{diag}(2,1)$，$S=\left(\begin{smallmatrix}4&1\\1&2\end{smallmatrix}\right)$。求 $B$ 及两个方向 $a_+=(1,1)^\top,a_-=(1,-1)^\top$ 的抽样极限方差。仅根据这两个方向，证明任何固定标量温度都不能同时校好两条误差带。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 证明 $n\le d$ 时 $S_n$ 最多有秩 $n-1$。说明为何这不与 $B_n$ 在命题 22.3 中最终正定矛盾，并举出一个让 $d$ 随 $n$ 改变时始终无全维逆的序列。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 用可逆矩阵 $T$ 改坐标 $\varphi=T\theta$，求新坐标的损失曲率、扰动协方差和 $B$。再证明用 $B_n$ 做 (22.4) 的椭圆随坐标同样变换，尽管对称矩阵的平方根不必与 $T$ 交换。

</div>

## 继续阅读

Ulrich K. Müller，[Risk of Bayesian Inference in Misspecified Models, and the Sandwich Covariance Matrix](https://doi.org/10.3982/ECTA9097)，Econometrica，2013。本章只处理固定曲率的二次形式；在一般损失中，还要检验一致性、局部二次近似与协方差估计。
