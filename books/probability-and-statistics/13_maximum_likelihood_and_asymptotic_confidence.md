# 第十三章　从极大似然到大样本置信区间

一个检测器有时读不到结果。八十次试验中，三十二次给出了结果，其中二十次报为成功。有读数时的成功概率可以报成 $20/32$。但若重新做八十次，连读到结果的次数都会改变，该怎样给这个估计配一个误差范围？第十二章说明了怎样按似然选参数，也给出了无偏估计的方差下界。现在要走另一条路：先证明样本增加后最大点会靠近真值，再看它的误差怎样波动，最后才用数据估计这个波动的尺度。

## 13.1 似然最大的地方为什么会靠近真值

沿用[第十二章](12_likelihood_fisher_information_and_estimation.md)的似然记号。设单次观测的取值集合 $\mathcal X$ 非空且有限，参数集合为紧区间 $K=[a,b]$，其中 $a<b$。对每个 $x\in\mathcal X$，$p_\theta(x)$ 在 $K$ 上连续且严格为正；对每个 $\theta\in K$，所有 $p_\theta(x)$ 之和为 $1$。真值记作 $\theta_0\in K$，在 $\mathbb P_{\theta_0}$ 下，各次观测 $X_1,X_2,\ldots$ 相互独立并具有共同质量 $p_{\theta_0}$。将前 $n$ 次的对数似然除以 $n$，记作
$$
\ell_n(\theta)=\frac1n\sum_{j=1}^n\log p_\theta(X_j).
$$
除以 $n$ 不改变最大点。每份样本的 $\ell_n$ 都是在同一个紧区间上的连续函数，所以一定取得最大值。若不唯一，事先固定取其中最小的最大点，或另选一种确定的规则，记所选点为 $\widehat\theta_n$。最大点集是紧集，所以最小最大点存在；而 $\mathcal X^n$ 是有限集，任何这样确定的选择都是可测的。

**命题 13.1（平均对数似然的一致逼近）。** 在上述模型中，令
$$
\ell(\theta)=\sum_{x\in\mathcal X}p_{\theta_0}(x)\log p_\theta(x).
$$
则在固定真值 $\theta_0$ 的抽样下，
$$
\sup_{\theta\in K}\left|\ell_n(\theta)-\ell(\theta)\right|
  \xrightarrow{\mathbb P_{\theta_0}}0.
\tag{13.1}
$$

**证明。** 记 $\widehat p_n(x)=n^{-1}\sum_{j=1}^n\mathbf1\{X_j=x\}$。每个 $\widehat p_n(x)$ 都是独立同分布指示变量的平均，具有均值 $p_{\theta_0}(x)$；由[第七章](07_weak_law_of_large_numbers.md)定理 7.7，依概率趋于这个均值。由于 $\mathcal X$ 有限，$\sum_x|\widehat p_n(x)-p_{\theta_0}(x)|$ 也依概率趋于零：若和超过 $\varepsilon>0$，至少一项超过 $\varepsilon/|\mathcal X|$，可用并集界。共同正支撑和连续性使每个 $\log p_\theta(x)$ 在 $K$ 上有界。记所有这些绝对值的最大值为 $B$。按记录值分组后，
$$
\sup_{\theta\in K}|\ell_n(\theta)-\ell(\theta)|
 \le B\sum_{x\in\mathcal X}|\widehat p_n(x)-p_{\theta_0}(x)|,
$$
于是得到式（13.1）。这里的一致性是对同一次抽样中比较的**候选参数**取上确界，不是对所有可能的真值同时给出收敛速度。

**定理 13.2（极大似然估计的相合性）。** 在命题 13.1 的模型中，再假定真值可识别：若 $p_\theta(x)=p_{\theta_0}(x)$ 对每个 $x\in\mathcal X$ 都成立，则 $\theta=\theta_0$。无论怎样确定地选择最大点，都有 $\widehat\theta_n\xrightarrow{\mathbb P_{\theta_0}}\theta_0$。这称为估计量在 $\theta_0$ 处相合。

**证明。** 利用 $\log u\le u-1$（$u>0$，仅在 $u=1$ 时取等），可得
$$
\begin{aligned}
\ell(\theta)-\ell(\theta_0)
 &=\sum_{x\in\mathcal X}p_{\theta_0}(x)
      \log\frac{p_\theta(x)}{p_{\theta_0}(x)}\\
 &\le \sum_{x\in\mathcal X}\bigl[p_\theta(x)-p_{\theta_0}(x)\bigr]=0.
\end{aligned}
$$
对数不等式可从 $u-1-\log u$ 在 $u=1$ 处取得唯一最小值 $0$ 得到。由于每个 $p_{\theta_0}(x)>0$，和取等恰在每个比值都为 $1$ 时。根据可识别性，$\ell$ 的唯一最大点是 $\theta_0$。

任取 $\varepsilon>0$。若 $K$ 中离 $\theta_0$ 至少 $\varepsilon$ 的点组成非空集合，这个集合是紧集，连续的 $\ell$ 在其上也取得最大值，与 $\ell(\theta_0)$ 之间有一个严格正的差 $\delta$。当式（13.1）中的误差小于 $\delta/3$ 时，任一这样的点在样本准则 $\ell_n$ 下仍严格不如 $\theta_0$，所以不能是最大点。误差条件的概率趋于 $1$。若远处集合为空，则任一最大点本来就在距离 $\varepsilon$ 内。两种情形都得到相合性。

这里有两个不同的用途：连续性与紧性给出样本最大点的存在，也使远处的最大准则值和真值之间隔开；可识别性负责保证真值处只有一个总体最大点。紧性是本章使用的充分条件，不是最大点存在的必要条件。到这一步，也没有要求真值是区间内点。

## 13.2 误差为什么是根号样本量的尺度

相合只告诉我们误差最终小于任意预先固定的长度，不告诉我们长度随 $n$ 缩短得多快。本节再假定 $\theta_0\in(a,b)$，并且每个 $\theta\mapsto p_\theta(x)$ 在 $(a,b)$ 上两次连续可微。对内点用第十二章定义 12.3 的单次观测得分 $U_\theta(x)$ 和信息，记
$$
I(\theta)=\sum_{x\in\mathcal X}p_\theta(x)U_\theta(x)^2,\qquad I_0=I(\theta_0).
$$
再要求 $I_0>0$。这个条件使总体平均对数似然在真值处的二阶导数非零。得用样本频率证明样本曲率也有稳定的极限，才能把得分的波动换算成最大点的位置误差。

**引理 13.3（趋于常数的随机缩放）。** 若 $Z_n\xrightarrow{\mathrm d}Z$，且 $Z$ 的分布函数连续，又有 $B_n\xrightarrow{\mathbb P}r$，其中 $r>0$，则 $B_nZ_n\xrightarrow{\mathrm d}rZ$。不要求 $B_n$ 与 $Z_n$ 独立。

**证明。** 给定 $y\in\mathbb R$ 和 $0<\eta<r$。在 $r-\eta\le B_n\le r+\eta$ 上，$y/B_n$ 介于 $y/(r-\eta)$ 和 $y/(r+\eta)$ 之间。记两个端点的较小值和较大值为 $l_\eta,u_\eta$。于是 $Z_n\le l_\eta$ 蕴含 $B_n Z_n\le y$，后者又蕴含 $Z_n\le u_\eta$，这两条蕴含只需排除 $|B_n-r|>\eta$。对概率夹逼，先令 $n\to\infty$，这部分例外的概率趋于零；再令 $\eta\downarrow0$，由分布函数连续，两侧都趋于 $\mathbb P(Z\le y/r)$。

**定理 13.4（正信息内点处的正态极限）。** 在定理 13.2 及本节的可微、内点和正信息条件下，
$$
\sqrt{n I_0}\,(\widehat\theta_n-\theta_0)\xrightarrow{\mathrm d}N(0,1).
\tag{13.2}
$$

**证明。** 固定一段以 $\theta_0$ 为内点的闭区间 $J\subset(a,b)$。记
$$
H(\theta)=\sum_{x\in\mathcal X}p_{\theta_0}(x)
                   \frac{\mathrm d^2}{\mathrm d\theta^2}\log p_\theta(x).
$$
$H$ 在 $J$ 上连续；第十二章命题 12.4 给出 $H(\theta_0)=-I_0$。和命题 13.1 中一样，按记录值分组。这次每个二阶对数导数在 $J$ 上有界，而频率误差的有限和仍趋于零，故
$$
\sup_{\theta\in J}|\ell_n''(\theta)-H(\theta)|
 \xrightarrow{\mathbb P_{\theta_0}}0.
\tag{13.3}
$$

由相合性，事件 $\{\widehat\theta_n\in J\}$ 的概率趋于 $1$。在该事件上，最大点在参数区间内部，因此 $\ell_n'(\widehat\theta_n)=0$。沿真值到最大点的线段用微积分基本定理，得到
$$
0=\ell_n'(\theta_0)+(\widehat\theta_n-\theta_0)D_n,\qquad
D_n=\int_0^1
       \ell_n''\bigl(\theta_0+t(\widehat\theta_n-\theta_0)\bigr)\,\mathrm dt.
$$
在该事件之外为方便记 $D_n=-I_0$。对事件之内的积分，用式（13.3）先把 $\ell_n''$ 换成 $H$；由于 $\widehat\theta_n$ 依概率趋于 $\theta_0$，整条线段以趋于 $1$ 的概率落在 $\theta_0$ 的任意小邻域内。由 $H$ 在 $\theta_0$ 连续，积分中的 $H$ 便可依概率换成 $H(\theta_0)=-I_0$，所以 $D_n\xrightarrow{\mathbb P_{\theta_0}}-I_0$。

另一方面，$Y_n=(n I_0)^{-1/2}\sum_{j=1}^n U_{\theta_0}(X_j)$ 是独立同分布得分之和的标准化。第十二章命题 12.4 给出单项均值为零，信息的定义给出单项方差为 $I_0$。得分只取有限多个值，且 $I_0>0$，所以[第九章](09_characteristic_functions_and_moments.md)命题 9.11 和[第十章](10_de_moivre_laplace_from_characteristic_functions.md)定理 10.2 给出的中心极限定理适用，$Y_n\xrightarrow{\mathrm d}N(0,1)$。

在 $\widehat\theta_n\in J$ 且 $-D_n>I_0/2$ 的事件上，式（13.2）左边恰等于 $(I_0/(-D_n))Y_n$。将该乘数在其余情形下补为 $1$，它依概率趋于 $1$，所以由引理 13.3，乘积有标准正态极限。这些补值只发生在概率趋于零的事件上，两种变量在任一门槛处的分布函数差都不超过该事件的概率，因此式（13.2）成立。

第十二章出现的 $1/(nI_0)$ 如今也出现在正态近似的尺度里。这里得到的是**依分布收敛**；仅凭它还不能换成实际方差的收敛，更不表示每个有限样本量下都能达到前一章的无偏方差下界。

## 13.3 用估计出来的尺度画区间

式（13.2）用了未知的 $I(\theta_0)$。但信息是参数的函数，可以先从数据算出 $\widehat\theta_n$，再计算该位置的信息。在这里需要证明的是：这次代入不仅给出一个数，而且不会改变覆盖概率的极限。

**定理 13.5（代入信息后的点态覆盖）。** 在定理 13.4 的条件下，若 $\widehat\theta_n\in(a,b)$，记 $\widehat I_n=I(\widehat\theta_n)$；若最大点在边界，则记 $\widehat I_n=0$。给定 $0<\alpha<1$，令 $c=\Phi^{-1}(1-\alpha/2)$，其中 $\Phi$ 是标准正态分布函数。定义大样本 Wald 区间
$$
C_n=
\begin{cases}
[\widehat\theta_n-c/\sqrt{n\widehat I_n},\
 \widehat\theta_n+c/\sqrt{n\widehat I_n}]\cap K,&\widehat I_n>0,\\
K,&\widehat I_n=0.
\end{cases}
\tag{13.4}
$$
对每个固定且满足上述条件的真值 $\theta_0$，
$$
\mathbb P_{\theta_0}(\theta_0\in C_n)\longrightarrow1-\alpha.
$$

**证明。** 在内区间上，
$$
I(\theta)=\sum_{x\in\mathcal X}
         \frac{[\frac{\mathrm d}{\mathrm d\theta}p_\theta(x)]^2}{p_\theta(x)}
$$
是连续函数。相合性和真值内点条件说明，估计值以概率趋于 $1$ 落在真值的任意小内邻域，由连续性得 $\widehat I_n\xrightarrow{\mathbb P_{\theta_0}}I_0>0$，因而边界取值或零信息的情形只占趋于零的概率。式（13.2）和引理 13.3 现在给出
$$
\sqrt{n\widehat I_n}\,(\widehat\theta_n-\theta_0)\xrightarrow{\mathrm d}N(0,1),
$$
因为新旧标准化相差的因子 $\sqrt{\widehat I_n/I_0}$ 依概率趋于 $1$。

在 $\widehat I_n>0$ 时，$\theta_0\in C_n$ 当且仅当左边的绝对值不超过 $c$，因为真值本就在 $K$ 内。若 $\widehat I_n=0$，按定义 $C_n=K$，且左边为零，事件对应仍成立。标准正态分布在 $-c,c$ 处都连续，所以闭区间 $[-c,c]$ 的概率趋于 $\Phi(c)-\Phi(-c)=1-\alpha$（可用第十章例题 10.7 的端点夹逼法）。

这里的覆盖是对**固定**真值反复抽样、再令样本量增加得到的结论。它没有给出某个指定样本量下的最低覆盖，也没有断言当真值随 $n$ 移动时覆盖仍一样。若必须要求有限样本的保证，需要另做有限样本推导，而不是把式（13.4）的极限当成那个保证。

**例题 13.6（读不到结果的检测器）。** 用第十二章练习 12.2 的模型：单次结果 $0,1,2$ 的概率分别是 $\theta/2,(1-\theta)/2,1/2$，其中 $K=[1/10,9/10]$。结果 $2$ 记为无读数，结果 $0$ 记为成功，结果 $1$ 记为失败。令 $M_n$ 为有读数的次数，$R_n$ 为其中成功次数。求极大似然估计；并用开篇数据给出约 $95\%$ 的大样本区间。

**解。** 这份记录的似然为 $2^{-n}\theta^{R_n}(1-\theta)^{M_n-R_n}$。若 $M_n=0$，似然恒定，按先前固定的选点规则报值。若 $M_n>0$，和第十二章例题 12.2 一样，对数斜率的符号由 $R_n-M_n\theta$ 决定；所以最大点是 $R_n/M_n$ 截在 $K$ 内的值。分布由 $\theta/2$ 识别，因此真值是内点时满足定理 13.4 的条件。上一章练习 12.2 已算得 $I(\theta)=1/[2\theta(1-\theta)]$。

数据为 $n=80,M_n=32,R_n=20$ 时，估计值是 $5/8$，位于 $K$ 内。式（13.4）的半宽为
$$
c\sqrt{\frac{2\widehat\theta_n(1-\widehat\theta_n)}{80}}
=c\sqrt{\frac3{512}}.
$$
取 $c\approx1.96$，得到区间约 $[0.475,\,0.775]$。这里的信息是从发起一次试验开始平均的，已经计入了“有一半概率读不到”的设计。不能用总试验数当作全部有读数，再配上只对一次成功或失败读数适用的方差。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1（局部信息为正，还不够认出真值）。** 单次观测为伯努利变量，参数集合为 $K=[-1/2,1/2]$，成功概率 $p_\theta=1/4+\theta^2$。说明真值为 $1/4$ 或 $-1/4$ 时，单次信息都为正，却不存在同一个估计量序列在这两个真值下都相合。紧区间在这个模型中仍能保证什么？

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2（改用最大点的实际曲率）。** 在定理 13.4 的模型中，把 $\widehat I_n$ 改为观测信息：最大点为内点且 $-\ell_n''(\widehat\theta_n)>0$ 时，令 $\widetilde I_n=-\ell_n''(\widehat\theta_n)$；其他情形取 $0$。证明用它代替 $\widehat I_n$ 的区间也有同样的点态覆盖极限。再用例题 13.6 的数据，在同一 $95\%$ 标称水平下比较两种半宽之比（观测信息的半宽除以代入信息的半宽）。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3（换一个误差尺度）。** 从成功概率为 $p_0$ 的伯努利总体独立抽样，参数区间 $K=[a,b]\subset(0,1)$，且 $a<p_0<b$。设 $\widehat p_n$ 为在 $K$ 上的极大似然估计。报告目标为对数胜算 $g(p)=\log(p/(1-p))$。不用重新展开对数似然，证明
$$
\sqrt{n p_0(1-p_0)}\,[g(\widehat p_n)-g(p_0)]\xrightarrow{\mathrm d}N(0,1),
$$
并写出一个可以由样本计算的大样本标准误。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4（真值卡在参数边界）。** 仍在 $K=[a,b]\subset(0,1)$ 上作伯努利极大似然估计，但真值改为 $a$，其中 $a<b$。求 $\sqrt n(\widehat p_n-a)/\sqrt{a(1-a)}$ 的分布极限，并求极限分布在零处的质量。是哪一个条件阻止我们直接用定理 13.4？

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5（信息为零，误差尺度会变）。** 单次观测为伯努利变量，$K=[-1/2,1/2]$，成功概率为 $p_\theta=1/2+\theta^3$。真值是 $\theta_0=0$。说明真值可识别且为内点，但单次信息为零。求 $n^{1/6}\widehat\theta_n$ 的分布极限，并解释为什么根号样本量尺度不适用于这个模型的这个真值。

</div>
