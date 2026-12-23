# 第十九章　频率一项项加进去，为什么整体误差反而会变大

要从带噪读数里恢复一条曲线，最直观的做法是把它拆成低频到高频的系数，先用前几项拼出主形状，再决定细节留多少。若每一个系数的测量误差都不大，是不是保留得越多越好？高频上一个小噪声看起来不起眼，但一排小噪声相加会占掉很多整体误差。本章在可以逐项精确计算的高斯序列模型里找截断位置，再证明这不是某个方法偶然表现出的慢速度：对同一类平滑信号，任何估计量都有同阶误差下界。

## 19.1　用一个椭球描述整条曲线可以有多少高频

观测无限个坐标
$$
Y_j=\theta_j+\sqrt v\,Z_j,\qquad j=1,2,\ldots,
$$
其中 $v>0$，$Z_j$ 独立且服从标准正态分布。可以把 $v=\sigma^2/n$ 理解为观测精度随记录长度提高的一种模型。这里的数据是各坐标的乘积概率空间，不假定原始观测向量可平方求和。设平滑指数 $s>0$、半径 $R>0$；允许的真系数为
$$
\Theta_s(R)=\left\{\theta:\sum_{j\ge1}j^{2s}\theta_j^2\le R^2\right\}.
$$
把坐标按振荡快慢排序时，高频振幅在这张账里更贵。若这些坐标对应某个正交归一基，Parseval 恒等式把系数的平方误差和转成曲线的平方积分误差。本章直接以独立高斯序列为起点，不把任意有限设计里的傅里叶读数都当作独立正态坐标。

估计量 $\widehat\theta$ 的风险是 $\mathcal R(\widehat\theta,\theta)=\mathbb E_\theta\sum_j(\widehat\theta_j-\theta_j)^2$。固定 $m\ge0$，保留前 $m$ 个坐标的读数，其他置零：
$$
\mathcal R(\widehat\theta^{(m)},\theta)=mv+\sum_{j>m}\theta_j^2 .
$$
椭球条件给 $\sum_{j>m}\theta_j^2\le R^2/(m+1)^{2s}$，而取 $\theta_{m+1}=R/(m+1)^s$、其他为零会取等。所以截断估计的精确最坏风险是
$$
mv+\frac{R^2}{(m+1)^{2s}}.
\tag{19.1}
$$
低频可能承载较大的真实振幅，保留观测比较划算；舍掉高频能省去相应的测量噪声，留下多少误差则由平滑预算控制。若 $v\downarrow0$ 且 $s,R$ 固定，取 $m$ 与 $(R^2/v)^{1/(2s+1)}$ 同阶，两项都至多为常数倍
$$
R^{2/(2s+1)}v^{2s/(2s+1)}.
$$

## 19.2　让前几个坐标都各有一个猜不准的符号

设 $m$ 为正整数，取 $\delta=\sqrt v/2$。考虑椭球里的有限子集：前 $m$ 个坐标分别为 $\theta_j=\delta\varepsilon_j$，后面全为零，其中各 $\varepsilon_j$ 独立均匀取 $-1$ 或 $+1$。若 $\delta^2m^{2s+1}\le R^2$，因为 $\sum_{j\le m}j^{2s}\le m^{2s+1}$，整组向量都合法。

从任意估计量的第 $j$ 个坐标取符号作为 $\varepsilon_j$ 的判决，若猜反了，其平方误差至少 $\delta^2$（零按任意固定规则判定）。在上述均匀先验中，除了 $Y_j$ 以外的全部观测，与 $\varepsilon_j$ 独立，因而不能帮助区分这两个符号。$Y_j$ 在两种假设下分别为 $N(\delta,v)$ 和 $N(-\delta,v)$，等先验下最小错误概率由比较两个密度得到：以零为阈值，平均错误为 $\Phi(-\delta/\sqrt v)=\Phi(-1/2)$，其中 $\Phi$ 为标准正态的分布函数。于是
$$
\sup_{\theta\in\Theta_s(R)}\mathcal R(\widehat\theta,\theta)
\ge \mathbb E_{\rm prior}\mathcal R(\widehat\theta,\theta)
\ge m\delta^2\Phi(-1/2).
\tag{19.2}
$$
这与[第十四章](14_assouad_and_integrated_density_rates.md)的多位下界思路相同，但这里每位的错误概率可以精确核对。取 $m=\lfloor(4R^2/v)^{1/(2s+1)}\rfloor$，充分小的 $v$ 下为正。与 (19.1) 合起来，固定 $s,R$ 时，极小极大风险的数量级确为
$$
\inf_{\widehat\theta}\sup_{\theta\in\Theta_s(R)}
\mathcal R(\widehat\theta,\theta)
\asymp R^{2/(2s+1)}v^{2s/(2s+1)} .
$$
若 $v=\sigma^2/n$，这给出 $n^{-2s/(2s+1)}$ 的误差阶。下界针对任意估计量；它没有声称截断的常数最好，下一章会在所有线性估计中精确比较轻重不同的收缩。

## 习题

<div data-mb-exercise="ch19-ex01">

**19.1** $s=1,R=2,v=1/64$，保留前四个系数。求精确最坏风险，并给一个取到它的参数。

</div>

<div data-mb-exercise="ch19-ex02">

**19.2** 取 $s=1,R=1,v=0.01$。写出从保留 $m$ 项改成 $m+1$ 项的最坏风险增量，再求使 (19.1) 最小的整数 $m$。

</div>

<div data-mb-exercise="ch19-ex03">

**19.3** 取 $s=1,R=1,v=0.01$，用 $m=5,\delta=0.05$ 的等概率符号子集。明确检查子集落在椭球内，并写出它给所有估计量的风险下界。

</div>

<div data-mb-exercise="ch19-ex04">

**19.4** 对任意 $v>0$，证明直接估计 $\widehat\theta_j=Y_j$ 的平方误差和几乎必然发散。于是即使 $\theta$ 落在椭球内，为什么也不能声称 $Y$ 自己是一个平方可和的系数序列？

</div>

<div data-mb-exercise="ch19-ex05">

**19.5** 在 $\sigma,R$ 固定且 $v=\sigma^2/n$ 的情况下，求 $s=1/2$ 与 $s=2$ 的极小极大风险阶，并比较这两种误差规模的比值。

</div>
