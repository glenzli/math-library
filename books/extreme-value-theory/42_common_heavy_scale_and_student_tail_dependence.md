# 第四十二章　同一个重尾尺度，能把本来不相关的高斯波动一起推大

两路测量的日常波动可能没有相关，但它们共用一只偶尔大幅调高的增益旋钮。一旦只看特别大的那批观测，恰好正在强放大的样本就会被挑出来。此时即便两个原始高斯坐标独立，它们的上尾也不再独立。本章从这个共用尺度的模型开始，推导 Student 型尾相关的精确系数，并把阈值越界后的方向分布也算出来。

## 42.1　给定方向先跨阈值，再对方向取平均

设 $Z=(Z_1,Z_2)$ 为中心二元正态，边缘方差均为一，相关系数 $-1<\rho<1$。独立选公共尺度 $R>0$，满足 $t^\alpha\Pr(R>t)\to c$，其中 $\alpha>0,\ 0<c<\infty$。令 $X_i=RZ_i$、$z^+=\max(z,0)$，并记 $m_\alpha=\mathbb E(Z_1^+)^\alpha\in(0,\infty)$。因 $r^\alpha\Pr(R>r)$ 在 $r>0$ 上有界（大 $r$ 用尾条件，小 $r$ 用概率不超过一），对任意固定 $x_1,x_2>0$，

$$
\begin{aligned}
t^\alpha\Pr(X_1>tx_1)&\longrightarrow c\,m_\alpha\,x_1^{-\alpha},\\
t^\alpha\Pr(X_1>tx_1,\ X_2>tx_2)
&\longrightarrow c\,\mathbb E\left[\min\left\{\frac{Z_1^+}{x_1},
 \frac{Z_2^+}{x_2}\right\}^\alpha\right].
\end{aligned}
$$

证明是在给定 $Z$ 后将联合事件写为 $R>t/M$，其中 $M$ 是右侧两项的最小值；$M=0$ 时事件不可能。乘 $t^\alpha$ 后逐点趋于 $cM^\alpha$，并被常数乘 $M^\alpha$ 支配，故可交换极限与期望。对单边尾取 $M=Z_1^+/x_1$ 同理。“至少一边越界”则把最小值换成最大值。相关系数并没有直接决定尾阶；这里一阶边缘和联合尾都由同一个尺度变量提供幂尾。

## 42.2　第一次越界把方向分布按正部幂次倾斜

若 $f$ 是有界可测函数，按上一节的条件化与支配收敛，

$$
\mathbb E[f(Z)\mid X_1>t]\longrightarrow
\mathbb E_\star f(Z)
=\frac{\mathbb E[f(Z)(Z_1^+)^\alpha]}{m_\alpha}.
$$

更一般，对 $u\ge1$，将分子事件 $X_1>t$ 换为 $X_1>ut$ 但仍除以 $\Pr(X_1>t)$，右侧再乘 $u^{-\alpha}$。这说明越界比例 $X_1/t$ 的极限是帕累托变量，并在极限中独立于这套倾斜方向。这里的“方向”使用 $Z$ 本身作记号：坐标比 $X_2/X_1$ 在越界条件下就是 $Z_2/Z_1$，无需另外推断公共尺度。

写 $Z_1=G,\ Z_2=\rho G+\sqrt{1-\rho^2}H$，$G,H$ 独立标准正态。在倾斜律下，$G>0$，密度正比于 $g^\alpha e^{-g^2/2}$，因此 $G^2\sim\chi^2_{\alpha+1}$；独立的 $H$ 不变。于是比值的倾斜分布为

$$
\frac{Z_2}{Z_1}=\rho+\sqrt{\frac{1-\rho^2}{\alpha+1}}\,T_{\alpha+1},
$$

其中 $T_\nu$ 表示自由度 $\nu>0$ 的标准 Student 变量，可由独立的标准正态除以 $\sqrt{\chi^2_\nu/\nu}$ 构造。

## 42.3　尾相关系数是两块对称区域的倾斜概率

边缘相同，故用共同高阈值定义 $\chi=\lim_{t\to\infty}\Pr(X_2>t\mid X_1>t)$。由第 42.1 节，

$$
\chi=\frac{\mathbb E[\min(Z_1^+,Z_2^+)^\alpha]}{m_\alpha}.
$$

把期望按谁较小分成两块。交换性使两块相同；第一块由 $Z_1>0,Z_2>Z_1$ 上的 $Z_1^\alpha$ 给出，正相等的事件概率为零。因此 $\chi=2\Pr_\star(Z_2/Z_1>1)$，也就是

$$
\chi=2\left[1-F_{\alpha+1}\!\left(
\sqrt{\frac{(\alpha+1)(1-\rho)}{1+\rho}}\right)\right],
$$

$F_\nu$ 为标准 Student 分布函数。即使 $\rho=0$，对固定有限 $\alpha$ 仍有 $\chi>0$；这和[没有公共尺度的相关高斯模型](16_gaussian_joint_tail_and_residual_dependence.md)完全不同。若给两个独立高斯坐标各配各自独立的尺度，则两路乘积独立，不再出现这种共同尾部。

## 42.4　真正的 Student 样本只是共同尺度机制的一个例子

若 $R=\sqrt{\gamma/W}$，其中 $W\sim\chi^2_\gamma$ 独立于 $Z$，则 $X$ 是常用的二元 Student 型向量，$\gamma>0$ 可为非整数。卡方零点附近的累计概率为常数乘 $w^{\gamma/2}$ 的首项，因此 $\Pr(R>t)=\Pr(W<\gamma/t^2)$ 的幂指数是 $\alpha=\gamma$。上面的公式也适用于并非 Student 分布、但拥有同样公共尺度尾指数的模型；有限阈值的尾比值不必一样，极限系数才一样。当 $\alpha\le2$，$X$ 的协方差可能不存在，因此公式中的 $\rho$ 首先是高斯方向的相关参数，并非对 $X$ 一定有定义的相关系数。

## 习题

<div data-mb-exercise="ch42-ex01">

直接计算 $m_\alpha=\mathbb E(Z_1^+)^\alpha$，再由卡方密度的零点近似给出 $R=\sqrt{\gamma/W}$ 时 $t^\gamma\Pr(R>t)$ 的精确极限。

</div>

<div data-mb-exercise="ch42-ex02">

取 $\alpha=1,\rho=0$，用 $T_2$ 的积分算尾相关系数。说明为什么这个结果不能与两个独立的一维 Cauchy 变量混用。

</div>

<div data-mb-exercise="ch42-ex03">

固定 $\alpha>0$，证明 $\chi$ 对 $\rho$ 严格递增，并给出 $\rho\downarrow-1$、$\rho\uparrow1$ 时的极限。

</div>

<div data-mb-exercise="ch42-ex04">

固定 $u\ge1$ 与实数 $b$。求 $\Pr(X_1>ut,\ X_2/X_1>b\mid X_1>t)$ 随 $t\to\infty$ 的极限。与单纯要求 $X_2>ut$ 的联合越界事件作区分。

</div>

<div data-mb-exercise="ch42-ex05">

在同一模型中，把 $\lim_{t\to\infty}\Pr(X_2<-t\mid X_1>t)$ 写成已有公式。若 $\rho=0$，它与上尾—上尾的系数是否相同？

</div>
