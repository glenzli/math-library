# 第十四章　换个转动观察者，材料不应凭空多一份应力

前面各章把拉伸的一段记忆写成标量核。若材料一边变形一边转动，把所有方向分别放进标量公式会丢掉一个条件：仅仅转动观察坐标，不应改变材料更新的规律。本章沿一个物质点研究 Oldroyd–B 模型的构象张量。除了验证换坐标的法则，还要保证张量始终正定，否则它所代表的平方伸展和自由能就失去意义。

## 14.1 什么项负责跟随坐标转动

设 $L(t)$ 是沿物质点给定的连续速度梯度，$D=(L+L^T)/2$，取不可压缩情形 $\operatorname{tr}L=0$。取松弛时间 $\tau>0$、聚合物黏度 $\eta_{\mathrm p}>0$。给定对称正定初值 $A(0)$，采用演化与应力
$$
\dot A=LA+AL^T-\frac{A-I}{\tau},\qquad
\sigma_{\mathrm p}=\frac{\eta_{\mathrm p}}{\tau}(A-I).
$$
这里 $A$ 无量纲；点表示沿同一物质点的时间导数，不包括在不同物质点之间比较。取另一坐标 $x'=Q(t)x+c(t)$，其中 $Q(t)$ 为正交矩阵。速度梯度与构象张量应变成
$$
L'=QLQ^T+\dot Q Q^T,\qquad A'=QAQ^T.
$$
平移速度不影响空间梯度。直接微分 $QAQ^T$，并用 $(\dot Q Q^T)^T=Q\dot Q^T$，得
$$
\dot A'-L'A'-A'L'^T=Q(\dot A-LA-AL^T)Q^T.
$$
右边的松弛项也按同样方式变换，且 $\sigma'_{\mathrm p}=Q\sigma_{\mathrm p}Q^T$。对 $Q Q^T=I$ 求导，见附加的 $\dot Q Q^T$ 反对称，所以 $D'=QDQ^T$，应力功率也不变。这就是这里所说的**客观性**：换观察者后，同一条方程仍成立。仅以普通的 $\dot A$ 代替左边，通常会留下两个多余的坐标转动项。

## 14.2 显式变分公式保住正定性

**定理 14.1（正定性沿时间保留）。** 令 $F(t,s)$ 为 $\partial_t F=L(t)F$、$F(s,s)=I$ 的基解矩阵，则对 $t\ge0$，
$$
A(t)=e^{-t/\tau}F(t,0)A(0)F(t,0)^T+
\frac1\tau\int_0^t e^{-(t-s)/\tau}F(t,s)F(t,s)^T\,ds.
$$
特别地，只要初值对称正定，有限时刻的 $A(t)$ 仍对称正定。

**证明。** 线性方程的唯一性保证 $F(t,s)$ 可逆：若非零初向量在时刻 $t$ 变成零，从零反向解线性方程又只能恒为零。把公式的右端对 $t$ 微分，指数给 $-A/\tau$，两个 $F$ 给 $LA+AL^T$，上限给 $I/\tau$。初值也相符，线性矩阵方程唯一性证明了公式。第一项是正定矩阵的可逆合同变换再乘正数，积分项为半正定，因而总和正定。

## 14.3 伸展能、输入功与松弛耗散

令 $X:Y=\operatorname{tr}(X^TY)$，定义每单位体积的自由能
$$
\Psi(A)=\frac{\eta_{\mathrm p}}{2\tau}
\bigl(\operatorname{tr}A-\log\det A-d\bigr),
$$
其中 $d$ 是矩阵阶数。对每个特征值 $a>0$，$a-\log a-1\ge0$，且只在 $a=1$ 时为零，所以 $\Psi\ge0$，只在平衡 $A=I$ 消失。

**定理 14.2（沿轨道的精确能量账）。** 正定解满足
$$
\frac{d}{dt}\Psi(A)
=\sigma_{\mathrm p}:D
-\frac{\eta_{\mathrm p}}{2\tau^2}
 \operatorname{tr}(A+A^{-1}-2I).
$$
末项的被减量非负，且恰在 $A=I$ 时为零。

**证明。** 用行列式的微分公式，
$\frac{d}{dt}(\operatorname{tr}A-\log\det A)=\operatorname{tr}((I-A^{-1})\dot A)$。
代入演化式，前两项在迹中可循环移动 $A$，变成 $\operatorname{tr}((A-I)(L+L^T))=2(A-I):D$。松弛项含乘积 $(I-A^{-1})(A-I)=A+A^{-1}-2I$。乘回常数便得恒等式；特征值级的 $a+a^{-1}-2=(\sqrt a-1/\sqrt a)^2$ 证明非负。若计入溶剂牛顿应力 $2\eta_{\mathrm s}D$，它的功率 $2\eta_{\mathrm s}\|D\|_{\mathrm F}^2$ 直接耗散，不进入 $\Psi$。

因此自由能在无变形输入时衰减，但有外加形变时可以上升；耗散为正不是所有加载过程中自由能都递减。

## 习题

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 设 $L=\dot Q Q^T$ 是纯转动，$Q(0)=I$。求 $A(t)$。如果初态为平衡，这类运动会产生聚合物应力吗？

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 当 $L=0$ 时，求 $A(t)$ 各特征值，并说明自由能是否会在有限时间突然降到零。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 若 $\|L(t)\|_{\mathrm op}\le M$，用定理 14.1 给出 $A(t)$ 的最小特征值下界，显式写出初值和积分两部分。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 若 $d=2$、$A=\operatorname{diag}(2,1/2)$，算 $\Psi$ 及松弛耗散。$\det A=1$ 意味着已经没有自由能吗？

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 若从 $A(0)=I$ 出发，速度梯度为 $\varepsilon L_1(t)$，求对 $\varepsilon$ 的一阶应力响应，写成前面各章熟悉的卷积形式。

</div>

[本章习题解答](SOLUTIONS.md#第十四章)
