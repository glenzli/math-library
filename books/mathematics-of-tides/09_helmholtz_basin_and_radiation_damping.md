# 第九章　通过窄口接海，整片海盆怎样一同起落

一个短而较宽的海盆通过窄水道与外海相连时，海盆内水面可能近似一起升降。此时主要惯性在窄口里的流动，不在海盆中来回跑的波。海盆升高会推水流回外海，水道中的流量又不会立刻反向，所以仍有共振。接下来分别计算水道损失与向外海离开的波如何改变这项共振，它们并不是同一种耗散。

## 9.1 水道装着惯性，海盆装着水量

用 $S>0$ 表示海盆的自由水面面积，以 $\eta_b(t)$ 表示假定均匀的盆内水位。水道坐标朝盆内增加，截面积 $A(x)>0$，正流量 $q(t)$ 便代表水流入盆内。忽略短水道自身的水面储量，假定 $q$ 沿水道近似相同；水道中的线性减速系数为 $r(x)\ge0$。取
$$
\mathcal I=\int_{\text{水道}}\frac{dx}{A(x)}>0,\qquad
\mathcal D=\int_{\text{水道}}\frac{r(x)}{A(x)}\,dx\ge0 ,
$$
并假定二者有限。把沿水道的 $(\dot q+r(x)q)/A(x)=-g\partial_x\eta$ 积分，并按水量守恒计入盆内蓄量，得到
$$
\mathcal I\dot q+\mathcal Dq=g(\eta_o-\eta_b),\qquad
S\dot\eta_b=q .
\tag{9.1}
$$
$\eta_o(t)$ 是水道外海侧端点的实际水位。这里 $q$ 沿水道的一致性和 $\eta_b$ 的空间均匀性是模型假设，并不是对任意长度、形状的海盆已经推出的结论。

若暂时把 $\eta_o$ 当成外部给定函数，消去 $q$ 得一个 Helmholtz 型振子：
$$
\ddot\eta_b+\frac{\mathcal D}{\mathcal I}\dot\eta_b
+\omega_H^2\eta_b=\omega_H^2\eta_o,\qquad
\omega_H^2=\frac{g}{\mathcal I S}.
\tag{9.2}
$$
$\omega_H$ 是无阻尼固有频率；有阻尼时，某种被观测量的响应峰不必在这个频率。对 (9.1) 的两式分别乘 $q$ 和 $g\eta_b$ 相加，得能量账
$$
E=\tfrac12\mathcal I q^2+\tfrac12 gS\eta_b^2,\qquad
\dot E=g\eta_o q-\mathcal Dq^2 .
\tag{9.3}
$$
这本账把转移的位置说清：海水进入时在提升盆内水面，若没有外部输入，水道阻力只会扣掉能量。

## 9.2 外海的入射波与端点水位不是同一个量

**命题 9.1（外海半直槽给出的辐射项）。** 以第八章的均匀浅水槽 $x<0$ 代表外海，导纳为 $Y>0$。令 $h_i,h_r$ 分别为外海波在口门处的入射和反射水位分量。水位、体积流量接续给
$$
\eta_o=h_i+h_r=2h_i-q/Y,\qquad q=Y(h_i-h_r).
\tag{9.4}
$$
因此把口门水位由波场决定时，盆内方程变成
$$
\mathcal I\dot q+(\mathcal D+g/Y)q+g\eta_b=2g h_i,\qquad
S\dot\eta_b=q .
\tag{9.5}
$$

**证明。** 在外海侧右行分量为 $h_i$、左行为 $h_r$，由 (8.2) 得第二式及波高相加的第一式。消去 $h_r$ 并代回 (9.1)，得到 (9.5)。在 $h_i=0$ 时，外海只承载离开的波 $h_r=-q/Y$，(9.3) 于是给 $\dot E=-(\mathcal D+g/Y)q^2$。其中 $\mathcal Dq^2$ 是水道内损失，$(g/Y)q^2=gY h_r^2$ 是向左的出射能流的大小，并非水在口门无缘无故消耗掉了这份能量。

这个外边界无返波的半直槽能给出简单的实数辐射项。一般外海的口门响应会依赖几何和频率，不必只是一项常阻尼。带辐射阻抗的经典海港模型可对照 [Miles 的等效电路分析](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/abs/resonant-response-of-harbours-an-equivalentcircuit-analysis/96697A2ECAD99C31BDEE32DDA7414721)；含地形非线性的情形见 [Maas 的研究](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/abs/on-the-nonlinear-helmholtz-response-of-almostenclosed-tidal-basins-with-sloping-bottoms/D434ED68477C0E567D0956F35D980AEC)。

## 9.3 反射何时消失

**定理 9.2（谐波入射时的反射与吸收）。** 采用 $e^{-i\sigma t}$（$\sigma>0$），设 $h_i$ 有非零复振幅 $H_i$，定义
$$
Z(\sigma)=\mathcal D+i\left(\frac{g}{\sigma S}-\sigma\mathcal I\right).
$$
则流量振幅 $\widehat q$ 及反射比 $R$ 为
$$
\widehat q=\frac{2g H_i}{Z(\sigma)+g/Y},\qquad
R=\frac{Z(\sigma)-g/Y}{Z(\sigma)+g/Y},
\qquad
1-|R|^2=\frac{4\mathcal D(g/Y)}{|Z(\sigma)+g/Y|^2}.
\tag{9.6}
$$
最后一项是进入模型后在水道耗散的入射能流比例。在 $\sigma=\omega_H$ 时，若 $\mathcal D=g/Y$，则没有反射，入射能流全部由水道损失消去。

**证明。** 由蓄量方程，盆内水位振幅是 $i\widehat q/(\sigma S)$。代回 (9.5) 得 $\widehat q$，再用 (9.4) 的 $H_r=H_i-\widehat q/Y$ 得 $R=H_r/H_i$。分母实部为 $\mathcal D+g/Y>0$；两份复数模平方相减只差 $4\mathcal D(g/Y)$，给出最后一式。水道中的时间平均损失是 $\mathcal D|\widehat q|^2/2$，除以入射能流 $gY|H_i|^2/2$ 恰等于该比例。$\sigma=\omega_H$ 时 $Z=\mathcal D$，于是指定条件使 $R=0$。

反之，即使 $\sigma=\omega_H$，只要 $\mathcal D=0$，仍有 $|R|=1$：水道和海盆此刻可以有不为零的运动，但稳态中没有水道损失，外部每周期的净输入也为零。这里的「反射消失」是给定一维模型对入射波的结论，不是把海盆的水位强行设为外海入射水位。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 用一致单位取 $g=4,\mathcal I=2,S=8,\mathcal D=1/2$。在给定口门水位的模型中求无阻尼固有角频率、阻尼系数，以及在 $\eta_o=0$ 时的能量变化率。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 同一个海盆由两条完全相同的窄水道独立接到相同的给定口门水位。分别对此写 (9.1)，将体积流量合并为总流量，求等效惯性、阻力与固有频率，并说明两股流量之差如何变化。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 取 $g=4,\mathcal I=2,S=8,Y=2$，在 $\sigma=\omega_H$ 取 $\mathcal D=2$。求反射振幅、流量与盆内水位振幅，并核对输入的平均能流确实等于水道损失。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 当 $\mathcal D>0$ 时，求 (9.6) 的吸收比例降为共振值一半的两个正频率。求它们的差及乘积。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 在任意初态后停止入射波，令 $h_i=0$ 且 $Y>0$。证明无论 $\mathcal D$ 是否为零，$q,\eta_b$ 都趋于零，并求 $\int_0^\infty (\mathcal D+g/Y)q(t)^2\,dt$。

</div>
