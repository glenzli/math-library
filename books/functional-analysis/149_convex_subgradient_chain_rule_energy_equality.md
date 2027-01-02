# 第一百四十九章 凸次微分链式法则与梯度流能量等式

上一章由离散近端点迭代得到连续耗散不等式。为建立速度平方与能量下降之间的等式，需对非光滑、甚至允许取正无穷值的凸函数建立链式法则。通常的可微函数链式法则不能直接应用：轨道可能经过函数的不可微点，次微分也可能是多值的。以下由双向次梯度不等式估计能量差商，从而识别能量的弱导数。

## 149.1 轨道上的可积能量

设 $H$ 为实 Hilbert 空间，$\phi:H\to(-\infty,+\infty]$ 为正常、下半连续凸函数，定义

$$
\partial\phi(z)=\{p\in H:\phi(y)\ge\phi(z)+\langle p,y-z\rangle\ \forall y\in H\}
$$

（$\phi(z)=+\infty$ 时约定次微分为空）。设 $u\in W^{1,2}(a,b;H)$，取其绝对连续连续代表，并设 $p\in L^2(a,b;H)$，满足 $p(t)\in\partial\phi(u(t))$ 几乎处处。

选取一个满足图归属的时刻 $s$，使上述关系成立。对几乎处处的 $t$，分别应用两时刻的次梯度不等式，得

$$
\phi(u(s))+\langle p(s),u(t)-u(s)\rangle
\le\phi(u(t))
\le\phi(u(s))+\langle p(t),u(t)-u(s)\rangle.
$$

$u$ 在闭区间上有界，故 $\phi(u(\cdot))$ 有一个一致的有限下界，且其上界可由 $C_1+C_2\|p(t)\|$ 控制。于是复合函数在几乎处处意义下属于 $L^2(a,b)$。这个步骤避免先假定能量轨道连续。

## 149.2 链式法则

**定理（凸链式法则）。** 在上述假设下，$\phi(u(t))$ 对所有 $t\in[a,b]$ 均为有限值，为 $W^{1,1}(a,b)$ 函数的绝对连续代表，并且

$$
\phi(u(t))-\phi(u(s))=\int_s^t\langle p(r),u'(r)\rangle\,dr,
\qquad a\le s\le t\le b.
$$

**证明。** 记 $F(t)=\phi(u(t))$ 的几乎处处有限代表。对任意 $h>0$ 与几乎处处的 $t,t+h$（二者均属于定义区间），有

$$
\left\langle p(t),\frac{u(t+h)-u(t)}h\right\rangle
\le\frac{F(t+h)-F(t)}h
\le\left\langle p(t+h),\frac{u(t+h)-u(t)}h\right\rangle.
$$

固定支撑包含于 $(a,b)$ 的非负光滑测试函数 $\eta$，乘上述不等式三端并积分。$u$ 的前向差商在紧子区间上强收敛到 $u'$ 于 $L^2$：由绝对连续性，差商等于 $h^{-1}\int_0^hu'(t+r)\,dr$，而 $L^2$ 平移连续性与 Minkowski 积分不等式共同给出该结论。$p(t+h)$ 亦强收敛于 $p(t)$ 在紧子区间的 $L^2$ 中。由 Cauchy–Schwarz 不等式，左右两个积分均收敛于 $\int\eta\langle p,u'\rangle$。

中间积分经变量代换可写为 $\int F(t)[\eta(t-h)-\eta(t)]/h\,dt$，极限为 $-\int F\eta'$。因此

$$
-\int_a^b F\eta'=\int_a^b\eta\langle p,u'\rangle.
$$

任意实测试函数可表示为两个非负光滑测试函数的差（选取具有稍大支撑的光滑截断）。故 $F$ 的分布导数为 $\langle p,u'\rangle\in L^1$。一维 Sobolev 基本定理保证 $F$ 存在绝对连续代表 $E$，以及该代表的积分恒等式。

余下证明实际函数值 $\phi(u(t))$ 与 $E(t)$ 逐时刻一致，而非仅几乎处处相等。固定 $t\in[a,b]$，取趋于 $t$ 且满足图归属及代表一致性的时刻 $t_n$，由连续性和下半连续性得到 $\phi(u(t))\le E(t)$，从而实际函数值有限。

为证反向不等式，选择以 $t$ 为一个端点、长度 $h_n\downarrow0$ 且位于 $[a,b]$ 的区间 $I_n$。可在 $I_n$ 选取一个满足相应图归属及函数值一致性的时刻 $t_n$，满足 $\|p(t_n)\|^2\le2h_n^{-1}\int_{I_n}\|p\|^2$。存在性源于满足该估计的点集具有正测度（若积分为零，界几乎处处成立），而图关系与 $F=E$ 几乎处处成立。另一方面，

$$
\|u(t_n)-u(t)\|\le\sqrt{h_n}\left(\int_{I_n}\|u'\|^2\right)^{1/2}.
$$

将两估计相乘，利用积分的绝对连续性，得 $\|p(t_n)\|\|u(t_n)-u(t)\|\to0$。再由次梯度不等式得

$$
\phi(u(t))\ge E(t_n)+\langle p(t_n),u(t)-u(t_n)\rangle
$$

令 $n\to\infty$ 得 $\phi(u(t))\ge E(t)$。包括两个端点在内的实际函数值均与绝对连续代表一致，定理得证。

## 149.3 真实能量耗散

对上一章的次微分流，若 $u'=-p$、$p\in\partial\phi(u)$ 几乎处处，且 $u,p$ 满足凸链式法则的平方可积假设，则

$$
\phi(u(t))+\int_s^t\|u'(r)\|^2\,dr=\phi(u(s)).
$$

等价地，

$$
\phi(u(t))+\frac12\int_s^t\left(\|u'(r)\|^2+\|p(r)\|^2\right)dr
=\phi(u(s)).
$$

由已证链式法则得到耗散等式。对于初值在 $D(\partial\phi)$ 内的前章构造的强解，速度有界，故在每个有界时间区间上满足定理全部假设。定义域闭包内的一般初值的正则性将在下一章讨论。

若外力 $h\in L^2(a,b;H)$ 满足 $u'+p=h$，由同一链式法则得

$$
\phi(u(t))+\int_s^t\|u'\|^2=\phi(u(s))+\int_s^t\langle h,u'\rangle.
$$

再应用 Young 不等式可得 $\phi(u(t))+\frac12\int_s^t\|u'\|^2\le\phi(u(s))+\frac12\int_s^t\|h\|^2$。此式为给定具有相应正则性的强解的能量估计；外力方程的存在性需另行研究。

## 149.4 多值次微分与轨道切向

若 $p_1,p_2\in L^2$ 均为同一 $u$ 的次梯度选择，由链式法则可得 $\langle p_1-p_2,u'\rangle=0$ 几乎处处。因此沿同一轨道的次梯度选择虽可不同，其与速度的内积却几乎处处一致。

例如 $H=\mathbb R^2$，$\phi(x,y)=|x|+y^2/2$，$u(t)=(0,e^{-t})$。次微分为 $[-1,1]\times\{e^{-t}\}$，任意可测向量 $(a(t),e^{-t})$ 且 $|a(t)|\le1$ 均可作为次梯度选择，但仅当 $a(t)=0$ 时满足 $u'+p=0$。所有选择与 $u'$ 的内积都为 $-e^{-2t}$。能量导数的唯一性不蕴含次微分单值性。

## 习题

<div data-mb-exercise="ch149-ex01">

设 $\phi(x)=|x|$，$u(t)=t$ 于 $[-1,1]$，构造次梯度选择并验证链式法则；说明为何不能要求能量处处可微。

</div>

<div data-mb-exercise="ch149-ex02">

设 $C$ 是 Hilbert 空间的非空闭凸集，$\phi=I_C$ 为其示性函数。证明取值于 $C$ 且具有平方可积速度的轨道与任意平方可积法锥选择几乎处处正交。

</div>

<div data-mb-exercise="ch149-ex03">

构造反例说明不能仅假定 $u$ 绝对连续且次梯度选择 $p$ 可积。取 $\phi(x)=-\sqrt x$ 于 $x\ge0$，否则为 $+\infty$，要求反例中 $\langle p,u'\rangle$ 不可积。（可考虑峰值趋于零的三角形分段线性脉冲。）

</div>

<div data-mb-exercise="ch149-ex04">

对外力方程 $u'+p=h$ 的已有强解，证明精确能量等式 $\phi(u(t))+\frac12\int_s^t(\|u'\|^2+\|p\|^2)=\phi(u(s))+\frac12\int_s^t\|h\|^2$。

</div>

<div data-mb-exercise="ch149-ex05">

对 $H=\mathbb R$、$\phi(x)=|x|$、$u(0)=x_0>0$ 的次微分流，直接计算轨道、耗散积分与能量，验证轨道到达原点前后能量等式均成立。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十九章)
