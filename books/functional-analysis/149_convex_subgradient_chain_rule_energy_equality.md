# 第一百四十九章 凸次微分链式法则与梯度流能量等式

上一章从离散近端步传递出连续耗散不等式。要知道能量是否恰好被速度平方所耗散，需要对非光滑、甚至允许无穷值的凸函数建立链式法则。这不是一般可微函数的链式法则的直接应用：轨道上可能遇到不可微点，次微分也可能是多值的。关键是从次梯度不等式的两个时间方向控制能量差商，使其与速度内积相等，而非预先假定能量可微。

## 149.1 轨道上的可积能量

设 $H$ 为实 Hilbert 空间，$\phi:H\to(-\infty,+\infty]$ 为正常、下半连续凸函数，定义

$$
\partial\phi(z)=\{p\in H:\phi(y)\ge\phi(z)+\langle p,y-z\rangle\ \forall y\in H\}
$$

（$\phi(z)=+\infty$ 时约定次微分为空）。设 $u\in W^{1,2}(a,b;H)$，取其绝对连续连续代表，并设 $p\in L^2(a,b;H)$，满足 $p(t)\in\partial\phi(u(t))$ 几乎处处。

先选取一个有效时刻 $s$，使上述图关系成立。对于几乎所有 $t$，双向次梯度不等式给出

$$
\phi(u(s))+\langle p(s),u(t)-u(s)\rangle
\le\phi(u(t))
\le\phi(u(s))+\langle p(t),u(t)-u(s)\rangle.
$$

$u$ 在闭区间上有界，故 $\phi(u(\cdot))$ 有一个一致的有限下界，且其上界可由 $C_1+C_2\|p(t)\|$ 控制。于是复合函数在几乎处处意义下属于 $L^2(a,b)$。这个步骤避免先假定能量轨道连续。

## 149.2 链式法则

**定理（凸链式法则）。** 上述条件下，$\phi(u(t))$ 对所有 $t\in[a,b]$ 都有限，属于 $W^{1,1}(a,b)$ 的连续代表，并且

$$
\phi(u(t))-\phi(u(s))=\int_s^t\langle p(r),u'(r)\rangle\,dr,
\qquad a\le s\le t\le b.
$$

**证明。** 记 $F(t)=\phi(u(t))$ 的几乎处处有限版本。对 $h>0$ 和几乎所有同时属于定义区间的 $t,t+h$，有

$$
\left\langle p(t),\frac{u(t+h)-u(t)}h\right\rangle
\le\frac{F(t+h)-F(t)}h
\le\left\langle p(t+h),\frac{u(t+h)-u(t)}h\right\rangle.
$$

固定支集包含于 $(a,b)$ 的非负光滑测试函数 $\eta$，乘以上式并积分。$u$ 的前向差商在紧子区间上强收敛到 $u'$ 于 $L^2$：由绝对连续性，差商等于 $h^{-1}\int_0^hu'(t+r)\,dr$，而 $L^2$ 平移连续性配合 Minkowski 积分不等式给出结论。$p(t+h)$ 亦强收敛到 $p(t)$ 于紧子区间 $L^2$。于是由 Cauchy–Schwarz，左右两个积分都收敛到 $\int\eta\langle p,u'\rangle$。

中间积分换元后为 $\int F(t)[\eta(t-h)-\eta(t)]/h\,dt$，极限是 $-\int F\eta'$。因此

$$
-\int_a^b F\eta'=\int_a^b\eta\langle p,u'\rangle.
$$

任意实测试函数可由两个非负光滑测试函数的差表示（选择支集稍大的光滑截断）。故 $F$ 的分布导数为 $\langle p,u'\rangle\in L^1$。一维 Sobolev 基本定理给出 $F$ 的绝对连续代表 $E$，以及该代表的积分恒等式。

还必须证明实际的 $\phi(u(t))$ 与 $E(t)$ 在每一个时刻相同，而非仅几乎处处相等。固定 $t\in[a,b]$，选取趋于 $t$ 的有效时刻 $t_n$，由连续性和下半连续性得到 $\phi(u(t))\le E(t)$，所以实际值有限。

为反向估计，选择以 $t$ 为一个端点、长度 $h_n\downarrow0$ 且位于 $[a,b]$ 的区间 $I_n$。可在 $I_n$ 选取一个有效时刻 $t_n$，满足 $\|p(t_n)\|^2\le2h_n^{-1}\int_{I_n}\|p\|^2$。这是因为满足此界的点占正测度（若积分为零，界几乎处处成立），且图关系与 $F=E$ 在满测度集成立。另一方面，

$$
\|u(t_n)-u(t)\|\le\sqrt{h_n}\left(\int_{I_n}\|u'\|^2\right)^{1/2}.
$$

两式相乘，利用积分的绝对连续性，得 $\|p(t_n)\|\|u(t_n)-u(t)\|\to0$。次梯度不等式

$$
\phi(u(t))\ge E(t_n)+\langle p(t_n),u(t)-u(t_n)\rangle
$$

令 $n\to\infty$ 得 $\phi(u(t))\ge E(t)$。包括两个端点在内的实际值均与代表一致，定理得证。

## 149.3 真实能量耗散

对上一章的次微分流，若 $u'=-p$、$p\in\partial\phi(u)$ 几乎处处，且 $u,p$ 满足链式法则的平方可积假设，则

$$
\phi(u(t))+\int_s^t\|u'(r)\|^2\,dr=\phi(u(s)).
$$

也可等价写为

$$
\phi(u(t))+\frac12\int_s^t\left(\|u'(r)\|^2+\|p(r)\|^2\right)dr
=\phi(u(s)).
$$

此处没有把能量下降不等式直接当成等式。对于初值在 $D(\partial\phi)$ 内的上一章强解，速度有界，故在每个有限时间段上确实满足定理全部假设。更一般的初值需要下一章的正则性证明。

如果外力 $h\in L^2(a,b;H)$ 使得 $u'+p=h$，完全相同的链式法则给出

$$
\phi(u(t))+\int_s^t\|u'\|^2=\phi(u(s))+\int_s^t\langle h,u'\rangle.
$$

再用 Young 不等式可得 $\phi(u(t))+\frac12\int_s^t\|u'\|^2\le\phi(u(s))+\frac12\int_s^t\|h\|^2$。这只是已有强解的能量关系；外力问题的存在性需另行证明。

## 149.4 多值次微分与轨道切向

若 $p_1,p_2\in L^2$ 都是同一 $u$ 的次梯度选择，链式法则说明 $\langle p_1-p_2,u'\rangle=0$ 几乎处处。这解释了在非光滑集合内，切向速度为什么仍可以得到唯一的能量导数。

例如 $H=\mathbb R^2$，$\phi(x,y)=|x|+y^2/2$，$u(t)=(0,e^{-t})$。次微分为 $[-1,1]\times\{e^{-t}\}$，任何可测 $(a(t),e^{-t})$ 且 $|a(t)|\le1$ 都可作为次梯度选择，但只有 $a(t)=0$ 使 $u'+p=0$。所有选择与 $u'$ 的内积都为 $-e^{-2t}$。能量导数唯一并不意味着次微分单值。

## 习题

<div data-mb-exercise="ch149-ex01">

设 $\phi(x)=|x|$，$u(t)=t$ 于 $[-1,1]$，给出次梯度选择并直接验证链式法则；解释为什么不能要求能量处处可微。

</div>

<div data-mb-exercise="ch149-ex02">

设 $C$ 是 Hilbert 空间的非空闭凸集，$\phi=I_C$ 为其指示函数。证明落在 $C$ 内的平方可积速度轨道与任意平方可积法锥选择几乎处处正交。

</div>

<div data-mb-exercise="ch149-ex03">

说明链式法则的平方可积假设不能仅换成 $u$ 绝对连续且次梯度选择 $p$ 可积。取 $\phi(x)=-\sqrt x$ 于 $x\ge0$，否则为 $+\infty$，构造反例，使 $\langle p,u'\rangle$ 不可积。（可取趋向零的一系列三角脉冲。）

</div>

<div data-mb-exercise="ch149-ex04">

对外力方程 $u'+p=h$ 的已有强解，证明精确能量等式 $\phi(u(t))+\frac12\int_s^t(\|u'\|^2+\|p\|^2)=\phi(u(s))+\frac12\int_s^t\|h\|^2$。

</div>

<div data-mb-exercise="ch149-ex05">

对 $H=\mathbb R$、$\phi(x)=|x|$、$u(0)=x_0>0$ 的次微分流，直接计算轨道、耗散积分与能量，验证到达原点后的等式仍成立。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十九章)
