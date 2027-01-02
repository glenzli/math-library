# 第一百二十二章　弱 Poincaré 不等式与扩散半群的方差衰减

本章在实轴上构造加权 Dirichlet 形式对应的扩散半群，研究弱 Poincaré 不等式蕴含的方差衰减估计。对幂尾分布与拉伸指数分布分别推导幂次衰减和拉伸指数衰减，再由尾部测试函数及谱测度的 Jensen 不等式建立相应的下界。

## 122.1 实轴上加权 Dirichlet 形式与扩散半群

设 $\mu(dx)=\rho(x)dx$ 为 $\mathbb R$ 上的概率测度，$\rho$ 连续且处处严格正。定义对称能量形式

$$
\mathcal E(f,g)=\int_\mathbb R f'g'\,d\mu,\qquad
D(\mathcal E)=\{f\in L^2(\mu):f\text{ has a locally absolutely continuous representative},\ f'\in L^2(\mu)\}.
$$

（复空间可对第二个变量取共轭；本章主要讨论实值函数。）在任意紧区间，$\rho$ 有严格正的统一下界和有限上界。因此关于形式范数的 Cauchy 列同时在局部的 $H^1$ 中为 Cauchy 列，全局 $L^2(\mu)$ 中函数和导数各有极限；在每个紧区间两极限与 $H^1$ 极限相符。取逐渐扩大的紧区间，即得到局部绝对连续代表及其弱导数，且该导数属于全局 $L^2(\mu)$，故该形式闭合。其定义域稠密，因为光滑紧支撑函数在 $L^2(\mu)$ 中稠密；亦可先截断至紧区间，再局部光滑卷积逼近，利用 $\rho$ 在紧区间的上下界得出此稠密性。

由闭非负对称形式的表示定理（第108章已使用相应的 Hilbert 空间形式表示定理），存在非负自伴算子 $A$ 对应于 $\mathcal E$，并由谱定理定义

$$
P_t=e^{-tA}.
$$

在 $\rho$ 光滑的开区间内，对生成元定义域中的函数，上述形式通过内部光滑紧支撑测试对应的分布表达式为 $-A f=\rho^{-1}(\rho f')'$，下文采用闭形式定义的谱半群，无须假定密度处处可微。

下面证明该半群具有 Markov 性质及不变测度。对 $\lambda>0$，预解 $J_\lambda=(I+\lambda A)^{-1}$ 是下列严格凸问题的唯一极小解（其一阶变分条件为 $\langle v-f,h\rangle+\lambda\mathcal E(v,h)=0$ 对一切形式域中的 $h$ 成立，等价于 $v\in D(A)$ 且 $(I+\lambda A)v=f$）：

$$
J_\lambda f=\arg\min_{v\in D(\mathcal E)}
\{\|v-f\|_2^2+\lambda\mathcal E(v,v)\}.
$$

若常数 $a\le f\le b$ 几乎处处，将极小解截断至 $[a,b]$ 后，$L^2$ 项不增、能量不增（绝对连续函数经截断后所得函数的导数几乎处处为零或等于原导数），故由唯一性可知极小解的值亦位于 $[a,b]$。对 $t>0$，由谱定理得 $P_t=\lim_{n\to\infty}J_{t/n}^{\,n}$ 在 $L^2$ 中强收敛，区间约束定义的集合闭，约束因而传递至极限；$t=0$ 时 $P_0$ 为恒等算子。因此 $P_t$ 保持有界函数上下界，且不增加振幅。常函数 $1$ 属于形式域，且 $\mathcal E(1,h)=0$ 对任意形式域中的 $h$ 成立，由形式表示定理可知其属于 $D(A)$ 且 $A1=0$；由自伴性得 $\mu P_t f=\mu f$。因此该半群保持均值且不增加振幅。

## 122.2 方差耗散的微分不等式

对有界 $f$，令 $g=f-\mu f$，$O=\operatorname{Osc}(f)$，$V(t)=\|P_tg\|_2^2=\operatorname{Var}_\mu(P_tf)$。$O=0$ 时方差恒为零，以下设 $O>0$。由谱定理， $P_tg\in D(\mathcal E)$ 当 $t>0$ 时成立，并且

$$
V'(t)=-2\mathcal E(P_tg,P_tg).
$$

令 $\sigma_g$ 为 $g$ 的有限谱测度，则 $V=\int_0^\infty e^{-2t\lambda}d\sigma_g(\lambda)$，在任意正时间紧区间可由支配收敛定理在积分号下求导；所得 $-2\int\lambda e^{-2t\lambda}d\sigma_g$ 为能量的负二倍。若 $V$ 在某时刻为零，由半群律，此后恒为零。

对每个 $0<\varepsilon\le1/8$，设弱 Poincaré 不等式有一个有限正系数 $\beta(\varepsilon)>0$，于是

$$
V(t)\le\beta(\varepsilon)\mathcal E(P_tg,P_tg)+\varepsilon O^2.
$$

置 $v(t)=V(t)/O^2\in[0,1/4]$。当 $v(t)>0$，选择 $\varepsilon=v(t)/2$（在 $(0,1/8]$），得到

$$
v'(t)\le -\frac{v(t)}{\beta(v(t)/2)}.
$$

这个自治微分不等式将空间的弱 Poincaré 不等式转化为时间方向的方差衰减上界。下文只在 $\varepsilon\le1/8$ 范围使用正上界；由于最优系数关于误差非增，可取一个正的有限大于最优系数的上界函数，并通过扩大常数将上一章小参数的量级上界延伸至整个所需范围。

## 122.3 幂次与拉伸指数方差衰减上界

**命题（幂次衰减）。** 若 $\beta(\varepsilon)\le C\varepsilon^{-\gamma}$ 对 $0<\varepsilon\le1/8$ 成立，$C>0$、$\gamma>0$，则存在常数 $C'$，使

$$
V(t)\le C' O^2(1+t)^{-1/\gamma}.
$$

**证明。** 代入微分不等式，$v'\le-cv^{1+\gamma}$，$c=1/(C2^\gamma)$。若 $v(t)>0$，由 $v$ 非增，在 $[0,t]$ 皆为正；因此有 $(v^{-\gamma})'\ge c\gamma$，从正的初始时刻积分后令其趋于零（由半群强连续性，$v(0)\le1/4$），即得 $v(t)\le(v(0)^{-\gamma}+c\gamma t)^{-1/\gamma}$。若某时刻等于零，则之后不等式也成立。

**命题（拉伸指数衰减）。** 若 $\beta(\varepsilon)\le C[\log(C_0/\varepsilon)]^\gamma$ 对 $0<\varepsilon\le1/8$ 成立，$C>0$、$\gamma>0$、$C_0\ge1$，则

$$
V(t)\le C_1 O^2\exp(-c_1 t^{1/(1+\gamma)}).
$$

**证明。** 当 $v(t)>0$ 时，令 $w(t)=\log(2C_0/v(t))>0$，则 $w'=-v'/v\ge 1/(C w^\gamma)$。故 $(w^{1+\gamma})'\ge(\gamma+1)/C$，积分得到 $w(t)\ge c t^{1/(1+\gamma)}$；利用 $v=2C_0e^{-w}$ 即得结论，若方差在某时刻为零，同样直接得到结论。

对于第121章的幂尾密度 $\rho_\kappa$，$\gamma=2/(\kappa-1)$，故有

$$
\operatorname{Var}_\mu(P_tf)\le C_\kappa O^2(1+t)^{-(\kappa-1)/2}.
$$

对 $0<\alpha<1$ 的拉伸指数密度 $\rho_\alpha$，$\gamma=2(1-\alpha)/\alpha$，故

$$
\operatorname{Var}_\mu(P_tf)\le C_\alpha O^2\exp(-c_\alpha t^{\alpha/(2-\alpha)}).
$$

两种衰减都是以所有有界初值的振幅表示的统一上界，不要求初值本身具有有限的导数能量。若存在有限正的普通 Poincaré 常数 $C_P$，则直接由 $V'\le-2V/C_P$ 导出指数衰减上界，无须使用弱 Poincaré 不等式。

## 122.4 统一振幅类的方差衰减下界

为确定统一方差衰减的最优阶，需要给出相应的下界。固定 $x>m$ 并记 $W(x)=W_+(x)$，取上一章的尾区测试函数 $f_x$，振幅一、能量 $1/W(x)$、方差至少 $V_+(x)/2$。令 $g_x=f_x-\mu f_x$。谱测度 $\sigma_{g_x}$ 的总质量为 $\|g_x\|_2^2>0$，且其第一矩为 $\mathcal E(g_x,g_x)=1/W(x)$。对归一化的谱概率测度应用 Jensen 不等式（$e^{-2t\lambda}$ 为凸函数），得

$$
\begin{aligned}
\operatorname{Var}_\mu(P_tf_x)
&=\int e^{-2t\lambda}d\sigma_{g_x}(\lambda)\\
&\ge\|g_x\|_2^2\exp\left(-\frac{2t\mathcal E(g_x,g_x)}{\|g_x\|_2^2}\right)
\ge\frac{V_+(x)}2\exp\left(-\frac{4t}{V_+(x)W(x)}\right).
\end{aligned}
$$

对所有振幅不超过一的初值定义

$$
D(t)=\sup_{\operatorname{Osc}(f)\le1}\operatorname{Var}_\mu(P_tf),
$$

其中取所有有界平方可积实值函数，所以前式对任意 $x>m$ 均给出下界。

对幂尾族，$V_+(x)\asymp x^{1-\kappa}$、$V_+(x)W(x)\asymp x^2$ 当 $x\to\infty$。在 $t\ge1$ 选择 $x$ 与 $\sqrt t$ 同阶（且使 $x$ 位于相应渐近估计适用的范围内），指数因子具有正的统一下界，且尾质量与 $t^{-(\kappa-1)/2}$ 同阶，得

$$
D(t)\ge c_\kappa(1+t)^{-(\kappa-1)/2}.
$$

结合上界可知 $D(t)$ 的衰减幂次达到最优阶。对于拉伸指数族 $0<\alpha<1$，有 $V_+(x)\asymp x^{1-\alpha}e^{-x^\alpha}$、$VW\asymp x^{2-2\alpha}$。在 $t\ge1$ 选择 $x$ 与 $t^{1/(2-\alpha)}$ 同阶，则 $x^\alpha$ 与 $t/x^{2-2\alpha}$ 都与 $t^{\alpha/(2-\alpha)}$ 同阶，且 $x^{1-\alpha}$ 在所选 $x$ 上具有严格正的统一下界。于是

$$
D(t)\ge c_\alpha\exp(-C_\alpha t^{\alpha/(2-\alpha)}).
$$

结合上界得到指数函数内时间幂次的最优性，但并未确定指数中的最优乘法常数。下界用的测试函数可以随 $t$ 改变；结论确定的是给定振幅类上方差衰减的统一速率，并非每个固定函数的实际衰减速率。

## 122.5 习题

<div data-mb-exercise="ch122-ex01">

由预解算子的变分刻画证明 $P_t$ 不增加振幅并保持均值；说明为何只需验证每个预解保持区间约束。

</div>

<div data-mb-exercise="ch122-ex02">

给出幂次弱 Poincaré 的方差衰减微分不等式的完整积分，写出依赖初始归一化方差 $v(0)$ 的界。

</div>

<div data-mb-exercise="ch122-ex03">

对 $\kappa=2$ 的幂尾扩散，确定给定振幅类方差的双侧衰减阶；对 $\kappa=5$ 求相应的双侧估计。

</div>

<div data-mb-exercise="ch122-ex04">

对 $\alpha=1/2$ 的拉伸指数扩散，计算弱 Poincaré 对数幂次、方差衰减的拉伸指数，以及下界测试函数的截断位置 $x(t)$ 的渐近阶。

</div>

<div data-mb-exercise="ch122-ex05">

对谱测度应用 Jensen 不等式 证明第4节的尾部方差下界，解释为何这个反向论证只能证明给定振幅类中统一上界的最优阶，而非所有固定函数的衰减下界。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十二章)
