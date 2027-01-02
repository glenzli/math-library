# 第一百二十二章　弱 Poincaré 不等式与扩散半群的方差衰减

上一章将谱隙失败时的能量控制改写为误差相关的弱 Poincaré 准则。本章把这个准则转化为扩散半群方差随时间衰减的速率。在整个实轴上建立相应半群后，可分别得到幂次衰减和拉伸指数衰减，并用尾部试验函数证明这些时间尺度在有界振幅的统一意义下不能改善。

## 122.1 实轴加权扩散的形式构造

设 $\mu(dx)=\rho(x)dx$ 为 $\mathbb R$ 上概率，$\rho$ 连续且处处严格正。定义对称能量形式

$$
\mathcal E(f,g)=\int_\mathbb R f'g'\,d\mu,\qquad
D(\mathcal E)=\{f\in L^2(\mu):f\text{ has a locally absolutely continuous representative},\ f'\in L^2(\mu)\}.
$$

（复空间可在第二变量加共轭；本章以实函数为主。）在任意紧区间，$\rho$ 有一致正下界和有限上界。因此形式范数 Cauchy 列同时在局部普通 $H^1$ 中 Cauchy，而全局 $L^2(\mu)$ 函数与导数极限与局部极限相符，证明形式闭合。它稠密，因为光滑紧支撑函数在 $L^2(\mu)$ 中稠密；亦可先截断至紧区间，再局部磨光，利用 $\rho$ 在紧区间的上下界得出此稠密性。

由闭非负对称形式的表示定理（第108章已使用同一 Hilbert 形式机制），存在非负自伴算子 $A$ 对应于 $\mathcal E$，并由谱定理定义

$$
P_t=e^{-tA}.
$$

在 $\rho$ 光滑处，形式对应的扩散生成元为 $-A f=\rho^{-1}(\rho f')'$，这里实际使用的是形式与谱半群，不强行要求密度处处可微。

我们核对所需的概率性质。对 $\lambda>0$，预解 $J_\lambda=(I+\lambda A)^{-1}$ 是下列严格凸问题的唯一极小点：

$$
J_\lambda f=\arg\min_{v\in D(\mathcal E)}
\{\|v-f\|_2^2+\lambda\mathcal E(v,v)\}.
$$

若常数 $a\le f\le b$ 几乎处处，截断极小点至 $[a,b]$ 后，$L^2$ 项不增、能量不增（绝对连续函数的截断斜率只可能变为零或保持原值），故由唯一性极小点也落在 $[a,b]$。谱定理给 $P_t=\lim_{n\to\infty}J_{t/n}^{\,n}$ 强收敛于 $L^2$，闭的区间约束传递到极限。所以 $P_t$ 保持有界函数上下界，且不增加振幅。常函数 $1$ 属于形式域，能量为零，因而属于 $D(A)$ 且 $A1=0$；自伴性给 $\mu P_t f=\mu f$。这就得到下一节要用的均值和振幅守恒控制。

## 122.2 方差耗散与弱谱隙

对有界 $f$，令 $g=f-\mu f$，$O=\operatorname{Osc}(f)$，$V(t)=\|P_tg\|_2^2=\operatorname{Var}_\mu(P_tf)$。$O=0$ 时恒为零，以下设 $O>0$。谱定理保证 $P_tg\in D(\mathcal E)$ 对 $t>0$，并给

$$
V'(t)=-2\mathcal E(P_tg,P_tg).
$$

证明是令 $\sigma_g$ 为 $g$ 的有限谱测度，则 $V=\int_0^\infty e^{-2t\lambda}d\sigma_g(\lambda)$，在任意正时间紧区间可用有界支配微分；所得 $-2\int\lambda e^{-2t\lambda}d\sigma_g$ 即能量。若 $V$ 变为零，半群律保证之后持续零。

设弱 Poincaré 的一个正的有限系数为 $\beta(\varepsilon)>0$，于是

$$
V(t)\le\beta(\varepsilon)\mathcal E(P_tg,P_tg)+\varepsilon O^2.
$$

置 $v(t)=V(t)/O^2\in[0,1/4]$。当 $v(t)>0$，选择 $\varepsilon=v(t)/2$（在 $(0,1/8]$），得到

$$
v'(t)\le -\frac{v(t)}{\beta(v(t)/2)}.
$$

这个自治微分不等式把空间中的弱谱隙转换成时间衰减。下文只在 $\varepsilon\le1/8$ 范围使用正上界；适当扩大常数可将上一章的小参数量级延伸至该紧范围。

## 122.3 两种上界

**命题（幂次衰减）。** 若 $\beta(\varepsilon)\le C\varepsilon^{-\gamma}$、$\gamma>0$，则存在常数 $C'$，使

$$
V(t)\le C' O^2(1+t)^{-1/\gamma}.
$$

**证明。** 代入微分不等式，$v'\le-cv^{1+\gamma}$，$c=1/(C2^\gamma)$。在 $v>0$ 处有 $(v^{-\gamma})'\ge c\gamma$，从正时间积分后令初时刻趋零（由半群强连续性，$v(0)\le1/4$），即得 $v(t)\le(v(0)^{-\gamma}+c\gamma t)^{-1/\gamma}$。若某时刻归零，则之后不等式也成立。

**命题（拉伸指数衰减）。** 若 $\beta(\varepsilon)\le C[\log(C_0/\varepsilon)]^\gamma$、$\gamma>0$、$C_0\ge1$，则

$$
V(t)\le C_1 O^2\exp(-c_1 t^{1/(1+\gamma)}).
$$

**证明。** 令 $w(t)=\log(2C_0/v(t))>0$，则 $w'=-v'/v\ge 1/(C w^\gamma)$。所以 $(w^{1+\gamma})'\ge(\gamma+1)/C$，积分得到 $w(t)\ge c t^{1/(1+\gamma)}$；利用 $v=2C_0e^{-w}$ 即得结论，并如上处理零方差时刻。

对于第121章的幂尾密度 $\rho_\kappa$，$\gamma=2/(\kappa-1)$，故有

$$
\operatorname{Var}_\mu(P_tf)\le C_\kappa O^2(1+t)^{-(\kappa-1)/2}.
$$

对 $0<\alpha<1$ 的拉伸指数密度 $\rho_\alpha$，$\gamma=2(1-\alpha)/\alpha$，故

$$
\operatorname{Var}_\mu(P_tf)\le C_\alpha O^2\exp(-c_\alpha t^{\alpha/(2-\alpha)}).
$$

两种衰减都是对所有有界输入振幅的统一上界，不要求输入本身具有有限的导数能量。若普通 Poincaré 常数有限，则直接由 $V'\le-2V/C_P$ 给指数率，不需引入弱准则。

## 122.4 统一时间尺度的下界

前面上界是从弱 Poincaré 率推出的；为了验证真正的时间尺度，需要一个不依赖该上界推导的反向证据。固定 $x>m$，使用上一章尾部函数 $f_x$，振幅一、能量 $1/W(x)$、方差至少 $V_+(x)/2$。令 $g_x=f_x-\mu f_x$。谱测度 $\sigma_{g_x}$ 的总质量为 $\|g_x\|_2^2>0$，且其第一矩为 $\mathcal E(g_x,g_x)=1/W(x)$。对归一化谱概率应用 Jensen（$e^{-2t\lambda}$ 为凸函数），得

$$
\begin{aligned}
\operatorname{Var}_\mu(P_tf_x)
&=\int e^{-2t\lambda}d\sigma_{g_x}(\lambda)\\
&\ge\|g_x\|_2^2\exp\left(-\frac{2t\mathcal E(g_x,g_x)}{\|g_x\|_2^2}\right)
\ge\frac{V_+(x)}2\exp\left(-\frac{4t}{V_+(x)W(x)}\right).
\end{aligned}
$$

对全部振幅至多一的输入定义

$$
D(t)=\sup_{\operatorname{Osc}(f)\le1}\operatorname{Var}_\mu(P_tf),
$$

其中取所有有界平方可积实函数，所以上式为任意 $x>m$ 的一个下界。

对幂尾族，$V_+(x)\asymp x^{1-\kappa}$、$V_+(x)W(x)\asymp x^2$ 当 $x\to\infty$。在 $t\ge1$ 选择 $x$ 与 $\sqrt t$ 同阶（并保持 $x$ 不太小），指数因子具有正的统一下界，得

$$
D(t)\ge c_\kappa(1+t)^{-(\kappa-1)/2}.
$$

结合上界可知 $D(t)$ 的幂次严格确定。对于拉伸指数族 $0<\alpha<1$，有 $V_+(x)\asymp x^{1-\alpha}e^{-x^\alpha}$、$VW\asymp x^{2-2\alpha}$。在 $t\ge1$ 选择 $x$ 与 $t^{1/(2-\alpha)}$ 同阶，则 $x^\alpha$ 与 $t/x^{2-2\alpha}$ 都与 $t^{\alpha/(2-\alpha)}$ 同阶。于是

$$
D(t)\ge c_\alpha\exp(-C_\alpha t^{\alpha/(2-\alpha)}).
$$

结合上界得到指数内的幂次锐性，但不声称正负指数常数完全相等。下界用的试验函数可以随 $t$ 改变；它说明的是统一振幅到方差的算子衰减，而不是每个固定函数都必须以相同速度衰减。普通谱隙不存在时，仍然可以在此受限初值类上获得有精确指数意义的衰减规律。

## 习题

<div data-mb-exercise="ch122-ex01">

由预解极小问题证明 $P_t$ 不增加振幅并保持均值；说明为何只需验证每个预解保留区间约束。

</div>

<div data-mb-exercise="ch122-ex02">

给出幂次弱 Poincaré 的方差衰减微分不等式的完整积分，写出依赖初始归一化方差 $v(0)$ 的界。

</div>

<div data-mb-exercise="ch122-ex03">

对 $\kappa=2$ 的幂尾扩散，求方差上、下衰减量级；对 $\kappa=5$ 再求相应量级。

</div>

<div data-mb-exercise="ch122-ex04">

对 $\alpha=1/2$ 的拉伸指数扩散，计算弱 Poincaré 对数幂次、方差衰减的拉伸指数，以及下界试验位置 $x(t)$ 的正确尺度。

</div>

<div data-mb-exercise="ch122-ex05">

从谱测度 Jensen 证明第4节的尾部方差下界，解释为何这个反向论证只能证明统一振幅类的锐性，而非所有固定函数的衰减下界。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十二章)
