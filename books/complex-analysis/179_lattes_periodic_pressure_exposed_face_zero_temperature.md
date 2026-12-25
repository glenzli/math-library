# 第一百七十九章 Lattès 周期轨道压力、暴露面与大倾斜选择

前章将速率函数的有限域准确确定为旋转向量集，并证明周期轨道平均实际稠密于其中。本章从环面周期格网建立周期点指数和与原压力的定量比较。接着研究当倾斜参数沿固定方向趋无穷时，压力如何逼近最大不变平均、倾斜均值怎样靠近对应暴露面，以及该面上的哪些旋转向量由大倾斜极限选择。

## 179.1 两套周期格网的精确积分比较

保持第178章记号，$D=|c|^2>1$、$\rho=|c|^{-1}$。定义环面上的两个有限子群

$$
G_n^+=\{[\zeta]:(c^n-1)\zeta\in\Lambda\},\qquad
G_n^-=\{[\zeta]:(c^n+1)\zeta\in\Lambda\}.
$$

由于 $(c^n\mp1)\Lambda\subset\Lambda$ 且 $c^n\mp1\ne0$，各格网基于子格放大和商格指数公式，大小分别为 $|c^n-1|^2$ 和 $|c^n+1|^2$。其元素在投影后都是 $T^n$ 的不动点，第二套是经符号取负后再投影的不动点。

选一个以0为中心的半开基本平行四边形 $Q_\Lambda$（边界可选任一一致的半开规则），令 $R_\Lambda=\sup_{\zeta\in Q_\Lambda}|\zeta|<\infty$。对于任一符号，缩放平行四边形 $(c^n\mp1)^{-1}Q_\Lambda$ 的格平移给细格基本区域，它们在原环面上由对应格网索引划分，面积均为原环面面积除以该格网大小。除零测边界外，每个点有唯一格网代表 $g$ 和区域内偏移；偏移长度至多

$$
R_\Lambda/|c^n\mp1|\le R_\Lambda\rho^n/(1-\rho).
$$

从格网点到其基本区域中的任意点，应用和上一章周期闭合相同的正向增长估计，得到相应 $S_n f$ 之差范数至多
$C_2=L_f R_\Lambda\rho/(1-\rho)^2$，与 $n$ 无关。定义格网归一化指数和

$$
W_n^\pm(t)=\frac1{|G_n^\pm|}\sum_{g\in G_n^\pm}
\exp(\langle t,S_n f(\pi g)\rangle).
$$

因为 $\mu$ 是环面归一面积推前，在每个等面积区域上积分，利用指数观测的上述偏差，即有

$$
\boxed{e^{-C_2\|t\|} W_n^\pm(t)
\le Z_n(t)\le e^{C_2\|t\|} W_n^\pm(t).}
$$

此处 $Z_n(t)=\int e^{\langle t,S_n f\rangle}d\mu$ 为原有限轨道指数矩。这不是简单套用连续函数的格网等分布，因为被积函数也依赖轨道长度 $n$、其 Lipschitz 常数可随 $n$ 增长；误差控制来自每个基本区域的完整轨道和振荡一致有界。

## 179.2 球面不同周期点的归一化压力

记 $F_n=\{p\in X:T^n p=p\}$（不同点，不计重）。由 $\pi$ 是符号商，$T^n\pi[\zeta]=\pi[\zeta]$ 当且仅当 $[c^n\zeta]=[\zeta]$ 或 $[c^n\zeta]=[-\zeta]$，故 $F_n=\pi(G_n^+\cup G_n^-)$。在两个格网分别列出的索引集中，每个球面不动点至少出现一次，至多出现四次：符号商的每个纤维至多有两个环面点，而每个点最多属于两套格网。

定义两个格网合计的归一化指数和

$$
\widetilde W_n(t)=\frac{|G_n^+|W_n^+(t)+|G_n^-|W_n^-(t)}
{|G_n^+|+|G_n^-|},
$$

及不同球面不动点的归一化指数和

$$
W_n(t)=\frac1{|F_n|}\sum_{p\in F_n}e^{\langle t,S_n f(p)\rangle}.
$$

对于正权重，每点重复次数在1到4之间，故 $\widetilde W_n(t)/W_n(t)$ 在 $[1/4,4]$ 内（分子总和与分母总点数分别比较）。第1节的共同乘法界也适用于 $\widetilde W_n$，所以

$$
\boxed{|\log W_n(t)-\log Z_n(t)|\le C_2\|t\|+\log4.}
$$

对每个固定实 $t$，除以 $n$ 并取极限，得

$$
\Lambda(t)=\lim_{n\to\infty}\frac1n\log W_n(t).
$$

若不除周期点数而直接对不同点求指数和，极限则为 $\Lambda(t)+\log D$，因为
$|G_n^+|+|G_n^-|=2(D^n+1)$，而 $|F_n|$ 与这一数量相差最多因子4（第163章另有精确点数 $D^n+1$）。上式因此还说明归一化与未归一化压力的差别。这些周期点是满足 $T^n p=p$ 的全部点，含最小周期整除 $n$ 的点；不等同于恰最小周期为 $n$ 的集合。

## 179.3 大参数射线与暴露面的速率最小值

令 $t\in\mathbb R^d$ 为固定方向，$\beta(t)=\max_{a\in\mathcal R_f}\langle t,a\rangle$，定义暴露面

$$
\mathcal F_t=\{a\in\mathcal R_f:\langle t,a\rangle=\beta(t)\}.
$$

它非空且紧凸。若 $t$ 在观测的退化方向上，这个面可能是整个旋转集，而不是低维真面。第178章给有限域恰为 $\mathcal R_f$、$0\le I\le\log D$；因 $I$ 下半连续，存在

$$
\iota_t=\min_{a\in\mathcal F_t}I(a)\in[0,\log D].
$$

压力和速率的双对偶可以在此直接证明，而无须另假设反射面上的可微性。对任意参数 $u$ 和斜率 $a$，由速率定义有 $\langle u,a\rangle-I(a)\le\Lambda(u)$。反向取 $a=\nabla\Lambda(u)$，凸性的切线不等式给 $I(a)=\langle u,a\rangle-\Lambda(u)$，所以

$$
\Lambda(u)=\max_{a\in\mathcal R_f}[\langle u,a\rangle-I(a)] .
$$

在 $u=q t$（$q\ge0$）时，记 $G(q)=q\beta(t)-\Lambda(qt)$、$a_q=\nabla\Lambda(qt)$。于是

$$
\boxed{G(q)=\min_{a\in\mathcal R_f}\{I(a)+q(\beta(t)-\langle t,a\rangle)\}.}
$$

特别 $0\le G(q)\le \iota_t$（取暴露面极小点），且 $G$ 非减、凹，因为它是斜率非负的仿射函数族的下确界。当 $q\to\infty$，有 $\beta(t)-\langle t,a_q\rangle\le \iota_t/q$；$a_q$ 的任意聚点 $a_\infty$ 因紧性存在且属于 $\mathcal F_t$。沿聚点子列，$G(q)\ge I(a_q)$，下半连续性给 $\liminf G(q)\ge I(a_\infty)\ge \iota_t$。由于全路径非减有界，得到

$$
\boxed{\Lambda(qt)=q\beta(t)-\iota_t+o(1)\quad(q\to\infty).}
$$

这是大倾斜方向上的常数修正，由暴露面上的最小速率给出，而不只由方向最大平均值决定。

## 179.4 倾斜均值的方向缺陷与选择

由全实解析压力，$G$ 可微，且

$$
G'(q)=\beta(t)-\langle t,a_q\rangle\ge0.
$$

因 $G$ 凹，$G'$ 非增；$G$ 有界并收敛到 $\iota_t$。对 $q>0$，

$$
0\le \tfrac q2 G'(q)\le\int_{q/2}^qG'(s)ds=G(q)-G(q/2)\longrightarrow0 .
$$

故方向缺陷实际上满足 $q(\beta(t)-\langle t,a_q\rangle)\to0$，比上一节的 $O(1/q)$ 缺陷上界更精细。因 $a_q$ 是相应最大点，速率值恰为

$$
I(a_q)=q\langle t,a_q\rangle-\Lambda(qt)=G(q)-qG'(q)\longrightarrow \iota_t.
$$

因此所有倾斜均值的聚点都在 $\mathcal F_t$ 上取得最小速率（由下半连续性 $I(a_\infty)\le \iota_t$，反向由最小值定义）。若该面上的最小速率斜率唯一，则 $a_q$ 全部收敛于这一点；若不唯一，只能据此得聚点集合的包含关系，并不能断言唯一极限或说每个面上斜率都被该方向选中。特别暴露面若只有一个点，则倾斜均值必趋该点。

## 179.5 倾斜平稳概率的弱极限

第176章给归一化加权转移的不变概率 $\nu_u$，它同时是 $T$ 的正向不变概率，并满足 $\nu_u(f)=\nabla\Lambda(u)$。对固定方向 $t$，取 $u=qt$、$q\to\infty$。紧概率空间给弱收敛子列 $\nu_{qt}\rightharpoonup\nu_\infty$。由 $T$ 连续及不变关系，极限仍是 $T$-不变概率。又 $f$ 连续，$\nu_{qt}(f)=a_q$，第4节得到

$$
\langle t,\nu_\infty(f)\rangle=\beta(t),\qquad I(\nu_\infty(f))=\iota_t.
$$

第一式说明它是最大化该观测方向平均的不变概率，第二式说明其旋转向量在暴露面内实现了最小速率。若最大化该方向平均的不变概率本身唯一，任意弱聚点必等于它，从而整族倾斜平稳概率弱收敛。仅旋转向量唯一时不能推出不变概率唯一；多个不同概率可能给相同观测平均。无穷倾斜下的弱极限也不必保持有限倾斜概率的完整支撑，不能从第172章有限参数的正性直接外推。

至此我们区分了三种极限：固定倾斜下轨道长度 $n\to\infty$ 得压力；固定方向上 $q\to\infty$ 得最大观测平均和暴露面速率；对于给定 $t,n$ 的周期积分比较有明确误差 $C_2\|t\|+\log4$。如果倾斜参数随 $n$ 同时变化，还需控制有限长度压力的参数依赖，不能仅凭固定参数的极限就交换两个极限顺序。

## 习题

<div data-mb-exercise="ch179-ex01">

证明两套环面周期格网的大小与等面积基本区域划分，并推导轨道指数矩和格网归一化指数和的统一乘法界。

</div>

<div data-mb-exercise="ch179-ex02">

用符号商的纤维大小证明不同球面不动点归一化指数和的对数比较，并求归一化和未归一化的两个压力极限。

</div>

<div data-mb-exercise="ch179-ex03">

证明压力取最大仿射差的双对偶关系，推导暴露面上最小速率 $\iota_t$ 与大倾斜压力常数项。

</div>

<div data-mb-exercise="ch179-ex04">

证明 $q(\beta(t)-\langle t,a_q\rangle)\to0$、$I(a_q)\to \iota_t$，并给倾斜均值收敛到唯一斜率的充分条件。

</div>

<div data-mb-exercise="ch179-ex05">

证明倾斜平稳概率的任一弱极限是最大化方向观测平均的不变概率，其旋转向量在暴露面上达到最小速率。解释旋转向量的唯一性为什么不等于概率的唯一性。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十九章)
