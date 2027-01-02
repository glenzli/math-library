# 第一百七十九章 Lattès 周期轨道压力、暴露面与大倾斜选择

上一章确定了速率函数的有限域及周期轨道平均的稠密性。本章由两套环面周期格网建立周期点指数和与原压力的定量比较，并研究倾斜参数沿固定方向趋于无穷时的压力渐近、倾斜均值到旋转集暴露面的逼近，以及面上最小速率对极限的选择作用。

## 179.1 两套周期格网的精确积分比较

保持第178章记号，$D=|c|^2>1$、$\rho=|c|^{-1}$。定义环面上的两个有限子群

$$
G_n^+=\{[\zeta]:(c^n-1)\zeta\in\Lambda\},\qquad
G_n^-=\{[\zeta]:(c^n+1)\zeta\in\Lambda\}.
$$

由于 $(c^n\mp1)\Lambda\subset\Lambda$ 且 $c^n\mp1\ne0$，由格指数与面积比公式，两个核格网的基数分别为 $|c^n-1|^2$ 和 $|c^n+1|^2$。其元素投影后均为 $T^n$ 的不动点，其中后一格网的元素在环面上经迭代成为相反点。

选一个以0为中心的半开基本平行四边形 $Q_\Lambda$（边界可选任一一致的半开规则），令 $R_\Lambda=\sup_{\zeta\in Q_\Lambda}|\zeta|<\infty$。对于任一符号，缩放平行四边形 $(c^n\mp1)^{-1}Q_\Lambda$ 的格平移给细格基本区域，它们在原环面上由对应格网索引划分，面积均为原环面面积除以该格网大小。除零测边界外，每个点有唯一格网代表 $g$ 和区域内偏移；偏移长度至多

$$
R_\Lambda/|c^n\mp1|\le R_\Lambda\rho^n/(1-\rho).
$$

对格网点及其基本区域内的任一点，应用上一章周期闭合证明中的正向距离增长估计，得对应 $S_n f$ 的差范数至多
$C_2=L_f R_\Lambda\rho/(1-\rho)^2$，与 $n$ 无关。定义格网归一化指数和

$$
W_n^\pm(t)=\frac1{|G_n^\pm|}\sum_{g\in G_n^\pm}
\exp(\langle t,S_n f(\pi g)\rangle).
$$

由于 $\mu$ 为环面归一化面积的推前，分别在等面积区域上积分，并应用上述指数权估计，得到

$$
\boxed{e^{-C_2\|t\|} W_n^\pm(t)
\le Z_n(t)\le e^{C_2\|t\|} W_n^\pm(t).}
$$

其中 $Z_n(t)=\int e^{\langle t,S_n f\rangle}d\mu$ 为原轨道的有限长度指数矩。被积函数依赖轨道长度 $n$，其 Lipschitz 常数可能随 $n$ 增长，因此此处不能直接应用连续函数的普通格网等分布定理。关键在于每个基本区域内的完整轨道和振荡具有一致上界。

同样可保留细格胞的精确尺度。令 $s=|c|$，由于 $|c^n\mp1|\ge s^n-1$，

$$
\sum_{j=0}^{n-1}\frac{s^j}{|c^n\mp1|}\le\frac1{s-1}.
$$

因此上述统一和式误差也可以取 $L_f R_\Lambda\rho/(1-\rho)$ 为常数。后续章节仍使用已定义的较宽常数 $C_2$，相应估计均保持成立。

## 179.2 球面不同周期点的归一化压力

记 $F_n=\{p\in X:T^n p=p\}$（不同点，不计重）。由 $\pi$ 是符号商，$T^n\pi[\zeta]=\pi[\zeta]$ 当且仅当 $[c^n\zeta]=[\zeta]$ 或 $[c^n\zeta]=[-\zeta]$，故 $F_n=\pi(G_n^+\cup G_n^-)$。按第164章的精确重复计数，在两个格网分别列出的索引集中，每个球面不动点恰好出现两次：若两提升 $z,-z$ 不同，则两点恰落在同一格网中；若 $z=-z$，只有一个提升，但它同时属于两套格网。

定义两个格网合计的归一化指数和

$$
\widetilde W_n(t)=\frac{|G_n^+|W_n^+(t)+|G_n^-|W_n^-(t)}
{|G_n^+|+|G_n^-|},
$$

及不同球面不动点的归一化指数和

$$
W_n(t)=\frac1{|F_n|}\sum_{p\in F_n}e^{\langle t,S_n f(p)\rangle}.
$$

因此 $|G_n^+|+|G_n^-|=2|F_n|$，且 $\widetilde W_n(t)=W_n(t)$ 精确成立。第1节的共同乘法界也适用于这个加权平均，所以

$$
\boxed{|\log W_n(t)-\log Z_n(t)|\le C_2\|t\|.}
$$

对每个固定实 $t$，除以 $n$ 并取极限，得

$$
\Lambda(t)=\lim_{n\to\infty}\frac1n\log W_n(t).
$$

若不除周期点数而直接对不同点求指数和，极限则为 $\Lambda(t)+\log D$，因为
$|G_n^+|+|G_n^-|=2(D^n+1)$，所以由重复两次的精确计数得 $|F_n|=D^n+1$（与第163章一致）。上式因此还说明归一化与未归一化压力的差别。这些周期点是满足 $T^n p=p$ 的全部点，含最小周期整除 $n$ 的点；不等同于恰最小周期为 $n$ 的集合。

## 179.3 大参数射线与暴露面的速率最小值

令 $t\in\mathbb R^d$ 为固定方向，$\beta(t)=\max_{a\in\mathcal R_f}\langle t,a\rangle$，定义暴露面

$$
\mathcal F_t=\{a\in\mathcal R_f:\langle t,a\rangle=\beta(t)\}.
$$

该暴露面非空且紧凸。若 $t$ 属于退化方向，则暴露面可等于整个旋转集。由第178章，有限域等于 $\mathcal R_f$，且 $0\le I\le\log D$。由 $I$ 的下半连续性，以下最小值存在：

$$
\iota_t=\min_{a\in\mathcal F_t}I(a)\in[0,\log D].
$$

压力与速率函数的双对偶关系可直接证明，不要求速率函数在边界面上可微。对任意参数 $u$ 及斜率 $a$，速率定义给出 $\langle u,a\rangle-I(a)\le\Lambda(u)$。另一方面取 $a=\nabla\Lambda(u)$，由凸性切线不等式知 $I(a)=\langle u,a\rangle-\Lambda(u)$，所以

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

该渐近式的常数修正项由暴露面上的最小速率决定，而不只由方向最大平均值确定。

在上述变分式中，每个有限 $q$ 的极小点可取 $a_q=\nabla\Lambda(qt)$，并且 $a_q\in\mathcal R_f$。这是由凸性切线等式和速率的有限域结论保证的；不需假定暴露面上的点都是压力梯度的取值。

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

因此任一倾斜均值的聚点属于 $\mathcal F_t$，且达到该面上的最小速率（下半连续性给 $I(a_\infty)\le \iota_t$，反向由最小值定义得到）。若面上的最小速率点唯一，则 $a_q$ 收敛于该点；否则这里只能确定聚点集合的包含关系，既不保证极限唯一，也不保证每个最小速率点都会出现为聚点。暴露面为单点时，倾斜均值必收敛于该点。

## 179.5 倾斜平稳概率的弱极限

第176章给归一化加权转移的不变概率 $\nu_u$，它同时是 $T$ 的正向不变概率，并满足 $\nu_u(f)=\nabla\Lambda(u)$。对固定方向 $t$，取 $u=qt$、$q\to\infty$。紧概率空间给弱收敛子列 $\nu_{qt}\rightharpoonup\nu_\infty$。由 $T$ 连续及不变关系，极限仍是 $T$-不变概率。又 $f$ 连续，$\nu_{qt}(f)=a_q$，第4节得到

$$
\langle t,\nu_\infty(f)\rangle=\beta(t),\qquad I(\nu_\infty(f))=\iota_t.
$$

第一式说明它是最大化该观测方向平均的不变概率，第二式说明其旋转向量在暴露面内实现了最小速率。若最大化该方向平均的不变概率本身唯一，任意弱聚点必等于它，从而整族倾斜平稳概率弱收敛。仅旋转向量唯一时不能推出不变概率唯一；多个不同概率可能给相同观测平均。无穷倾斜下的弱极限也不必保持有限倾斜概率的完整支撑，不能从第172章有限参数的正性直接外推。

至此我们区分了三种极限：固定倾斜下轨道长度 $n\to\infty$ 得压力；固定方向上 $q\to\infty$ 得最大观测平均和暴露面速率；对于给定 $t,n$ 的周期积分比较有明确误差 $C_2\|t\|$。如果倾斜参数随 $n$ 同时变化，还需控制有限长度压力的参数依赖，不能仅凭固定参数的极限就交换两个极限顺序。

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
