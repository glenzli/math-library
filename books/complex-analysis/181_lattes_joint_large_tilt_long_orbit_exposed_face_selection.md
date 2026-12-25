# 第一百八十一章 Lattès 同时大倾斜与长轨道极限的暴露面选择

第179章是在先取长轨道压力之后，再沿固定方向逐渐增强指数倾斜。若实际使用有限轨道，两个参数往往一起增长：随着样本轨道变长，选择偏好的指数权也越来越大。这样的对角极限不能直接由固定倾斜的谱隙分析得到。上章的全实有限长度误差和轨道平均耦合则提供了明确的联合控制，本章据此证明次线性增长的倾斜仍选择暴露面上的最小速率斜率，并给有限轨道概率的指数集中估计。

## 181.1 两种基准概率及统一压力函数

记原长度 $n$ 轨道平均为 $A_n=S_nf/n$。用 $\zeta_n$ 统一表示两种基准概率之一：原平衡概率 $\mu$，或 $F_n=\{p:T^np=p\}$ 上不同点均匀概率 $\eta_n$。令

$$
L_n(u)=\frac1n\log\zeta_n(e^{n u^T A_n}),\qquad u\in\mathbb R^d.
$$

上章给某个不依赖 $n,u$ 的 $C>0$，使两种情形均满足

$$
|L_n(u)-\Lambda(u)|\le\frac{C\|u\|+\log4}{n}.
$$

这里 $\Lambda$ 是原解析凸压力。由于 $A_n$ 有界，$L_n$ 为实解析凸函数，其梯度恰为指数倾斜后对 $A_n$ 的平均，即

$$
\nabla L_n(u)=\frac{\zeta_n(A_n e^{n u^T A_n})}{\zeta_n(e^{n u^T A_n})}.
$$

固定方向 $t\in\mathbb R^d$，定义 $\beta=\max_{a\in\mathcal R_f}t^Ta$、$\mathcal F_t=\{a\in\mathcal R_f:t^Ta=\beta\}$、$\iota=\min_{\mathcal F_t}I$，以及该面上最小速率的集合

$$
\mathcal M_t=\{a\in\mathcal F_t:I(a)=\iota\}.
$$

$\mathcal R_f$ 是紧凸集，$I$ 凸下半连续并在 $\mathcal R_f$ 上有限；故 $\mathcal M_t$ 非空紧凸。定义一维函数 $G(q)=q\beta-\Lambda(qt)$、$G_n(q)=q\beta-L_n(qt)$ 对 $q\ge0$。第179章证明 $G(q)\to\iota$。

取任意正数列 $q_n\to\infty$ 且 $q_n/n\to0$。由统一误差界，既有 $|G_n(q_n)-G(q_n)|\to0$，也有 $|G_n(q_n/2)-G(q_n/2)|\to0$。因此

$$
\boxed{G_n(q_n)\to\iota,\qquad G_n(q_n/2)\to\iota.}
$$

这给真实对角极限的压力常数项 $L_n(q_nt)=q_n\beta-\iota+o(1)$。次线性条件来自可验证的误差界；它是充分条件，不排除某些特殊观测允许更快增长。

## 181.2 轨道平均的方向缺陷

在倾斜概率

$$
d\zeta_{n,q_n t}
=\frac{e^{n q_n t^T A_n}}{\zeta_n(e^{n q_n t^T A_n})}\,d\zeta_n
$$

下，记期望 $m_n=\nabla L_n(q_n t)$。函数 $G_n(q)$ 凹可微，$G_n'(q_n)=\beta-t^Tm_n$。凹性给

$$
\frac{q_n}{2}G_n'(q_n)\le G_n(q_n)-G_n(q_n/2)\to0.
$$

周期情形每个 $A_n(p)$ 都是某个不变周期概率的旋转向量，因此 $A_n(p)\in\mathcal R_f$，所以 $G_n'(q_n)\ge0$。原测度情形不能直接这样做，因为非周期有限轨道和可能暂时越过旋转集边界。不过上章格网耦合保证每个轨道平均与某个周期平均相距至多 $C_2/n$（原测度零测边界可忽略）。因此几乎处处

$$
t^T A_n(x)\le\beta+\kappa/n,\qquad \kappa=C_2\|t\|.
$$

在任意指数权下这仍成立，故 $G_n'(q_n)\ge-\kappa/n$。由于 $q_n/n\to0$，两种情形都有

$$
\boxed{q_n(\beta-t^Tm_n)\longrightarrow0.}
$$

因此不仅方向平均趋向相应最大值，并且乘以增强倾斜参数的方向缺陷仍趋零。原测度有限长度情形的方向缺陷可能略负；只有极限保证达到旋转集的支撑超平面。

## 181.3 固定参数上界与暴露面速率的约束极限

两种基准概率下的 $A_n$ 都有速度 $n$、速率 $I$ 的大偏差。令 $\delta(a)=\beta-t^Ta$；它在 $\mathcal R_f$ 非负。对任意闭集 $F$、固定 $Q\ge0$，非归一化指数权的闭集上界为

$$
\limsup_{n\to\infty}\frac1n
\log\zeta_n\bigl({\bf1}_{A_n\in F}e^{-nQ\delta(A_n)}\bigr)
\le-\inf_{a\in F}\{I(a)+Q\delta(a)\}.
$$

这可直接用第180章有限闭片覆盖的证明：所有 $A_n$ 在紧球内，连续函数 $-Q\delta$ 有界，将其值域切成有限长度 $\epsilon$ 的闭区间，逐片套用大偏差闭集上界后让 $\epsilon$ 趋零。无需假定 $F$ 对每个 $Q$ 都有某种正则边界。

进一步，对闭集 $F$ 有

$$
\boxed{\lim_{Q\to\infty}\inf_{a\in F}
\{I(a)+Q\delta(a)\}=\inf_{a\in F\cap\mathcal F_t}I(a).}
$$

只需在 $F\cap\mathcal R_f$ 上取下确界，域外 $I=+\infty$。左端随着 $Q$ 非减，且由 $F\cap\mathcal F_t$ 的任意点给上界。若某个趋无穷参数序列的下确界保持有限，取近似极小点 $a_Q\in F\cap\mathcal R_f$；因为 $I\ge0$，$\delta(a_Q)=O(1/Q)$。紧性给聚点 $a\in F\cap\mathcal F_t$，并由下半连续性得到 $\liminf(I(a_Q)+Q\delta(a_Q))\ge I(a)$。若交集为空，则有限下确界的假设导出矛盾，所以极限为 $+\infty$。这完成包括空集、无有限交点情形的极限证明。

## 181.4 同时增长倾斜下的指数概率上界

对任何闭 $F$，将倾斜概率写为

$$
\zeta_{n,q_nt}(A_n\in F)
=\frac{\zeta_n({\bf1}_{A_n\in F}e^{-nq_n\delta(A_n)})}
{\zeta_n(e^{-nq_n\delta(A_n)})}.
$$

分母的对数除以 $n$ 恰为 $-G_n(q_n)\to-\iota$。固定 $Q\ge0$，当 $n$ 足够大有 $q_n\ge Q$。在周期情形 $\delta(A_n)\ge0$，而原测度情形 $\delta(A_n)\ge-\kappa/n$，所以统一有

$$
e^{-nq_n\delta(A_n)}
\le e^{\kappa(q_n-Q)}e^{-nQ\delta(A_n)}.
$$

附加因子在速度 $n$ 上的对数为 $o(1)$，用上一节固定 $Q$ 上界，

$$
\limsup_n\frac1n\log\zeta_{n,q_nt}(A_n\in F)
\le\iota-\inf_{a\in F}\{I(a)+Q\delta(a)\}.
$$

现在 $Q$ 可趋无穷，得

$$
\boxed{\limsup_n\frac1n\log\zeta_{n,q_nt}(A_n\in F)
\le\iota-\inf_{a\in F\cap\mathcal F_t}I(a).}
$$

特别对 $F=\{a:\operatorname{dist}(a,\mathcal M_t)\ge\epsilon\}$，因紧面上速率下半连续，右端严格负（若交集为空则为负无穷）。因此任意固定 $\epsilon>0$，轨道平均偏离 $\mathcal M_t$ 的概率按指数速度趋零。该证明只给闭集上界和集中结论；对于暴露面的任意相对开集，可能需要额外的边界逼近和精细参数信息，不能未经证明声称具有完整对应速率的大偏差下界。

## 181.5 平均斜率与有限轨道经验概率的弱极限

$\|A_n\|\le M=\sup\|f\|$，并且 $\mathcal M_t\subset\{a:\|a\|\le M\}$。距离到闭凸集 $\mathcal M_t$ 是凸函数：对两个向量，取相应最近点的凸组合并用三角不等式即可证明；它也为1-Lipschitz 函数。因此 Jensen 不等式及上一节指数集中给

$$
\operatorname{dist}(m_n,\mathcal M_t)\le\mathbb E_{n,q_nt}\operatorname{dist}(A_n,\mathcal M_t)
\le\epsilon+2M\,\zeta_{n,q_nt}(\operatorname{dist}(A_n,\mathcal M_t)>\epsilon).
$$

让 $n\to\infty$ 再让 $\epsilon\downarrow0$，得到均值到 $\mathcal M_t$ 的距离趋零。若 $\mathcal M_t$ 为单点，则均值强趋该点且随机平均依概率趋该点。这与第179章先取长轨道后无限倾斜的斜率选择相容，却不要求两个极限产生相同的不变概率。

定义轨道经验概率 $\ell_n(x)=n^{-1}\sum_{j=0}^{n-1}\delta_{T^jx}$，令 $\overline\nu_n$ 为该经验概率在 $\zeta_{n,q_nt}$ 下的平均，即 $\overline\nu_n(g)=\mathbb E_{n,q_nt}\ell_n(g)$ 对连续测试 $g$。则 $\overline\nu_n(f)=m_n$。对任意连续 $g$，

$$
|\overline\nu_n(g\circ T)-\overline\nu_n(g)|
\le\frac{2\|g\|_\infty}{n},
$$

因为时间和的差仅剩首尾两项；周期情形首尾完全相同，所以差恰为0。紧空间概率的弱聚点 $\overline\nu$ 因 $T$ 连续而不变，且 $\overline\nu(f)\in \mathcal M_t$。若最大化方向平均的 $T$-不变概率唯一，那么全体 $\overline\nu_n$ 弱趋它。否则仅平均旋转向量的选择结论并不确定概率本身，两个极限顺序也可能有不同概率聚点。

## 习题

<div data-mb-exercise="ch181-ex01">

建立同时大倾斜、长轨道时的压力常数项，说明 $q_n/n\to0$ 如何进入统一误差控制。

</div>

<div data-mb-exercise="ch181-ex02">

证明 $q_n(\beta-t^T m_n)\to0$，分别处理原测度和周期测度，明确原有限轨道方向缺陷为何可能有负值。

</div>

<div data-mb-exercise="ch181-ex03">

证明固定 $Q$ 的非归一化指数权闭集上界，并证明 $\inf_F(I+Q\delta)$ 随 $Q\to\infty$ 的极限，包括交集为空的情形。

</div>

<div data-mb-exercise="ch181-ex04">

推导对角极限下倾斜概率闭集上界，证明偏离 $\mathcal M_t$ 的事件概率具有严格负的上指数。

</div>

<div data-mb-exercise="ch181-ex05">

证明倾斜均值到 $\mathcal M_t$ 距离趋零，以及平均经验概率的所有弱聚点都是旋转向量位于 $\mathcal M_t$ 的不变概率；给弱极限唯一的充分条件。

</div>

[本章习题解答](SOLUTIONS.md#第一百八十一章)
