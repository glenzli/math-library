# 第一百八十一章 Lattès 大倾斜与长轨道的联合极限及暴露面选择

第179章先取长轨道极限得到压力，再沿固定方向使指数倾斜参数趋于无穷。本章研究轨道长度与倾斜参数同时增长的对角极限。利用第180章的全实参数有限长度压力误差及轨道平均耦合，证明当倾斜参数相对于轨道长度次线性增长时，倾斜概率仍集中于暴露面的最小速率向量集，并建立相应的指数概率上界。

## 181.1 基准概率与有限长度压力

记长度为 $n$ 的轨道平均为 $A_n=S_nf/n$。用 $\zeta_n$ 统一表示两类基准概率：原平衡概率 $\mu$ 或不动点集 $F_n=\{p:T^np=p\}$ 上不同点的均匀概率 $\eta_n$。定义有限长度压力

$$
L_n(u)=\frac1n\log\zeta_n(e^{n u^T A_n}),\qquad u\in\mathbb R^d.
$$

上章给某个不依赖 $n,u$ 的 $C>0$，使两种情形均满足

$$
|L_n(u)-\Lambda(u)|\le\frac{C\|u\|}{n}.
$$

其中 $\Lambda$ 为原解析凸压力。由于 $A_n$ 有界，$L_n$ 为实解析凸函数；其梯度等于指数倾斜概率下 $A_n$ 的均值，即

$$
\nabla L_n(u)=\frac{\zeta_n(A_n e^{n u^T A_n})}{\zeta_n(e^{n u^T A_n})}.
$$

固定方向 $t\in\mathbb R^d$，定义 $\beta=\max_{a\in\mathcal R_f}t^Ta$、$\mathcal F_t=\{a\in\mathcal R_f:t^Ta=\beta\}$、$\iota=\min_{\mathcal F_t}I$，以及该面上最小速率的集合

$$
\mathcal M_t=\{a\in\mathcal F_t:I(a)=\iota\}.
$$

由 $\mathcal R_f$ 的紧凸性、$I$ 的凸下半连续性以及 $\mathcal R_f$ 上的有限性，知 $\mathcal M_t$ 非空、紧且凸。定义一维函数 $G(q)=q\beta-\Lambda(qt)$ 及 $G_n(q)=q\beta-L_n(qt)$，其中 $q\ge0$。第179章证明 $G(q)\to\iota$。

任取正数列 $q_n\to\infty$，满足 $q_n/n\to0$。由统一压力误差界，$|G_n(q_n)-G(q_n)|\to0$，且 $|G_n(q_n/2)-G(q_n/2)|\to0$。故

$$
\boxed{G_n(q_n)\to\iota,\qquad G_n(q_n/2)\to\iota.}
$$

因此在对角极限下，有限长度压力满足 $L_n(q_nt)=q_n\beta-\iota+o(1)$。次线性增长条件是由本书统一误差界得到的充分条件，并不排除某些观测允许更快的增长速率。

有限长度压力的凸性还可由其 Hessian 直接核验。对任意固定实参数 $u$，记按 $e^{nu^TA_n}$ 归一化的倾斜概率为 $\zeta_{n,u}$；因 $A_n$ 一致有界，可在指数矩下逐分量求导，得到

$$
\nabla^2L_n(u)=n\operatorname{Cov}_{\zeta_{n,u}}(A_n).
$$

矩阵半正定，故 $q\mapsto L_n(qt)$ 凸，$G_n$ 凹。即使方向 $t=0$ 或为退化方向，此论证仍成立，不要求严格凸性。

## 181.2 倾斜均值的方向缺陷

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

因此方向平均趋于其最大值，且以增强倾斜参数乘方向缺陷所得的量仍趋于零。对于原测度下的有限长度非周期轨道，方向缺陷可能取负值；在极限中则达到旋转集的支撑超平面。

亦可由第178章的周期闭合直接得到不涉及零测异常的确定性界：对每个初点 $x$，存在 $p$ 满足 $T^np=p$ 且 $\|A_n(x)-A_n(p)\|\le C_1/n$，故 $t^TA_n(x)\le\beta+C_1\|t\|/n$。这里保持上文以格网耦合导出的 $\kappa$ 记号；两种方法均提供足以控制次线性倾斜的统一方向上界。

## 181.3 固定倾斜上界与暴露面约束极限

两种基准概率下的 $A_n$ 都有速度 $n$、速率 $I$ 的大偏差。令 $\delta(a)=\beta-t^Ta$；它在 $\mathcal R_f$ 非负。对任意闭集 $F$、固定 $Q\ge0$，非归一化指数权的闭集上界为

$$
\limsup_{n\to\infty}\frac1n
\log\zeta_n\bigl({\bf1}_{A_n\in F}e^{-nQ\delta(A_n)}\bigr)
\le-\inf_{a\in F}\{I(a)+Q\delta(a)\}.
$$

证明沿用第180章的有限闭片覆盖方法。由于所有 $A_n$ 位于固定紧球，连续函数 $-Q\delta$ 在其上有界；将值域分割为有限个长度为 $\epsilon$ 的闭区间，在相应的各闭片上分别应用大偏差上界，再令 $\epsilon$ 趋零，即得结论。该论证对任意闭集 $F$ 及固定 $Q$ 成立，不需要额外边界正则性。

进一步，对闭集 $F$ 有

$$
\boxed{\lim_{Q\to\infty}\inf_{a\in F}
\{I(a)+Q\delta(a)\}=\inf_{a\in F\cap\mathcal F_t}I(a).}
$$

只需在 $F\cap\mathcal R_f$ 上取下确界，域外 $I=+\infty$。左端随着 $Q$ 非减，且由 $F\cap\mathcal F_t$ 的任意点给上界。若某个趋无穷参数序列的下确界有统一有限上界，取近似极小点 $a_Q\in F\cap\mathcal R_f$；因为 $I\ge0$，$\delta(a_Q)=O(1/Q)$。紧性给聚点 $a\in F\cap\mathcal F_t$，并由下半连续性得到 $\liminf(I(a_Q)+Q\delta(a_Q))\ge I(a)$。若交集为空，则有限下确界的假设导出矛盾，所以极限为 $+\infty$。这完成包括空集、无有限交点情形的极限证明。

关于约束极限的近似极小点选择，可作如下严格说明。记 $J(Q)=\inf_F(I+Q\delta)$，若其非减极限有限，则对趋于无穷的 $Q_j$ 可选 $a_j\in F\cap\mathcal R_f$，使 $I(a_j)+Q_j\delta(a_j)\le J(Q_j)+1/j$。由此右端有统一有限上界，故 $\delta(a_j)\to0$；取由紧性保证的收敛子列，仍有 $J(Q_j)$ 趋于同一极限，从而上述下半连续不等式作用于该子列足以确定整个极限。这里必须是统一有限上界，而不能仅要求每个 $J(Q_j)$ 分别有限。

## 181.4 联合极限的闭集上界与指数集中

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

附加因子的对数除以速度 $n$ 后为 $o(1)$。应用上一节固定参数 $Q$ 的闭集上界，得到

$$
\limsup_n\frac1n\log\zeta_{n,q_nt}(A_n\in F)
\le\iota-\inf_{a\in F}\{I(a)+Q\delta(a)\}.
$$

再令固定参数 $Q$ 趋于无穷，即得

$$
\boxed{\limsup_n\frac1n\log\zeta_{n,q_nt}(A_n\in F)
\le\iota-\inf_{a\in F\cap\mathcal F_t}I(a).}
$$

特别取 $F=\{a:\operatorname{dist}(a,\mathcal M_t)\ge\epsilon\}$。由速率函数在紧暴露面上的下半连续性，右端严格小于零（若交集为空则为负无穷）。因此对任意固定 $\epsilon>0$，轨道平均偏离 $\mathcal M_t$ 的概率均以指数速度趋零。该论证给出闭集上界，不包含暴露面上任意相对开集的下界；后者需要额外的边界逼近或参数依赖估计。

把该闭集上界特别写成一致于方向外距离的概率陈述：若 $\mathcal F_t\cap\{a:\operatorname{dist}(a,\mathcal M_t)\ge\epsilon\}$ 非空，记其最小速率减去 $\iota$ 为 $\Delta_\epsilon>0$，则任意 $0<c_\epsilon<\Delta_\epsilon$ 均给出充分大 $n$ 时的界 $e^{-nc_\epsilon}$；若交集为空，则任意有限正 $c_\epsilon$ 都可如此选取。该结论关于固定 $\epsilon$ 成立，未给出 $\epsilon$ 随长度缩小时的统一阈值。

## 181.5 倾斜均值与平均经验概率的弱极限

$\|A_n\|\le M=\sup\|f\|$，并且 $\mathcal M_t\subset\{a:\|a\|\le M\}$。距离到闭凸集 $\mathcal M_t$ 是凸函数：对两个向量，取相应最近点的凸组合并用三角不等式即可证明；它也为1-Lipschitz 函数。因此 Jensen 不等式及上一节指数集中给

$$
\operatorname{dist}(m_n,\mathcal M_t)\le\mathbb E_{n,q_nt}\operatorname{dist}(A_n,\mathcal M_t)
\le\epsilon+2M\,\zeta_{n,q_nt}(\operatorname{dist}(A_n,\mathcal M_t)>\epsilon).
$$

先令 $n\to\infty$，再令 $\epsilon\downarrow0$，可知均值到 $\mathcal M_t$ 的距离趋于零。若 $\mathcal M_t$ 为单点，则均值在范数下趋于该点，随机轨道平均依概率趋于该点。这与第179章先取长轨道极限、后取无限倾斜极限所得的旋转向量选择相容，但并不保证两种极限次序对应相同的不变概率。

定义轨道经验概率 $\ell_n(x)=n^{-1}\sum_{j=0}^{n-1}\delta_{T^jx}$，令 $\overline\nu_n$ 为该经验概率在 $\zeta_{n,q_nt}$ 下的平均，即 $\overline\nu_n(g)=\mathbb E_{n,q_nt}\ell_n(g)$ 对连续测试 $g$。则 $\overline\nu_n(f)=m_n$。对任意连续 $g$，

$$
|\overline\nu_n(g\circ T)-\overline\nu_n(g)|
\le\frac{2\|g\|_\infty}{n},
$$

因为时间和之差仅含首尾两项；在周期情形下两项相同，故差为零。紧空间概率的任一弱聚点 $\overline\nu$ 由 $T$ 的连续性 均为不变概率，且 $\overline\nu(f)\in \mathcal M_t$。若方向观测平均最大化的 $T$-不变概率唯一，则全序列 $\overline\nu_n$ 弱收敛于该概率。否则旋转向量的选择不足以唯一确定不变概率，亦不保证两种极限次序所得概率聚点相同。

上述平均经验概率可具体表示为

$$
\overline\nu_n=\frac1n\sum_{j=0}^{n-1}(T^j)_*\zeta_{n,q_nt}.
$$

每项均为 Borel 概率的连续映射推前，故该平均确为 Borel 概率。它与本章用于加权原初点的倾斜概率一般不同；仅在取轨道平均后才得到上述弱极限的不变性。

![图181-1](figures/181_exposed_face_selection.svg)

图181-1　暴露面与面内速率最小点的几何示例。取独立对称符号变量的对数矩生成率 $\Lambda(u_1,u_2)=\log\cosh u_1+\log\cosh u_2$，它的凸共轭为 $I(x_1,x_2)=J(x_1)+J(x_2)$，其中 $J(s)=\frac{1+s}{2}\log(1+s)+\frac{1-s}{2}\log(1-s)$（约定 $0\log0=0$），定义域为 $[-1,1]$。在方形有限域中，取方向 $t=(1,0)$，暴露面为右边整条线段；其中最小速率斜率仅为 $(1,0)$，其速率为 $\log2$。梯度沿射线 $a_q=(\tanh q,0)$ 趋向该点，而 $q-\log\cosh q\to\log2$。该图按同一比例绘制凸几何及梯度位置，用于说明本章两种极限对象的区别，并非声称这是某个具体 Lattès 观测的压力或旋转集。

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
