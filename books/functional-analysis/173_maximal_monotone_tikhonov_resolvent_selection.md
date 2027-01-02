# 第一百七十三章 极大单调算子的锚定 Tikhonov 预解路径与最小距离选择

第140章讨论了极大单调算子的 Yosida 逼近及近端点算法。当极大单调算子具有多个零点时，迭代序列的弱收敛性质一般不足以确定所选择的零点。本章研究带强单调正则项的静态问题，证明正则化路径强收敛至零点集合中距指定锚点最近的点，建立参数稳定性估计，并在局部误差界条件下给出定量收敛率。

## 173.1 静态正则化及零点几何

设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 极大单调，零点集合

$$
Z=\{x\in H:0\in A x\}
$$

非空。固定锚点 $a\in H$。定义对 $\varepsilon>0$ 的正则化方程

$$
0\in A z_\varepsilon+\varepsilon(z_\varepsilon-a).
$$

由第139章 Minty 满射定理，$J_{\lambda A}=(I+\lambda A)^{-1}$ 在 $H$ 上处处有定义，且为单值的坚定非扩张映射。因此

$$
\boxed{z_\varepsilon=J_{A/\varepsilon}(a)=J_{(1/\varepsilon)A}(a)}
$$

为唯一解。这里大预解参数 $1/\varepsilon$ 对应小正则化强度 $\varepsilon$，与 Yosida 逼近中的小预解参数极限不同。

有 $Z=\operatorname{Fix}J_A$，故 $J_A$ 的连续性给闭性。对凸性，设非扩张映射 $T=J_A$ 的不动点为 $x,y$，$w=(1-\theta)x+\theta y$、$0<\theta<1$。分别比较 $Tw$ 与 $Tx=x,Ty=y$ 得 $\|Tw-x\|\le\theta\|x-y\|$、$\|Tw-y\|\le(1-\theta)\|x-y\|$。利用 Hilbert 空间的平方范数恒等式 $\|Tw-w\|^2=(1-\theta)\|Tw-x\|^2+\theta\|Tw-y\|^2-\theta(1-\theta)\|x-y\|^2\le0$，故 $Tw=w$；该证明亦直接包含 $x=y$ 的情形。由 Hilbert 空间非空闭凸集上的投影定理，存在唯一最近点 $z_*=P_Z(a)$，记 $D=\|z_*-a\|$。

## 173.2 统一距离上界与零点选择

由正则方程，$-\varepsilon(z_\varepsilon-a)\in A z_\varepsilon$。与任意 $(z,0)$、$z\in Z$ 应用单调性，

$$
\langle a-z_\varepsilon,z_\varepsilon-z\rangle\ge0.
$$

将 $a-z=(a-z_\varepsilon)+(z_\varepsilon-z)$ 取范数平方并展开，得

$$
\boxed{\|z_\varepsilon-a\|^2+\|z_\varepsilon-z\|^2\le\|a-z\|^2
\quad(z\in Z).}
$$

特别地，取 $z_*$，得 $\|z_\varepsilon-a\|\le D$，正则化图元素 $w_\varepsilon=-\varepsilon(z_\varepsilon-a)$ 满足 $\|w_\varepsilon\|\le\varepsilon D$。所以当 $\varepsilon\downarrow0$，图元素强趋于0而 $z_\varepsilon$ 有界。

对任一正参数序列 $\varepsilon_j\to0$，由 $\|z_{\varepsilon_j}-a\|\le D$ 及 Hilbert 空间的弱序列紧性，可选取弱收敛子列（仍以原记号表示）$z_{\varepsilon_j}\rightharpoonup z$。对任意固定 $(y,v)\in\operatorname{gra}A$，由单调性得

$$
\langle w_{\varepsilon_j}-v,z_{\varepsilon_j}-y\rangle\ge0.
$$

将单调不等式左侧分为 $\langle w_{\varepsilon_j},z_{\varepsilon_j}-y\rangle-\langle v,z_{\varepsilon_j}-y\rangle$。第一项由 $w_{\varepsilon_j}\to0$（强）及有界性趋零，第二项由弱收敛取极限，故 $\langle -v,z-y\rangle\ge0$。此对每个图点成立，因此由极大单调性知 $(z,0)\in\operatorname{gra}A$，即 $z\in Z$。范数弱下半连续性给 $D\le\|z-a\|\le\liminf_j\|z_{\varepsilon_j}-a\|\le D$，结合投影唯一性得 $z=z_*$、且 $\|z_{\varepsilon_j}-a\|\to D$。由173.2节平方不等式 $\|z_{\varepsilon_j}-z_*\|^2\le D^2-\|z_{\varepsilon_j}-a\|^2\to0$，得到该子列的强收敛。

任意趋于零序列均可按上述过程选取子列；若正则化路径不强收敛于 $z_*$，则存在距离具有正下界的序列，与其弱子列进一步强收敛矛盾。因此

$$
\boxed{z_\varepsilon\longrightarrow z_*=P_Z(a)\quad\text{强收敛于 }H,\quad\varepsilon\downarrow0.}
$$

这里得到的是特定零点的选择，无须 $A$ 强单调或零点唯一。若锚点已经属于 $Z$，则 $D=0$，正则化路径恒等于 $a$，也符合定理。

## 173.3 正则化参数依赖性与单调量

取任意 $\varepsilon,\delta>0$，令 $u=z_\varepsilon-a,v=z_\delta-a$，$d=u-v$。图单调性给

$$
\langle -\varepsilon u+\delta v,d\rangle\ge0.
$$

将 $u=v+d$ 代入，得 $\varepsilon\|d\|^2\le(\delta-\varepsilon)\langle v,d\rangle$，交换两参数亦可得 $\delta\|d\|^2\le(\delta-\varepsilon)\langle u,d\rangle$。若 $d$ 非零，用 Cauchy–Schwarz 和 $\|u\|,\|v\|\le D$ 即得

$$
\boxed{\|z_\varepsilon-z_\delta\|
\le D\frac{|\varepsilon-\delta|}{\max(\varepsilon,\delta)}.}
$$

若 $d=0$ 也成立。特别在任一远离零的参数紧区间，路径 Lipschitz 连续；但这不是在 $\varepsilon=0$ 附近的一致 Lipschitz 常数。

更细地从同一单调式展开 $\langle u,v\rangle$，得

$$
(\varepsilon+\delta)\|u-v\|^2
\le(\varepsilon-\delta)(\|v\|^2-\|u\|^2).
$$

所以当 $\varepsilon\ge\delta$，$\|u\|\le\|v\|$（相等参数同一路径点）。再由 $\langle u,v\rangle\le\|u\|\|v\|$，记 $A_0=\|u\|,B_0=\|v\|$，得 $(A_0-B_0)(\varepsilon A_0-\delta B_0)\le0$。在 $\varepsilon\ge\delta$ 时由相应二次不等式的根得

$$
\boxed{\frac{\delta}{\varepsilon}\|z_\delta-a\|
\le\|z_\varepsilon-a\|\le\|z_\delta-a\|.}
$$

因此随着正则化强度减弱，锚点位移范数非减，图元素范数 $\varepsilon\|z_\varepsilon-a\|$ 非增。还有一项由平方距离比较式得到的有限能量估计：对非增序列 $\varepsilon_k>0$，由 $(\varepsilon_k-\varepsilon_{k+1})/(\varepsilon_k+\varepsilon_{k+1})\le1$，有 $\|z_{\varepsilon_{k+1}}-z_{\varepsilon_k}\|^2\le\|z_{\varepsilon_{k+1}}-a\|^2-\|z_{\varepsilon_k}-a\|^2$。求和并用锚点距离上界，得 $\sum_k\|z_{\varepsilon_{k+1}}-z_{\varepsilon_k}\|^2\le D^2-\|z_{\varepsilon_0}-a\|^2$。此不推出路径总长度有限，也不蕴含向量序关系的单调性。

## 173.4 误差界条件下的定量收敛率

前面的强收敛本身不能保证任何代数收敛阶，即使零点已唯一也需额外条件。例如在 $H=\mathbb R$ 上取单值算子 $A(x)=\operatorname{sgn}(x)e^{-1/|x|}$（$x\ne0$），$A(0)=0$。它连续严格递增；由任意与其图单调相容的点 $(x,v)$ 对 $y>x$、$y<x$ 分别应用单调不等式并令 $y\to x$，可知 $v=A(x)$，故它极大单调。其唯一零点为0，取锚点 $a=1$，正则化方程的解满足 $0<z_\varepsilon<1$ 且 $e^{-1/z_\varepsilon}=\varepsilon(1-z_\varepsilon)$。因第2节知 $z_\varepsilon\to0$，取对数得 $1/z_\varepsilon=\log(1/\varepsilon)-\log(1-z_\varepsilon)$，所以 $z_\varepsilon\sim1/\log(1/\varepsilon)$，慢于任意正幂 $\varepsilon^\gamma$。故以下额外假设局部零点误差界：在 $z_*$ 某邻域内，对所有 $x\in\operatorname{dom}A$ 有

$$
\operatorname{dist}(x,Z)\le K\,\operatorname{dist}(0,A x),
$$

其中 $0\le K<\infty$，图值到零的距离为 $\inf_{v\in Ax}\|v\|$。该条件常称相对于零点集合的度量次正则性；这里直接以这一不等式作为假设，不要求 $A$ 可微。由第2节强收敛，$z_\varepsilon$ 对足够小 $\varepsilon$ 在邻域内，因此

$$
\eta_\varepsilon:=\operatorname{dist}(z_\varepsilon,Z)\le K\varepsilon D .
$$

令 $p_\varepsilon=P_Z(z_\varepsilon)$，则 $\|p_\varepsilon-z_\varepsilon\|=\eta_\varepsilon$。最近点 $z_*=P_Za$ 的投影刻画 $\langle a-z_*,p_\varepsilon-z_*\rangle\le0$ 蕴含

$$
\|p_\varepsilon-a\|^2\ge D^2+\|p_\varepsilon-z_*\|^2 .
$$

另一方面 $\|p_\varepsilon-a\|\le\eta_\varepsilon+\|z_\varepsilon-a\|\le D+\eta_\varepsilon$，从而 $\|p_\varepsilon-z_*\|^2\le2D\eta_\varepsilon+\eta_\varepsilon^2$。三角不等式给出到指定零点距离的显式上界

$$
\boxed{\|z_\varepsilon-z_*\|\le
\eta_\varepsilon+\sqrt{2D\eta_\varepsilon+\eta_\varepsilon^2}
=O(\sqrt\varepsilon).}
$$

当 $D=0$ 路径恒定。由误差界先得到零点集合的距离 $O(\varepsilon)$，而指定最近点的距离需要额外考虑投影几何。还可直接利用第2节平方不等式获得较简洁的同阶界：由 $\|z_\varepsilon-a\|\ge\|p_\varepsilon-a\|-\eta_\varepsilon\ge D-\eta_\varepsilon$，且 $\eta_\varepsilon\le\|z_\varepsilon-z_*\|\le D$，故 $\|z_\varepsilon-z_*\|^2\le D^2-\|z_\varepsilon-a\|^2\le2D\eta_\varepsilon-\eta_\varepsilon^2\le2K D^2\varepsilon$。若零点唯一，则 $p_\varepsilon=z_*$，集合距离即为真正距离，直接有 $O(\varepsilon)$；非唯一零点时某些特殊结构也可有更快的速率（见习题5），故不可将此充分上界等同于一般最优阶。

## 173.5 相邻正则化路径点的距离估计

动态 Tikhonov 方案通常每步只对当前位置求一次带有递减 $\varepsilon_k$ 的正则预解，无须精确求解每个 $z_{\varepsilon_k}$。第3节给相邻移动目标的确定性漂移界

$$
\|z_{\varepsilon_{k+1}}-z_{\varepsilon_k}\|
\le D\frac{|\varepsilon_{k+1}-\varepsilon_k|}
{\max(\varepsilon_{k+1},\varepsilon_k)} .
$$

这可用于同每步的正则化收缩量比较，后者将在下一章明确写出。当 $\varepsilon_k$ 下降过快时，强单调项的累计作用可能不足，或相邻正则化目标的变化相对收缩过大；不能只凭静态 $z_{\varepsilon_k}\to z_*$ 就断言仅做一次预解的动态迭代仍收敛到这个特定点。正确的分析需要同时控制静态偏差、跟踪误差和数值求解误差。

## 习题

<div data-mb-exercise="ch173-ex01">

证明锚定正则化的存在唯一性及零点集合闭凸性，建立到任意零点的平方距离不等式。

</div>

<div data-mb-exercise="ch173-ex02">

证明正则化路径强收敛至离锚点最近的零点；详细说明极大单调图在弱–强极限中的使用。

</div>

<div data-mb-exercise="ch173-ex03">

通过两个参数的单调式推导相对参数 Lipschitz 界、距离平方不等式及锚点距离和图元素模的单调关系。

</div>

<div data-mb-exercise="ch173-ex04">

从局部零点误差界推出静态路径到指定最近点的速率，并讨论零点唯一时的改进。

</div>

<div data-mb-exercise="ch173-ex05">

对 $A=N_C$（非空闭凸 $C$）及 $A x=B x$（有限维实对称半正定矩阵 $B$）分别计算正则化路径并验证其选择性质。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十三章)
