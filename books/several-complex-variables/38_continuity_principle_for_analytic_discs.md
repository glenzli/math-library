# 第三十八章　把圆盘不断移动，什么时候盘心不会逃出去

单个解析圆盘的边缘若落在紧集 $K$，最大模原理能把盘心限制在全纯凸包里。但在 Hartogs 图形中，奇景来自一整族圆盘：初始圆盘完全在域内，移动时每一圈边缘都没有出界，内部却会碰到缺口。要区分这两种情形，不能只问某一时刻边缘在哪里，还要知道所有边缘合在一起是否留在域内的同一个紧集。

## 38.1　一个初始圆盘，一份共同的边缘紧集

记 $\Delta=\{|\zeta|<1\}\subset\mathbb C$，$D\subset\mathbb C^n$ 为域，$n\ge1$。考虑连续映射
$$
 \Gamma:[0,1]\times\overline\Delta\longrightarrow\mathbb C^n,\qquad
 \Gamma_t(\zeta)=\Gamma(t,\zeta)
$$
的每个切片 $\Gamma_t|_\Delta$ 全纯；不要求它在圆周外全纯，也允许常量圆盘。假定 $\Gamma_0(\overline\Delta)\subset D$，并且 $\Gamma_t(\partial\Delta)\subset D$ 对所有 $t$ 成立。域满足**解析圆盘的连续性原理**，是指每一族这样的圆盘都满足 $\Gamma_t(\overline\Delta)\subset D$ 对所有 $t$ 成立。

这些边缘的并集 $K=\Gamma([0,1]\times\partial\Delta)$ 是 $D$ 内的紧集，因为定义域紧、映射连续。若 $D$ 全纯凸，凡是整个圆盘已经在 $D$ 中的时刻，都可用最大模原理：对每个 $f\in\mathcal O(D)$，
$$
 |f(\Gamma_t(\zeta))|\le\max_{\partial\Delta}|f\circ\Gamma_t|
                      \le\|f\|_K .
$$
于是整盘装进 $\widehat K_D$，而全纯凸性保证 $\widehat K_D$ 仍紧含于 $D$。现在令 $T=\{t:\Gamma_t(\overline\Delta)\subset D\}$。它相对开，因为在任何这样的时刻，闭盘的像是域内紧集，参数微扰后仍在域内。它也相对闭：若 $t_j\in T$ 趋近 $t$，则对每个 $\zeta$ 的极限都在 $\widehat K_D$（这是环境中的闭集），所以 $t\in T$。$0\in T$ 且区间连通，故 $T=[0,1]$。这证明了全纯凸域满足连续性原理，并且整族圆盘都留在同一个凸包里。

## 38.2　连续 psh 函数在弯的圆盘上仍满足最大值原理

按[第十四章](14_complete_hartogs_domains_and_psh_exhaustion.md)的口径，连续实值函数 $u$ 称为多重次调和（psh），如果在每条复仿射直线的闭圆盘上满足圆周次平均不等式。对光滑函数，这与[第七章](07_plurisubharmonicity_and_boundary_levi_forms.md)的 Levi 判据等价。为用 $u$ 测试任意解析圆盘，需要先把仿射直线换成全纯曲线。

**引理 38.1。** 若 $u$ 在开集 $D$ 上连续而 psh，$F:\Delta\to D$ 全纯，则 $u\circ F$ 次调和。若 $F$ 连续到闭圆盘且整个闭圆盘的像在 $D$ 内，则 $\max_{\overline\Delta}u\circ F=\max_{\partial\Delta}u\circ F$。

**证明。** 取支撑在欧氏半径 $\varepsilon$ 球内的非负光滑核 $\eta_\varepsilon$，使积分为一，定义
$$
 u_\varepsilon(z)=\int u(z-\xi)\eta_\varepsilon(\xi)\,\mathrm dV(\xi)
$$
于距补集大于 $\varepsilon$ 的点。卷积光滑，因为局部可把导数移到光滑核上。在该区域的任何仿射闭圆盘上，每个 $\|\xi\|\le\varepsilon$ 的平移都留在 $D$，可对 $u(z-\xi)$ 使用次平均不等式，然后以非负核作平均。所以 $u_\varepsilon$ 仍 psh。它在 $D$ 的每个紧子集上一致趋于 $u$，由连续性在稍厚的紧邻域上的一致连续性即可得到。

对 $\Delta$ 内任一个闭圆盘，其 $F$ 的像是 $D$ 内的紧集，故对足够小的 $\varepsilon$，复合 $u_\varepsilon\circ F$ 在这个参数小圆盘的邻域有定义。按第七章的光滑拉回公式，该复合次调和。把对应的圆周不等式取一致极限，得 $u\circ F$ 在这个参数圆盘上仍满足次平均不等式。由圆盘任意性得到次调和。若另有闭圆盘的连续性，单变量次调和最大值原理给最后的等号。$\square$

若 $D$ 有连续 psh 穷竭 $\psi$（即每个闭次水平集 $\{\psi\le c\}$ 是 $D$ 内的紧集），也可证明连续性原理：在上述证明中，对每个已完全在域内的圆盘用引理 38.1 取
$$
 \max_{\overline\Delta}\psi(\Gamma_t(\zeta))\le \max_K\psi,
$$
便可把原先的 $\widehat K_D$ 换成闭次水平集 $\{\psi\le\max_K\psi\}$，同样证明 $T$ 又开又闭。两种证明使用了不同数据：前者量全纯函数的模，后者量一个穷竭函数，但它们都给出共同的内部紧集。

## 38.3　失败时，直接找到一族动起来的圆盘

取 $0<a,b<1$，令
$$
 H=\{(z,w):|z|<a,\ |w|<1\}
       \ \cup\ \{(z,w):|z|<1,\ b<|w|<1\}.
$$
这是[第五章](05_hartogs_figure_extension.md)的 Hartogs 图形。选 $a<c<1$ 与 $b<r<1$，令 $\Gamma_t(\zeta)=(tc,r\zeta)$。当 $|\zeta|=1$，圆盘边缘总在外环部分；当 $t=0$，整个圆盘在内管部分。但在 $t=a/c$，圆盘中心 $(a,0)$ 已不在 $H$。故 $H$ 不满足连续性原理，既不全纯凸，也没有连续 psh 穷竭。这里不需先知道哪些全纯函数会越过缺口；仅看圆盘的运动已经排除了这两种结构。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 在全纯凸域内，设 $\Gamma$ 满足连续性原理的全部初始条件，记边缘紧集为 $K$。证明每个圆盘的第 $j$ 坐标的模都不超过 $\max_K|z_j|$。对真子域再证明全部圆盘与补集的 $\ell^\infty$ 距离至少是 $d_D(K)$。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 将时间区间改成 $[0,1)$，举例说明即使每个时刻圆盘都完全在域内，所有边缘仍可能并不落在同一个域内紧集，且极限闭圆盘可碰到边界。这是否与原理矛盾？

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 在去心单位圆盘 $D=\Delta\setminus\{0\}$ 取 $\Gamma_t(\zeta)=(1-t)/4+\zeta/2$，其中 $0\le t\le1$。检查共同边缘紧集与初始盘心，说明为何即使在全纯凸域内，也不能把初始条件弱化成只要求盘心在 $D$ 内。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 证明 $u(z_1,z_2)=\max(\Re z_1,\Re z_2)$ 连续且 psh。沿 $\gamma(\zeta)=(\zeta,-\zeta)$ 复合，求 $u\circ\gamma$ 在半径 $r>0$ 的圆周上的平均值，并比较盘心。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 对 $\mathbb C^n$ 中的去心单位球（欧氏范数，$n\ge2$），构造一族满足共同边缘条件、起初完全在域内但最终盘心到达被删点的解析圆盘。说明因此不能有连续 psh 穷竭。

</div>

[本章习题解答](SOLUTIONS.md#第三十八章)
