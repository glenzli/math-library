# 第五十章　凸体取极以后，为什么支撑函数的倒数成为径向函数，面积乘积又为何具有仿射不变性

前几章从支撑函数、平面混合面积、协方差以及 Steiner 对称化研究了凸体的几何量。本章引入另一种对偶结构：给定含原点于内部的凸体，把所有与它的点内积不超过一的向量组成极体。由此，原集合沿给定方向的支撑值，变成极体沿同方向的径向长度的倒数。我们将证明这一关系、面积公式及任意非奇异线性变换下的面积乘积不变性，并把光滑支撑面积公式严密推广到一般平面凸体，为下一章直接证明中心对称的平面 Blaschke–Santaló 不等式做准备。

## 50.1　含原点凸体的极

在 $\mathbb R^2$ 中令 $K$ 为紧凸集且 $0\in\operatorname{int}K$，称这样的集合为本章的凸体。存在 $0<r\le R<\infty$ 使
$$
 rB\subseteq K\subseteq RB
$$
其中 $B$ 是单位闭圆盘。定义
$$
 K^\circ=\{y\in\mathbb R^2:\langle x,y\rangle\le1
                               \quad \forall x\in K\}.
 \tag{50.1}
$$
这是闭半平面的交，因而闭凸；又由内外圆盘约束，$(1/R)B\subseteq K^\circ\subseteq (1/r)B$，故它也是含原点于内部的紧凸体。

两个最直接的性质是
$$
 K_1\subseteq K_2\ \Rightarrow\ K_2^\circ\subseteq K_1^\circ,
 \qquad
 (cK)^\circ=c^{-1}K^\circ\quad(c>0).
 \tag{50.2}
$$
它们都可直接代入定义：集合增大时内积约束变多，放缩原集合时极的放缩方向相反。

**定理 50.1（双极定理的平面版本）。** 对上述凸体，
$$
 (K^\circ)^\circ=K .
 \tag{50.3}
$$

**证明。** 由定义，任取 $x\in K$ 与 $y\in K^\circ$，有 $\langle x,y\rangle\le1$，所以 $x\in(K^\circ)^\circ$。反向设 $x\notin K$。紧凸集与外部点的严格分离给非零向量 $u$ 使
$$
 \langle x,u\rangle>h_K(u),\qquad
 h_K(u)=\max_{z\in K}\langle z,u\rangle.
$$
因为 $rB\subseteq K$，$h_K(u)\ge r\|u\|>0$。取 $y=u/h_K(u)$，则对任何 $z\in K$ 都有 $\langle z,y\rangle\le1$，故 $y\in K^\circ$；可是 $\langle x,y\rangle>1$，所以 $x\notin(K^\circ)^\circ$。得到反向包含。证毕。

例如圆盘 $RB$ 的极恰为 $(1/R)B$；矩形 $[-a,a]\times[-b,b]$（$a,b>0$）的极为菱形
$$
 \{(y_1,y_2):a|y_1|+b|y_2|\le1\}.
$$
这是因为在矩形中最大化内积可分别将各坐标取到对应符号的端点，最大值恰为 $a|y_1|+b|y_2|$。

## 50.2　支撑、径向与极体面积

记单位方向 $u_\theta=(\cos\theta,\sin\theta)$，用 $h(\theta)=h_K(u_\theta)$ 表示支撑函数。原体与极体都含原点于内部，故沿任意射线从原点出发与体相交为闭区间，定义径向函数
$$
 \rho_K(\theta)=\max\{s\ge0:s u_\theta\in K\}.
$$

**命题 50.2（支撑与极径向的互易关系）。**
$$
 \rho_{K^\circ}(\theta)=\frac1{h_K(u_\theta)},\qquad
 h_{K^\circ}(u_\theta)=\frac1{\rho_K(\theta)}.
 \tag{50.4}
$$

**证明。** $s u_\theta\in K^\circ$ 当且仅当对所有 $z\in K$ 有 $s\langle z,u_\theta\rangle\le1$，即 $s h_K(u_\theta)\le1$。因为 $h_K(u_\theta)>0$，得到第一式。再用双极定理对 $K^\circ$ 应用第一式，得到第二式。证毕。

由极坐标面积公式，任何含原点于内部的凸体 $J$ 满足
$$
 |J|=\int_0^{2\pi}\int_0^{\rho_J(\theta)} s\,ds\,d\theta
      =\frac12\int_0^{2\pi}\rho_J(\theta)^2\,d\theta .
$$
因此 (50.4) 直接给极体面积
$$
 |K^\circ|=\frac12\int_0^{2\pi}h(\theta)^{-2}\,d\theta.
 \tag{50.5}
$$
支撑函数有严格正下界，故这个积分一定有限。在这里不必要求凸体边界光滑或严格凸。

## 50.3　线性变换与面积乘积

令 $A$ 为任意非奇异实二阶矩阵，$AK=\{Ax:x\in K\}$。支撑函数在非单位向量上定义为正齐次函数 $h_K(u)=\max_{x\in K}\langle x,u\rangle$，于是
$$
 h_{AK}(u)=h_K(A^{\mathsf T}u).
 \tag{50.6}
$$

**定理 50.3（面积乘积的不变量）。**
$$
 (AK)^\circ=A^{-\mathsf T}K^\circ,\qquad
 |AK|\,|(AK)^\circ|=|K|\,|K^\circ|.
 \tag{50.7}
$$

**证明。** $y\in(AK)^\circ$ 当且仅当 $\langle Ax,y\rangle\le1$ 对全部 $x\in K$ 成立；这等价于 $A^{\mathsf T}y\in K^\circ$，即 $y\in A^{-\mathsf T}K^\circ$，得第一式。线性变量变换给 $|AK|=|\det A||K|$，而 $|A^{-\mathsf T}K^\circ|=|\det A|^{-1}|K^\circ|$，乘积相消。证毕。

由此定义关于指定原点的面积乘积 $\mathcal P(K)=|K|\,|K^\circ|$。对以原点为中心的任意椭圆盘，它是某个非奇异线性变换作用于单位圆盘的像，所以 $\mathcal P(K)=\pi^2$。对任意中心位于原点的矩形，面积为 $4ab$，极菱形面积为 $2/(ab)$，故 $\mathcal P(K)=8$。

这里线性变换保持原点；一般平移并不保持以原点定义的极体关系。不中心对称的凸体需要讨论选取哪一点为极的中心，不能将本章的线性不变量未经区分称为任意平移下的同一个面积乘积。下一章将专门处理以原点为对称中心的平面凸体。

## 50.4　一般凸体的支撑函数面积公式

前面章节在光滑严格凸情形用过面积公式
$$
 |K|=\frac12\int_0^{2\pi}[h(\theta)^2-h'(\theta)^2]\,d\theta .
 \tag{50.8}
$$
它其实对上述所有平面凸体成立，导数解释为几乎处处导数。先说明它有意义：对任意 $\theta,\phi$，
$$
 |h(\theta)-h(\phi)|
 \le R\|u_\theta-u_\phi\|\le R|\theta-\phi|,
$$
所以支撑函数是周期 Lipschitz 函数，具有几乎处处有界导数，属于周期 Sobolev 空间 $H^1$。

**命题 50.4（一般面积公式）。** 对含原点于内部的任意平面凸体，(50.8) 成立。

**证明。** 先复核光滑严格曲率情形。若 $h$ 二次连续可微且 $h+h''>0$，对于每个方向 $u_\theta$，任一支撑点 $x$ 满足 $\langle x,u_\theta\rangle=h(\theta)$。因
$h(\theta+s)\ge\langle x,u_{\theta+s}\rangle=h(\theta)\cos s+\langle x,u_{\theta+\pi/2}\rangle\sin s$，
分别让 $s$ 从正负侧趋零，得到 $\langle x,u_{\theta+\pi/2}\rangle=h'(\theta)$，故唯一支撑点为
$$
 \gamma(\theta)=h(\theta)u_\theta+
                         h'(\theta)u_{\theta+\pi/2}.
$$
每个边界点都有支撑方向，故它遍历边界。若某个边界点对应两个不同支撑方向，则其间较短的一段角度上的支撑点都相同（同一点的外法向锥凸，且因体有内部不可能含相反的非零方向）。这会使曲线在该段常值，与 $\gamma'=(h+h'')u_{\theta+\pi/2}$ 处处非零矛盾。因此在一周内无重复点，并以逆时针方向正则参数化边界。Green 面积公式给
$$
 |K|=\tfrac12\int_0^{2\pi}\det(\gamma,\gamma')d\theta
     =\tfrac12\int_0^{2\pi}h(h+h'')d\theta.
$$
周期分部积分即得 (50.8)。

对一般凸体，取圆周上非负、积分为一的光滑近似恒等核 $\varphi_\epsilon$（支撑可取于 $(-\epsilon,\epsilon)$ 模 $2\pi$）。令 $h_\epsilon=h*\varphi_\epsilon+\epsilon$。它仍为某个凸体 $K_\epsilon$ 的支撑函数：卷积是原凸体旋转后支撑函数的正加权平均。为严格说明此点，可用有限正加权和逼近卷积，它们是相同加权 Minkowski 和的支撑函数。也可直接观察，卷积所对应的正齐次延拓是有限连续的次线性函数（原支撑函数各旋转均次线性，积分保留次可加性与正齐次性），故由有限维凸分离的支撑函数表征定理是某个紧凸集的支撑函数。加上常数 $\epsilon$ 即 Minkowski 加 $\epsilon B$，并因原 $h\ge r>0$ 保证含原点于内部。

记卷积部分为 $g_\epsilon$，它是光滑支撑函数。上面由支撑点推出的比较式对 $g_\epsilon$ 仍成立；二阶 Taylor 展开给 $g_\epsilon+g_\epsilon''\ge0$。因此 $h_\epsilon+h_\epsilon''\ge\epsilon>0$，可应用光滑面积公式。由周期近似恒等核性质，$h_\epsilon\to h$ 一致，且 $h_\epsilon'\to h'$ 在 $L^2$ 中收敛（卷积导数为 $h'*\varphi_\epsilon$，用 $L^2$ 平移连续性即得）。所以 (50.8) 的右侧趋于原函数对应积分。

还需核对面积在此极限下收敛。令 $\eta_\epsilon=\|h_\epsilon-h\|_\infty\to0$。因 $h\ge r$，对充分小 $\epsilon$ 有
$$
 (1-\eta_\epsilon/r)h\le h_\epsilon
             \le(1+\eta_\epsilon/r)h .
$$
支撑函数决定凸体包含关系（由支撑半平面交或分离定理），所以相应凸体夹在 $(1-\eta_\epsilon/r)K$ 与 $(1+\eta_\epsilon/r)K$ 之间。面积同乘比例平方，夹逼给 $|K_\epsilon|\to|K|$。令光滑面积公式中 $\epsilon\to0$，便得到一般 (50.8)。证毕。

这里的推广不借用存在经典二阶导数的假设，而只需支撑函数的一阶弱导数，因为正好有分部积分后的平方表达。这在下一章使用周期 Wirtinger 不等式时非常重要。

## 50.5　极面积对支撑误差的稳定性

同样可以给出极运算的面积稳定性。设 $K,L$ 都含 $rB$，且 $\eta=\|h_K-h_L\|_\infty<r$。则
$$
 (1-\eta/r)K\subseteq L\subseteq(1+\eta/r)K,
$$
由 (50.2) 的反向包含与缩放律，
$$
 (1+\eta/r)^{-1}K^\circ\subseteq L^\circ
                \subseteq(1-\eta/r)^{-1}K^\circ.
 \tag{50.9}
$$
故 $|L^\circ|/|K^\circ|$ 位于 $(1+\eta/r)^{-2}$ 与 $(1-\eta/r)^{-2}$ 之间。与原体面积比的夹逼联合，可得在统一内半径下原面积和极面积都对支撑函数一致扰动连续。这里内半径不能省去：若原点趋向凸体边界，某些支撑值可能趋零，极体的某些径向长度就会发散。

例如对原点中心圆盘，半径从 $1$ 改为 $1+\epsilon$，原面积乘 $(1+\epsilon)^2$，极面积除以这一量，(50.7) 精确说明面积乘积仍为 $\pi^2$；对于一般形状方向的扰动则没有这样的逐项精确抵消，下一章将对中心对称凸体给出一个统一的最优上界。

## 习题

<div data-mb-exercise="ch50-ex01">

**50.1　方盘与菱形。** 对 $K=[-2,2]\times[-3,3]$，直接写极体不等式，计算原面积、极面积和面积乘积。

</div>

<div data-mb-exercise="ch50-ex02">

**50.2　原点中心椭圆。** 设 $K=\{(x,y):x^2/a^2+y^2/b^2\le1\}$，$a,b>0$。由 (50.7) 求 $K^\circ$，再写支撑函数 $h_K(u_\theta)$ 及极的径向函数。

</div>

<div data-mb-exercise="ch50-ex03">

**50.3　包含关系的面积后果。** 若 $B\subseteq K\subseteq2B$，分别给原面积、极面积以及面积乘积的直接夹逼界。说明这些界为何不是最优的统一面积乘积结论。

</div>

<div data-mb-exercise="ch50-ex04">

**50.4　支撑的常数扰动。** 若两个凸体均含单位圆盘且 $\|h_K-h_L\|_\infty\le1/10$，由 (50.9) 给 $|L^\circ|/|K^\circ|$ 上下界。

</div>

<div data-mb-exercise="ch50-ex05">

**50.5　一个光滑支撑函数的面积。** 设 $h(\theta)=1+\epsilon\cos(3\theta)$，$|\epsilon|<1/8$，为对应的光滑凸体支撑函数（$h+h''>0$）。由 (50.8) 计算其原面积，指出它不是中心对称支撑函数，除非 $\epsilon=0$。

</div>

[查看本章题解](SOLUTIONS.md#第五十章)
