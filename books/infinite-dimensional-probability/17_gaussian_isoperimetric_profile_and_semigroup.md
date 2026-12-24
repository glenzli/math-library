# 第十七章　同样多的高斯质量，哪些集合向外长得最慢

把标准正态轴上恰好占一半概率的集合向外扩大一小步，截去左边或右边所得的半直线，只需移动一个边界；以原点为中心的区间却要同时移动两端。到了多维，即使允许边界弯曲、断开或包围许多小团，扩张最慢的仍是一刀切出的半空间。本章把这个比较化为一个可微的函数不等式：[前一章](16_sharp_hypercontractivity_and_chaos_moments.md)用 Mehler 平均提高可积性，这一次用同一个平均计算概率边界的代价。

## 17.1 先写出半空间的扩张

记 $\phi,\Phi$ 分别为标准一维正态的密度和分布函数，$\gamma_d$ 为 $\mathbb R^d$ 上的标准正态律。设
$$
I(p)=\phi(\Phi^{-1}(p))\quad(0<p<1),\qquad I(0)=I(1)=0.
$$
若 $v$ 是单位向量，$H=\{x:v\cdot x\le a\}$，则闭距离扩张 $H_r=\{x:\operatorname{dist}(x,H)\le r\}$ 就是 $\{x:v\cdot x\le a+r\}$：往 $-v$ 移动最省力。因此 $p=\Phi(a)$ 时，$\gamma_d(H_r)=\Phi(\Phi^{-1}(p)+r)$，零点处的扩张率为 $I(p)$。由反函数微分，
$$
I'(p)=-\Phi^{-1}(p),\qquad I''(p)=-1/I(p).
$$
第二式说明 $I$ 严格凹，但普通 Jensen 不等式只给 $I(Ef)\ge E I(f)$；要从两者之间测出边界，还必须把梯度放进来。

## 17.2 把轮廓与梯度当作一个向量

写 $L=\Delta-x\cdot\nabla$，$P_t f(x)=E f(e^{-t}x+\sqrt{1-e^{-2t}}\,G)$，其中 $G\sim\gamma_d$。以下局部形式同时保留平均的时间和空间位置；这类半群证明可参阅 [Bakry–Ledoux 的论文](https://www.math.univ-toulouse.fr/~ledoux/LevyGromov.pdf)。

**定理 17.1（高斯函数等周界）。** 若 $f:\mathbb R^d\to[0,1]$ 光滑且各阶导数有界，则 $t\ge0$ 时逐点有
$$
 I(P_t f)\le
 P_t\sqrt{I(f)^2+(1-e^{-2t})|\nabla f|^2}.
$$
特别地，对任意全局 Lipschitz 的 $f:\mathbb R^d\to[0,1]$，
$$
 I\left(\int f\,d\gamma_d\right)
 \le \int \sqrt{I(f)^2+|\nabla f|^2}\,d\gamma_d,
$$
其中梯度取 Lebesgue 几乎处处存在的值。

**证明。** 先令 $f$ 的全体取值位于 $[\varepsilon,1-\varepsilon]$，且 $t>0$。对 $0<s<t$ 记 $u=P_{t-s}f$、$w=\nabla u$、$a=1-e^{-2s}$、$D=\partial_s+L$。Mehler 公式给 $Du=0$。对坐标微分发现 $\nabla Lu=L\nabla u-\nabla u$，故 $Dw=w$。把 $I(u)$ 和梯度合成向量 $V=(I(u),\sqrt{a}\,w)$，则
$$
 V\cdot DV
 =I(u)I''(u)|w|^2+(a+a'/2)|w|^2=0.
$$
第一项来自标量链式法则，第二项来自坐标导数比函数本身多出的线性项。正是系数 $a+a'/2=1$ 抵消掉 $I I''=-1$。再对欧氏范数用链式法则，
$$
 D|V|={V\cdot DV\over |V|}
   +\sum_{j=1}^d {|\partial_j V|^2
                 -(V\cdot\partial_j V)^2/|V|^2\over |V|}
 \ge0 .
$$
这里 $|V|$ 有正下界，最后一项由 Cauchy–Schwarz 非负。对 $P_s|V(s,\cdot)|$ 求导，得 $P_sD|V|\ge0$；在 $s$ 的紧子区间上，所需导数有界且生成元至多线性增长，高斯积分允许此微分。两端由 Mehler 公式及有界收敛连续：$s=0$ 给 $I(P_t f)$，$s=t$ 给所需右端。$t=0$ 则两边相等。

以 $\varepsilon+(1-2\varepsilon)f$ 逼近原函数，取 $\varepsilon\downarrow0$，由 $I$ 连续且梯度有界得局部式。取 $t\to\infty$，Mehler 公式和有界收敛给全局式。最后对全局 Lipschitz 的 $f$ 用非负紧支撑光滑核卷积；值仍在 $[0,1]$。Lipschitz 函数有几乎处处梯度，同时这个梯度也是弱导数，故卷积梯度在其 Lebesgue 点收敛且统一有界。两边用有界收敛即可取极限。

**例 17.2（为什么系数不能再小）。** 令 $f(x)=\Phi(b+v\cdot x)$，其中 $b\in\mathbb R$、$v\ne0$。由另一个独立标准正态变量比较一次正态差，
$$
 P_t f(x)=\Phi\!\left({b+e^{-t}v\cdot x\over
                     \sqrt{1+(1-e^{-2t})|v|^2}}\right).
$$
而 $|\nabla f|=|v| I(f)$，对 $b$ 微分上式即可算出 $P_t I(f)$。乘回分母，局部式的右端正是 $I(P_t f)$。因此每个 $t>0$ 的系数都在这类平滑半空间上取等；把系数调小会破坏不等式。

## 17.3 从薄层的质量积分到任意半径

**定理 17.3（高斯集合扩张）。** 对任意非空 Borel 集 $A\subset\mathbb R^d$，设 $A_r=\{x:\operatorname{dist}(x,A)\le r\}$，则 $r\ge0$ 时
$$
 \gamma_d(A_r)\ge\Phi\big(\Phi^{-1}(\gamma_d(A))+r\big).
$$
当原质量为 $0$ 或 $1$，右端按连续极限解释；半空间达到该界。

**证明。** 取闭包不改距离、只可能增加原集合质量，故可设 $A$ 闭。记 $d_A=\operatorname{dist}(\cdot,A)$、$m(r)=\gamma_d(A_r)$。对 $h>0$，令 $f_h$ 在 $d_A\le r$ 时等于 $1$，在 $d_A\ge r+h$ 时等于 $0$，并在两者之间随 $d_A$ 线性下降。$f_h$ 的 Lipschitz 常数至多 $1/h$，且梯度几乎处处为零于平坦部分，包括两端相应的水平集：Lipschitz 函数的梯度在水平集的密度点只要存在就必须为零，否则在一块固定开角内有非零的一阶变化。于是将定理 17.1 用于 $f_h$，并用 $\sqrt{a^2+b^2}\le a+b$，右端至多
$$
 (1/h+\phi(0))\,[m(r+h)-m(r)].
$$
在 $h\downarrow0$ 时，$f_h\to 1_{A_r}$，同时 $m$ 右连续，故
$I(m(r))\le\liminf_{h\downarrow0}(m(r+h)-m(r))/h$。

若 $m(0)>0$ 且 $m(r)<1$，$q=\Phi^{-1}\circ m$ 在 $[0,r]$ 是有限单调函数，在 $m$ 可微的几乎处处点满足 $q'=m'/I(m)\ge1$。单调函数的总增量至少为其导数的积分（跳跃或奇异增长不会使总增量变小），故 $q(r)-q(0)\ge r$。当 $m(0)=0$ 或 $m(r)=1$，原断言由边界值直接得到。半空间的前算给出锐性。不要求水平集随 $r$ 光滑，也没有默认 $m$ 绝对连续。

例如 $A=[-a,a]$ 且 $a=\Phi^{-1}(3/4)$，原质量是 $1/2$，初始扩张率却为 $2\phi(a)>I(1/2)$。这个差别不来自两种集合的概率本身，而来自区间摊在两个不同的边界上。[下一章](18_product_gaussian_enlargement_and_hilbert_concentration.md)将讨论无限读数没有有限的整条欧氏长度时，怎样保住同一个扩张界。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1（轮廓、对称性与切线）。** 由正态密度直接求 $I'$、$I''$，证明 $I(p)=I(1-p)$，再以 $p=1/2$ 处的切线给 $I$ 的简单全局上界。常数函数何时在定理 17.1 的全局式中取等？

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2（把软半空间算到底）。** 取 $d=2$、$f(x)=\Phi(1+2x_1-x_2)$、$t=\log 2$。写出 $P_t f$ 与 $P_t I(f)$ 的显式值，并说明若把局部式中 $|\nabla f|^2$ 的系数换成 $1/2$，对每个 $x$ 会发生什么。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3（固定平均时，谁拉得动梯度）。** 设 $Z\sim N(0,1)$、$0\le g\le1$ 且 $E g(Z)=p\in(0,1)$。证明 $E[Zg(Z)]\le I(p)$，并由对 Mehler 的噪声密度微分推出：对任意有界 Borel $f:\mathbb R^d\to[0,1]$，$t>0$ 时 $|\nabla P_t f(x)|\le e^{-t} I(P_t f(x))/\sqrt{1-e^{-2t}}$。何时可取等？

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4（同样一半质量的圆盘）。** 在 $\mathbb R^2$ 取半径 $R$ 的闭圆盘 $A$，令 $\gamma_2(A)=1/2$。求 $R$、$m(r)$ 与 $m'(0)$，并严格比较后者和半空间。无需用十进制近似。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5（条带离半空间界有多远）。** 在 $\mathbb R^d$ 取 $A=\{x:|x_1|\le a\}$、$a>0$。求实际扩张质量并证明任意有限 $r>0$ 时，它严格大于与 $A$ 同质量的半空间的扩张质量。提示：固定 $r$ 后比较一侧尾部之比，或用 $I$ 的严格凹性比较增长率。

</div>
