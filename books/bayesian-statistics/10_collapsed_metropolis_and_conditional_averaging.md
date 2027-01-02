# 第十章　边缘后验的 Metropolis 抽样与条件平均

在层级正态模型中，共同中心与各组真值的条件分布可直接计算，因此可以将这些变量积分消去，仅对未知组间方差抽样。本章以 Metropolis–Hastings 接受率验证边缘后验不变性，建立独立建议分布的收敛条件，并利用条件均值减少额外抽样噪声。

## 10.1 边缘后验与 Metropolis–Hastings 更新

沿用[第六章](06_unknown_between_group_variance.md)，$L(t;z)$ 已把共同中心和组真值积分消去。取 $t>0$ 上的正规先验密度 $g$，记
$$
\widetilde\pi(t)=L(t;z)g(t),\qquad Z=\int_0^\infty \widetilde\pi(t)\,dt,\qquad \pi(t)=\widetilde\pi(t)/Z .
$$
命题 6.2 说明 $0<Z<\infty$。若直接用一维积分可以稳定算出归一化和所需矩，抽样不是必选；在更复杂的层级协方差或想将同一套样本用于多种总结时，以下方法提供了替代。

**命题 10.1（接受率核验）。** 在当前点 $x$ 从建议密度 $q(y\mid x)$ 提出 $y$。在 $x$ 属于目标支持且该建议密度为正时，以
$$
\alpha(x,y)=\min\!\left(1,\frac{\widetilde\pi(y)q(x\mid y)}
                                  {\widetilde\pi(x)q(y\mid x)}\right)
$$
接受；其余质量留在 $x$。若 $\widetilde\pi(y)=0$，直接拒绝。这一定义的转移保持 $\pi$ 不变。

**证明。** 从 $\pi$ 向 $x$ 供质量，沿 $x\to y$ 接受移动的二元密度为
$$
\pi(x)q(y\mid x)\alpha(x,y)
=\min\{\pi(x)q(y\mid x),\ \pi(y)q(x\mid y)\},
$$
因此交换两坐标不变；拒绝留下的对角质量也交换不变。故整个联合质量满足细致平衡，进而第二边缘同第一边缘一样是 $\pi$。计算相除时 $Z$ 已消去，但它作为后验正规化常数的存在不能省略。 $\square$

若以 $u=\log t$ 作坐标，目标密度应换为 $\widetilde\pi_U(u)=L(e^u;z)g(e^u)e^u$。对 $u$ 使用对称随机游走时，接受比可以消掉建议密度，却不能消掉 Jacobian。若选择独立的先验建议 $q(y\mid x)=g(y)$，先验密度会在原坐标的接受比中直接约去，得到 $\min(1,L(y;z)/L(x;z))$。

**例 10.2（一次可手算的先验建议）。** 取第六章两组例子的 $z=(2,-2),v_1=v_2=1,m_0=0,V_0=1$。从观测协方差的两个特征方向可知
$$
L(t;z)=\frac{\exp[-4/(t+1)]}{2\pi\sqrt{(t+1)(t+3)}}.
$$
若用严格正的先验作独立建议，从 $t=1$ 提议 $t=3$ 的似然比为 $e/\sqrt3>1$，所以必接受；反向提议的接受率为 $\sqrt3/e$。接受率双向不相同，乘上对应的旧状态密度与建议密度后才是平衡的流量。

## 10.2 独立建议的收敛条件

**定理 10.3（可量化的独立建议收敛）。** 若建议 $q(y)$ 不依赖当前点，且对目标支持上的每一点有 $q(y)\ge\delta\pi(y)$，其中 $0<\delta\le1$，那么对任何正目标密度的初值 $x$，
$$
\|K^n(x,\cdot)-\pi\|_{\mathrm{TV}}\le (1-\delta)^n,\qquad n\ge1,
$$
其中总变差距离取所有可测事件的概率差绝对值的上确界。

**证明。** 接受移动的密度是 $\min\{q(y),\pi(y)q(x)/\pi(x)\}$；两项均至少是 $\delta\pi(y)$。所以 $K(x,\cdot)\ge\delta\pi(\cdot)$。若 $\delta=1$，一步就按 $\pi$ 抽样。若 $\delta<1$，将剩余质量归一得 $K(x,\cdot)=\delta\pi(\cdot)+(1-\delta)K_0(x,\cdot)$。因 $K$ 和第一项都保持 $\pi$，$K_0$ 也保持它。迭代后只有从未使用共同 $\pi$ 分量的部分可能不同，其权重为 $(1-\delta)^n$，其总变差距离至多为 $1$，从而得证。 $\square$

在本模型 $L(t;z)\le M$ 有全局界。如令 $q=(1-\epsilon)h+\epsilon g$，其中 $h$ 是任意建议密度、$0<\epsilon\le1$，则
$$
q(t)\ge\epsilon g(t)\ge (\epsilon Z/M)\pi(t).
$$
先验部分因此提供覆盖保证；效率则取决于 $h$ 能否接近后验。比例 $\epsilon Z/M$ 可能很小，且 $Z$ 不需要在算法中求得，所以这个理论界不必然是实用的轮数选择器。一般接受率见 [Hastings](https://academic.oup.com/biomet/article-abstract/57/1/97/284580)，独立建议的收敛条件见 [Mengersen 与 Tweedie](https://www2.stat.duke.edu/~scs/Courses/Stat376/Papers/ConvergeRates/GeneralState/MengersenTweedieAnnStat1996.pdf)。

## 10.3 条件平均与方差降低

[第六章](06_unknown_between_group_variance.md)把第 $j$ 组的条件后验均值与方差写成了 $a_j(t)$ 与 $q_j(t)$。用同一条链的 $T_1,\ldots,T_N$，可以逐步补抽 $\Theta_{j,i}$ 后求平均，也可以直接平均 $a_j(T_i)$。若给定整条 $T$ 路径后，补抽的分布确是各自的条件后验，则
$$
\mathbb E\!\left[N^{-1}\sum_i\Theta_{j,i}\ \middle|\ T_1,\ldots,T_N,z\right]
= N^{-1}\sum_i a_j(T_i).
$$
由全方差，直接平均右边不会增加抽样方差；若各次补抽在给定路径后独立，减少量恰为 $\mathbb E[N^{-2}\sum_i q_j(T_i)]$。这一步只降低额外抽样噪声；它不会改变 $T$ 链的混合速度，也不能消去尚未进入后验分布的初值偏差。若所求是尾概率而非后验均值，可以相应平均条件尾概率，而不是把均值代进指标函数。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 在例 10.2 中，用二维协方差矩阵而非通用配方表达式重算 $L(t;z)$，给出两个方向的接受概率，并写出它们为何满足流量平衡。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 取简化目标 $T$ 在 $(0,1)$ 上均匀。用 $U=\log T$ 的对称随机游走。从 $T=1/2$ 对应的 $U$ 建议到 $T=1/4$ 对应的 $U'$，应以多大概率接受？反向如何？如果遗漏 Jacobian 会怎样？

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 若对先验支持的每一点都有 $1/5\le L(t;z)\le4/5$，用 $q=(3/4)h+(1/4)g$ 可得到不依赖未知 $Z$ 的哪个总变差上界？不计算具体建议 $h$。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 给定某条长度 $4$ 的 $T$ 路径，第 $j$ 组四次条件均值分别为 $0,1,1,2$，条件方差均为 $2$。求条件平均和逐次独立补抽后再平均时留下的条件方差。它能不能消去 $T$ 路径的抽样波动？

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 保持第六章的 $v_j>0$，尝试把先验换成在 $(0,1)$ 上与 $t^{-1}$ 成比例的因子。说明为什么第六章的正边际似然不能使它变成正规后验，并解释这一点与接受比是否能形式上计算的区别。

</div>
