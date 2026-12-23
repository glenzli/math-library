# 第十五章　共同改善缺口与凸问题的迭代速率

梯度残差小，告诉我们眼前没有明显的共同下降方向，但读者可能更想问：如果允许把点移到任何别处，所有目标还可能一起减少多少？这个问题不是替多目标挑一套固定权重，而是用最吃亏的那一项来衡量每个候选。由此得到一个在弱有效点恰为零的全局缺口。本章跟踪同一个候选点在每一步的距离变化，得到普通凸情形的倒步数界，再看强凸怎样把它变成几何衰减。

## 15.1 用最少改善的目标定义缺口

设各 $f_i:\mathbb R^n\to\mathbb R$ 凸可微、梯度同有 Lipschitz 常数 $L>0$。沿用[第十二章](12_gradient_hulls_and_pareto_stationarity.md)的最短梯度凸组合 $p(x)$ 与残差 $\mu(x)=\|p(x)\|$。定义
$$
\mathcal G(x)=\sup_{z\in\mathbb R^n}\min_i\,[f_i(x)-f_i(z)] .
$$
取 $z=x$ 得 $\mathcal G(x)\ge0$；$\mathcal G(x)=0$ 当且仅当没有 $z$ 在每项上都严格降低，即 $x$ 弱 Pareto 有效。对一般无下界的目标，这个上确界允许为 $+\infty$。若初始共同下水平集 $S_0$ 紧，则对任何 $x\in S_0$，只需在 $S_0$ 上求上确界：任何外点有一项大于初始值，故不产生正缺口。

本章用步长 $0<\alpha_j\le 1/L$ 的更新 $x_{j+1}=x_j-\alpha_jp(x_j)$；若有限停止，则按常值延长。该限制确保以下特定下降量，不把第十三章所有可能的接受步长都当成满足它。

**定理 15.1（凸情形的缺口上界）。** 若 $S_0$ 包含于以 $x_0$ 为中心、半径为 $R$ 的球内，则对 $k\ge1$，
$$
\mathcal G(x_k)\le\frac{R^2}{2\sum_{j=0}^{k-1}\alpha_j}.
$$
因此常步长 $1/L$ 时给出 $LR^2/(2k)$ 的最后一步缺口界。

**证明。** 梯度 Lipschitz 界与 $\langle\nabla f_i(x),p(x)\rangle\ge\|p(x)\|^2$ 给
$$
f_i(x^+)\le f_i(x)-\frac{\alpha}{2}\|p(x)\|^2
\quad(x^+=x-\alpha p(x),\ \alpha\le1/L).
$$
取任一 $z$，把各差 $f_i(x^+)-f_i(z)$ 按表示 $p(x)$ 的凸组合权重 $w_i$ 平均。最小差不超过该平均；各项由凸性满足 $f_i(x)-f_i(z)\le\langle\nabla f_i(x),x-z\rangle$。因此
$$
2\alpha\min_i[f_i(x^+)-f_i(z)]
\le 2\alpha\langle p(x),x-z\rangle-\alpha^2\|p(x)\|^2
=\|x-z\|^2-\|x^+-z\|^2 .
$$
所有目标沿轨迹非增，所以把左边的 $x^+$ 统一换成最终的 $x_k$ 只会降低它。逐步相加后右边望远镜相消，得 $2(\sum_j\alpha_j)\min_i[f_i(x_k)-f_i(z)]\le\|x_0-z\|^2$。因为所有 $x_k\in S_0$，只需取 $z\in S_0$ 的上确界，于是有界。这没有要求步与步之间的组合权重相同。

## 15.2 强凸把残差变成误差证书

**定理 15.2（强凸的几何衰减）。** 若所有目标还具有共同的强凸模数 $\kappa>0$，则
$$
\frac{\mu(x)^2}{2L}\le\mathcal G(x)\le\frac{\mu(x)^2}{2\kappa},\qquad
\mathcal G(x_{j+1})\le(1-\kappa\alpha_j)\mathcal G(x_j).
$$

**证明。** 在缺口的候选中取 $z=x-p(x)/L$，利用前面的逐项下降式得下界。用任一表示 $p(x)$ 的权重 $w_i$，强凸性给
$$
\min_i[f_i(x)-f_i(z)]
\le\sum_iw_i[f_i(x)-f_i(z)]
\le\langle p(x),x-z\rangle-\frac\kappa2\|x-z\|^2
\le\frac{\mu(x)^2}{2\kappa}.
$$
最后一步为配方，取 $z$ 上确界即得上界。任意允许的更新步在所有目标上至少下降 $\alpha_j\mu(x_j)^2/2$，故对每个 $z$ 的最小改善值也至少降低这一数；对 $z$ 取上确界得到 $\mathcal G(x_{j+1})\le\mathcal G(x_j)-\alpha_j\mu(x_j)^2/2$。代入刚证的上界即得几何因子。强凸系数不超过梯度 Lipschitz 常数，因此因子非负。

这个缺口同时约束所有目标的共同改善，并不声称逐项目标到各自最优值的差都小。更一般的含非光滑项的做法，可参看 [Tanabe、Fukuda 与 Yamashita 的近端梯度速率研究](https://arxiv.org/abs/2010.08217)；本章只推导光滑凸情形，未使用加速方案。

## 习题

<div data-mb-exercise="ch15-ex01">

**习题 15.1。** 设 $f_1(x)=(x-1)^2/2$、$f_2(x)=(x+1)^2/2$。计算所有 $x$ 的 $\mathcal G(x)$，再比较区间外常步长 $0<\alpha<1$ 时的实际衰减因子和定理的因子。

</div>

<div data-mb-exercise="ch15-ex02">

**习题 15.2。** 给一个没有有限缺口的凸光滑例子。为什么“取 $z=x$ 得到零”不等价于上确界一定有限？

</div>

<div data-mb-exercise="ch15-ex03">

**习题 15.3。** 若 $0<\alpha_j\le1/L$ 但 $\alpha_j=A/(j+1)$，$0<A\le1/L$，定理 15.1 给什么速率？若知道步长始终至少为 $\alpha_*>0$，结论如何变化？

</div>

<div data-mb-exercise="ch15-ex04">

**习题 15.4。** 当 $L=5,\kappa=1/2$ 时，问残差至多多少可保证 $\mathcal G(x)\le10^{-4}$；反过来若已知该缺口不超过 $10^{-4}$，残差至多多少？

</div>

<div data-mb-exercise="ch15-ex05">

**习题 15.5。** 对强凸情形，步长固定为 $0<\alpha<1/L$。证明步长向量的范数可求和，并给出距离最终极限点的几何尾界。

</div>
