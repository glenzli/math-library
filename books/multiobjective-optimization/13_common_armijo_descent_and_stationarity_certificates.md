# 第十三章　每步都下降，离 Pareto 临界点还有多远

上一章找到了共同下降方向，却没有告诉我们一步该走多长。比如朝横轴下降，走太长便可能从横轴的一边跳到另一边，新的损失并没有减小。这里从一个试探步长出发，让所有目标都通过同一条下降检查才接受。共同检查只要失败就缩步，最后算的不只是「这一步行不行」，还包括多少步之内一定会碰到一个较小的一阶残差。

## 13.1 试探、缩步、再试

设各目标 $f_i:\mathbb R^n\to\mathbb R$ 可微且梯度有共同 Lipschitz 界 $L>0$，即
$$
\|\nabla f_i(x)-\nabla f_i(y)\|\le L\|x-y\| .
$$
这里不要求各目标凸。取 $0<\sigma,\beta<1$、初始试探步长 $\bar\alpha>0$，并用上一章的 $p(x)$ 和 $\mu(x)=\|p(x)\|$。在迭代点 $x_j$ 若 $\mu(x_j)=0$ 就停止；否则取 $d_j=-p(x_j)$，依次试 $\bar\alpha,\beta\bar\alpha,\beta^2\bar\alpha,\ldots$，直到全部目标满足
$$
f_i(x_j+\alpha d_j)\le f_i(x_j)-\sigma\alpha\mu(x_j)^2
\qquad (1\le i\le m).
\tag{13.1}
$$
令 $x_{j+1}=x_j+\alpha d_j$。这个规则是共同的 Armijo 回溯；右端的预期下降量选择为每个目标一阶下降量共有的保守值，而不是要求它们实际下降一样多。

**命题 13.1（回溯会停，步长还有统一下界）。** 每次试探都在有限轮后接受；每个接受步长满足
$$
\alpha\ge \underline\alpha
=\min\left\{\bar\alpha,\frac{2\beta(1-\sigma)}L\right\}>0.
\tag{13.2}
$$

**证明。** 沿线段对梯度作积分，并用 Lipschitz 界：
$$
f_i(x+\alpha d)
\le f_i(x)+\alpha\langle\nabla f_i(x),d\rangle+\frac L2\alpha^2\|d\|^2.
$$
对于 $d=-p(x)$，由 (12.1) 有 $\langle\nabla f_i(x),d\rangle\le-\mu(x)^2$、$\|d\|=\mu(x)$。当 $0<\alpha\le A:=2(1-\sigma)/L$ 时，这就保证 (13.1) 对所有目标成立。如果 $\bar\alpha\le A$，第一次即成功。否则在几何序列中首次降到 $A$ 或以下的步长大于 $\beta A$（它的上一步大于 $A$）。实际算法最迟在这一步接受，所以步长不小于 (13.2)。证毕。

## 13.2 一项有下界就能做残差估计

**定理 13.2（最小残差的迭代界）。** 若至少有一项目标 $f_r$ 在初始共同下水平集 $\{x:f_i(x)\le f_i(x_0)\ \text{对所有 }i\}$ 上有有限下界 $\ell$，则
$$
\sum_{j=0}^{N-1}\mu(x_j)^2
\le\frac{f_r(x_0)-\ell}{\sigma\underline\alpha},
\qquad
\min_{0\le j<N}\mu(x_j)
\le\sqrt{\frac{f_r(x_0)-\ell}{\sigma\underline\alpha N}} .
\tag{13.3}
$$
若迭代无限进行，则 $\mu(x_j)\to0$，每个聚点均为 Pareto 临界点，即梯度凸包含原点。若已有限停止，可把停点重复延拓，残差为零。

**证明。** 由于 (13.1)，每一步都留在共同下水平集。对 $f_r$ 连续相加，使用统一步长下界便得到平方残差和的上界；取最小值得第二个界。非负项的部分和有界，所以其项趋于零。还需检查 $\mu$ 的连续性：取实现 $p(y)$ 的一组权重 $\lambda$，则在 $x$ 的同一权重形成一个候选组合，有
$$
\mu(x)\le\left\|\sum_i\lambda_i\nabla f_i(x)\right\|
\le \mu(y)+\sum_i\lambda_i\|\nabla f_i(x)-\nabla f_i(y)\|
\le\mu(y)+L\|x-y\|.
$$
互换 $x,y$ 得 $|\mu(x)-\mu(y)|\le L\|x-y\|$，故任意收敛的子序列的极限残差为零。证毕。

(13.3) 控制的是**前 $N$ 步中最小残差**，并不保证最后一步就是最好的一步。若某个目标的初始下水平集有界，迭代必有聚点；但残差趋于零本身没有给出整列点的收敛，也没有把非凸问题的临界点变成全局 Pareto 有效点。

## 13.3 梯度有误差，方向还可靠吗

设计算所得梯度 $\widetilde g_i$ 有确定误差界 $\|\widetilde g_i-g_i\|\le\varepsilon$。用这些近似梯度的凸包得到最短向量 $\widetilde p$，记 $\widetilde\mu=\|\widetilde p\|$。

**命题 13.3（近似梯度的下降与残差证书）。** 有 $|\widetilde\mu-\mu(x)|\le\varepsilon$。若 $\widetilde\mu>\varepsilon$，则 $d=-\widetilde p$ 仍是共同下降方向，并且
$$
\langle g_i,d\rangle\le-\widetilde\mu(\widetilde\mu-\varepsilon)
\quad\text{对所有 }i .
\tag{13.4}
$$
在梯度 Lipschitz 条件下，只要
$$
0<\alpha\le\frac{2(1-\sigma)}L
\left(1-\frac{\varepsilon}{\widetilde\mu}\right),
$$
真实目标都满足 $f_i(x+\alpha d)\le f_i(x)-\sigma\alpha\widetilde\mu(\widetilde\mu-\varepsilon)$。

**证明。** 两组凸包中使用同一权重的两个向量之差的范数至多 $\varepsilon$；先用一方的最小组合在另一方比，再互换，得距离的误差界。对近似梯度运用 (12.1) 得 $\langle\widetilde g_i,-\widetilde p\rangle\le-\widetilde\mu^2$，再把梯度误差乘以 $\|\widetilde p\|$ 加回，即得 (13.4)。将 (13.4) 代入命题 13.1 所用的积分上界，并用 $\|d\|^2=\widetilde\mu^2$，就得到步长条件。证毕。

所以 $\widetilde\mu$ 接近读数误差时，不能仍按无误差的下降量猛走一步；如果 $\widetilde\mu\le\varepsilon$，倒可以认证真实残差不大于 $2\varepsilon$。这把「还要不要更精确地读梯度」和「真正到临界点了吗」分开了。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1（跨过横轴的第一步）。** 对上一章的两个平面二次目标，从 $(0,2)$ 开始，设 $\bar\alpha=1,\beta=1/2,\sigma=1/4$。求共同下降方向、试探过程与接受后的新点。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2（看看步长下界能不能再紧）。** 取两个相同的一维目标 $f_i(x)=3x^2$，$x\ne0$，仍取 $\bar\alpha=1,\beta=1/2,\sigma=1/4$。精确求出所有满足 (13.1) 的正步长，给出回溯实际接受的步长并与 (13.2) 比较。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3（由一个目标的预算反推步数）。** 若已经知道 $f_r(x_0)-\ell\le 8,\ \underline\alpha=1/8,\ \sigma=1/4$，根据 (13.3) 至少给多少步才能保证见过一个 $\mu(x_j)\le1/10$ 的点？为什么不需要逐一给其余目标找下界？

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4（测出来的凸包过不了原点）。** 已知近似梯度为 $(2,0),(0,2)$，误差界 $\varepsilon=1/2$。算出 $\widetilde p$，由 (13.4) 给每个真实目标的方向导数统一上界。若误差界改为 $2$，举一组可能的真实梯度，说明原方向未必还是共同下降方向。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5（有边界就不能直接走负梯度）。** 在约束 $x\in[0,\infty)$ 下，取 $f_1(x)=x,\ f_2(x)=2x$，说明为什么在 $x=0$ 直接使用上一章的 $d=-p$ 不行。推广到闭凸约束集 $S$ 和当前点 $x\in S$，在 $x+d\in S$ 下最小化 (12.2)。证明若最小点 $d_*$ 非零，就有 $\max_i\langle g_i,d_*\rangle\le-\|d_*\|^2$；若最小点为零，说明不存在怎样的可行方向。

</div>
