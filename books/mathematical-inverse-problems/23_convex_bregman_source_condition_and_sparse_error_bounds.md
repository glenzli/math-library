# 第二十三章　凸 Bregman 误差、源条件与稀疏支撑的定量稳定

对于平方范数正则化，频谱源条件能将平滑性和恢复误差联系起来。但若正则项为绝对值和，目标在零坐标处并不可微，且即使两个向量具有相同的非零符号，其绝对值惩罚之间的差别也可能被一个线性项完全抵消。此时直接把“正则项几乎相等”视为向量几乎相等并不安全。本章先定义以指定次梯度为基准的 Bregman 误差，再借一个与数据算子相联系的源条件推导定量误差及残差，最终说明还需要哪些结构才能控制稀疏向量的普通范数误差。

## 23.1 用次梯度移除正则项的一阶变化

令 $X,Y$ 为实 Hilbert 空间，$A:X\to Y$ 为有界线性算子。精确数据 $y=Ax^\dagger$，观测数据 $y^\delta$ 满足 $\|y^\delta-y\|_Y\le\delta$，其中 $x^\dagger$ 是指定的待恢复解。取真凸下半连续函数 $J:X\to(-\infty,+\infty]$，假设 $J(x^\dagger)<\infty$。给参数 $\alpha>0$，设 $x_\alpha^\delta$ 是下式的任一最小解：

$$
\min_{x\in X}\left[\tfrac12\|Ax-y^\delta\|_Y^2+\alpha J(x)\right].
$$

本章一般误差估计假设最小解存在，不将这一点从凸性无条件推出；例如前章有限维绝对值正则化有强制性，故存在性已扣合。

对 $p\in\partial J(x^\dagger)$，定义以 $x^\dagger,p$ 为基准的 Bregman 误差

$$
D_p^J(x,x^\dagger)=J(x)-J(x^\dagger)-\langle p,x-x^\dagger\rangle_X.
$$

根据次梯度定义，它总是非负。但它一般并非距离：不必对称，甚至可以对两个不同的向量取零。

若 $J(x)=\|x\|_X^2/2$，则 $\partial J(x^\dagger)=\{x^\dagger\}$，展开平方得到

$$
D_{x^\dagger}^J(x,x^\dagger)=\tfrac12\|x-x^\dagger\|_X^2.
$$

若 $J(t)=|t|$ 且 $t^\dagger=1,p=1$，则 $D(t,1)=|t|-t$，对所有非负 $t$ 都等于零。这里误差为零只表示正则项沿这个支持斜率没有额外亏量，而不要求 $t=1$。

## 23.2 源条件把支持斜率接到数据空间

假设存在 $w\in Y$ 满足

$$
p=A^*w\in\partial J(x^\dagger).
$$

这称为一种次梯度源条件。它意味着正则项在真解处的一条支持超平面的斜率可以通过数据空间中的向量 $w$ 拉回。对 $J(x)=\|x\|^2/2$，这个条件就是 $x^\dagger=A^*w$；对绝对值正则项，则要求在非零坐标上提供正确符号，在其余坐标上提供绝对值不超过一的分量。

**定理 23.1（Bregman 误差及残差界）。** 在上述源条件下，记 $R=\|Ax_\alpha^\delta-y^\delta\|_Y$、$W=\|w\|_Y$。有

$$
D_p^J(x_\alpha^\delta,x^\dagger)
\le\frac{\delta^2}{2\alpha}+W\delta+\frac{\alpha W^2}{2},
\qquad
R\le\delta+2\alpha W.
$$

**证明。** 最优解的目标值不超过用 $x^\dagger$ 作比较的值，所以

$$
\tfrac12 R^2+\alpha(J(x_\alpha^\delta)-J(x^\dagger))
\le\tfrac12\delta^2.
$$

在左边正则差中加入减去支持超平面项，且利用 $p=A^*w$，

$$
\tfrac12 R^2+\alpha D_p^J(x_\alpha^\delta,x^\dagger)
\le\tfrac12\delta^2-\alpha\langle w,Ax_\alpha^\delta-y\rangle_Y.
$$

把最后的数据差分成 $(Ax_\alpha^\delta-y^\delta)+(y^\delta-y)$，由 Cauchy–Schwarz 和噪声界得到

$$
\tfrac12 R^2+\alpha D_p^J
\le\tfrac12\delta^2+\alpha W R+\alpha W\delta.
$$

移项完成平方：

$$
\frac12(R-\alpha W)^2+\alpha D_p^J
\le\frac12(\delta+\alpha W)^2.
$$

丢掉非负平方项并除以 $\alpha$ 得 Bregman 误差界；丢掉非负 Bregman 项，推出 $|R-\alpha W|\le\delta+\alpha W$，于是 $R\le\delta+2\alpha W$。$\square$

若 $\delta>0$，取参数 $\alpha=c\delta$，$c>0$ 为固定数，则

$$
D_p^J(x_\alpha^\delta,x^\dagger)
\le\delta\left(\frac1{2c}+W+\frac{cW^2}{2}\right),
\qquad R\le(1+2cW)\delta.
$$

这明确给出 Bregman 误差为 $O(\delta)$ 的充分条件。若 $W>0$，上述括号作为 $c$ 的函数在 $c=1/W$ 时取最小值 $2W$；但这只是这个理论上界的最优参数，并不证明它对有限样本、其他误差度量或未知源常数时也是实际最优参数。

如果正则项是平方范数，由于 Bregman 误差就是误差范数平方的一半，这一界推出普通范数误差至多为 $O(\sqrt\delta)$。对于绝对值惩罚，不能直接这样转换，需要更仔细利用支撑结构。

## 23.3 绝对值惩罚控制非支撑泄漏

现在取有限维 $X=\mathbb R^d$，$Y=\mathbb R^m$，$J(x)=\|x\|_1$，记真解的支撑集为 $S=\{i:x_i^\dagger\ne0\}$。假定存在源向量 $w$，使 $p=A^\mathsf Tw$ 满足

$$
p_i=\operatorname{sign}(x_i^\dagger)\ (i\in S),\qquad
|p_i|\le\gamma<1\ (i\notin S).
$$

$\gamma$ 是一个固定的严格余量参数。

**引理 23.2（支撑外的绝对值误差）。** 对任意 $x$，

$$
D_p^{\|\cdot\|_1}(x,x^\dagger)
\ge(1-\gamma)\|x_{S^c}\|_1.
$$

**证明。** Bregman 误差可以逐坐标求和。对于 $i\in S$，

$$
|x_i|-|x_i^\dagger|-p_i(x_i-x_i^\dagger)
=|x_i|-p_i x_i\ge0,
$$

因为 $p_i$ 是真解坐标的符号，且 $p_i x_i^\dagger=|x_i^\dagger|$。对于 $i\notin S$，真解坐标为零，单项正是 $|x_i|-p_i x_i\ge(1-\gamma)|x_i|$。两类项相加得结论。$\square$

当 $x$ 在支撑内的符号没有改变时，支撑内这一部分 Bregman 误差恰为零。因此它特别适合检测新出现的支撑外系数和错误改变的符号，却未必检查正确支撑上的幅度误差。例如将所有真解的非零值同时乘二，符号仍未变，支撑内 Bregman 误差仍为零。这是它与平方范数误差的重要区别。

## 23.4 数据稳定性与支撑列的单射条件

设 $S$ 非空，且由支撑列组成的 $A_S$ 单射。令

$$
\sigma_S=\inf_{\|z\|_2=1}\|A_Sz\|_2>0,\qquad
\kappa=\max_{1\le i\le d}\|Ae_i\|_2.
$$

有限维单射保证 $\sigma_S$ 正，$\kappa$ 是各数据列的最大欧氏范数。

**定理 23.3（严格源证书下的普通向量误差）。** 对任意正则化最小者 $x=x_\alpha^\delta$，记

$$
B_\alpha=\frac{\delta^2}{2\alpha}+W\delta+\frac{\alpha W^2}{2}.
$$

在引理23.2 的严格源条件和上述支撑列单射条件下，

$$
\|x-x^\dagger\|_2\le
\frac{2\delta+2\alpha W}{\sigma_S}
+\left(1+\frac{\kappa}{\sigma_S}\right)\frac{B_\alpha}{1-\gamma}.
$$

因此取 $\alpha=c\delta$，普通向量误差具有 $O(\delta)$ 的界。

**证明。** 支撑外的 $\ell^1$ 误差由引理23.2 和定理23.1 给出

$$
\|x_{S^c}\|_1\le B_\alpha/(1-\gamma).
$$

记 $e_S=x_S-x_S^\dagger$。由 $A_S e_S=A(x-x^\dagger)-A_{S^c}x_{S^c}$ 和支撑单射下界，

$$
\begin{aligned}
\sigma_S\|e_S\|_2
&\le \|Ax-y\|_2+\|A_{S^c}x_{S^c}\|_2\\
&\le R+\delta+\kappa\|x_{S^c}\|_1\\
&\le2\delta+2\alpha W+\kappa B_\alpha/(1-\gamma).
\end{aligned}
$$

第二步使用每列范数界 $\kappa$。最后以
$\|x-x^\dagger\|_2\le\|e_S\|_2+\|x_{S^c}\|_1$ 合并，得到所述表达式。代入 $\alpha=c\delta$，两部分均为 $O(\delta)$。$\square$

这个结论不要求整个数据算子 $A$ 单射，只要求正确支撑列之间没有非平凡线性依赖。若真解非零坐标的最小绝对值为 $\eta>0$，当普通向量误差小于 $\eta$ 时，估计在这些非零坐标上的符号必正确。但这里仅控制支撑外系数的总量，并未证明它们恰好全部为零；严格的支撑识别还可能需要其他条件。若 $S$ 为空集，单独使用引理23.2 已直接控制全向量，不必定义空支撑的 $\sigma_S$。

## 习题

<div data-mb-exercise="ch23-ex01">

若 $J(x)=\|x\|_X^2/2$ 且 $p=x^\dagger$，证明 Bregman 误差等于向量误差平方的一半。再用定理23.1 和 $\alpha=c\delta$ 说明可得什么普通范数误差量级。

</div>

<div data-mb-exercise="ch23-ex02">

取噪声界 $\delta=1/100$、$\alpha=1/50$、源向量范数 $W=3$。根据定理23.1 分别计算 Bregman 误差和数据残差的显式上界。

</div>

<div data-mb-exercise="ch23-ex03">

令 $A=(1\ \ 0)$、$x^\dagger=(1,0)$、$J(x)=\|x\|_1$。给出源向量 $w$ 和严格支撑余量，取 $0<\delta<1/2$、$\alpha=\delta$、$y^\delta=1+\varepsilon$ 且 $|\varepsilon|\le\delta$，求准确的最小者，计算普通误差和 Bregman 误差。

</div>

<div data-mb-exercise="ch23-ex04">

令 $A=(1\ \ 1)$，$x^\dagger=(1,1)$，$y=2$，正则项为绝对值和。证明源条件成立，但指出支撑单射性不成立。对 $0<\alpha<2$ 且无噪声，构造一个正则化最小者，其 Bregman 误差为零而普通向量误差不随 $\alpha\to0$ 消失。

</div>

<div data-mb-exercise="ch23-ex05">

设某有限维反问题已有严格源证书，且 $W=2,\gamma=1/2,\sigma_S=1,\kappa=1$。取 $\alpha=\delta>0$，计算定理23.3 的普通向量误差上界。若真解非零坐标的最小绝对值是 $1/10$，给出一个充分保证这些坐标符号不变的噪声水平条件。

</div>
