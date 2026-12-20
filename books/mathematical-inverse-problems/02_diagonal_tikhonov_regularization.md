# 第二章　对角模型中的 Tikhonov 正则化

把两个未知量分别乘以 $1$ 和 $10^{-3}$，再把结果记下来。若原来的两个量是 $(1,0)$，准确的记录也是 $(1,0)$。现在第二项多记了 $10^{-3}$。逐项相除得到 $(1,1)$：这个答案与手头的记录完全吻合，第二个未知量却整整错了 $1$。残差为零，并不意味着重建得准。

这就是前章看到的噪声放大。若某个坐标满足 $y_j=\sigma_j x^\dagger_j$，且 $\sigma_j>0$，把含误差的记录 $y_j+\eta_j$ 除以 $\sigma_j$，所得结果就比原值多出 $\eta_j/\sigma_j$。对角元越小，一点记录误差就越容易被误认为未知量的大幅变化。我们换一种判据：允许答案与记录有些出入，同时给解的大小计入一笔代价。这样做能压住噪声，但同一笔代价也可能把真实的信号压小。下面把这两种影响分别算出来。

## 2.1 把残差与解的大小一起计价

本章的序列取实值，下标从 $1$ 开始。记
$$
\ell^2=\left\{x=(x_j)_{j\ge 1}:\sum_{j=1}^{\infty}|x_j|^2<\infty\right\},
\qquad
\|x\|^2=\sum_{j=1}^{\infty}|x_j|^2.
$$
用 $e_j$ 表示第 $j$ 项为 $1$、其余项为 $0$ 的序列。给定非负对角元 $0\le \sigma_j\le M<\infty$，定义 $(Ax)_j=\sigma_j x_j$。因为 $\|Ax\|^2\le M^2\|x\|^2$，所以 $A$ 把 $\ell^2$ 映到 $\ell^2$。对角元不必递减，也允许为零。

在第 $j$ 个坐标把解改动 $t$，数据只会改动 $\sigma_j t$。当 $\sigma_j$ 很小时，两个相差不少的候选解，在观测上可能很难区分。若只比较残差，就可能为了一点拟合上的改善，接受一个大得多的解。

**定义 2.1（Tikhonov 泛函与正则化解）。** 设 $A$ 是 $\ell^2$ 上具有非负有界对角元的算子。给定记录 $g\in\ell^2$ 和参数 $\alpha>0$，定义
$$
J_\alpha(x;g)=\|Ax-g\|^2+\alpha\|x\|^2,\qquad x\in\ell^2.
$$
使 $J_\alpha(\,\cdot\,;g)$ 在 $\ell^2$ 上达到最小值的 $x$，称为参数 $\alpha$ 下的 Tikhonov 正则化解。这里不要求 $g$ 能被某个 $Ax$ 精确拟合。

回到开头的两个量。从 $(1,0)$ 改成 $(1,1)$，残差平方减少 $10^{-6}$，解的范数平方却增加 $1$。在新判据里，前者省下 $10^{-6}$，后者多付 $\alpha$。当然，候选解不限于这两个：第二项可以取中间值，第一项也可以改动。配方能一次比较所有候选。

## 2.2 从逐坐标配方得到唯一最小解

**命题 2.2（唯一最小解的坐标公式）。** 设 $A$ 是 $\ell^2$ 上的对角算子，且 $0\le\sigma_j\le M<\infty$。对任意 $g\in\ell^2$ 和 $\alpha>0$，定义 2.1 中的泛函有唯一最小解。记这个解为 $R_\alpha g$，则
$$
(R_\alpha g)_j=\frac{\sigma_j}{\sigma_j^2+\alpha}\,g_j,\qquad j\ge1.
\tag{2.1}
$$

**证明。** 先记 $q_j=\sigma_j g_j/(\sigma_j^2+\alpha)$。由于 $|q_j|\le (M/\alpha)|g_j|$，有 $\sum_j|q_j|^2\le (M/\alpha)^2\|g\|^2<\infty$。这一步保证逐项算出的候选 $q$ 确实属于 $\ell^2$。

合并每一项中 $x_j^2$ 的系数，再配方，得到
$$
(\sigma_j x_j-g_j)^2+\alpha x_j^2
=(\sigma_j^2+\alpha)(x_j-q_j)^2
+\frac{\alpha}{\sigma_j^2+\alpha}|g_j|^2.
$$
末项与 $x_j$ 无关，且不超过 $|g_j|^2$。取 $x=q$ 时，右边的第一项逐项为零。用任意 $x\in\ell^2$ 的前 $N$ 项之和减去 $q$ 的前 $N$ 项之和，再令 $N\to\infty$。两边的泛函均有限，因而
$$
J_\alpha(x;g)-J_\alpha(q;g)
=\sum_{j=1}^{\infty}(\sigma_j^2+\alpha)|x_j-q_j|^2
\ge \alpha\|x-q\|^2.
$$
所以 $q$ 使泛函达到最小值。若另一个 $x$ 也达到最小值，上式和 $\alpha>0$ 迫使 $\|x-q\|=0$，即 $x=q$。

如果 $\sigma_j=0$，不管怎样选 $x_j$，这一项的残差平方都是 $|g_j|^2$。公式 (2.1) 取 $x_j=0$，是因为这样不增加惩罚，而不是因为数据告诉了我们这个未知量是零。若所有对角元都为零，最小解就是零序列。

**反例 2.3（去掉惩罚后，最小值可能取不到）。** 令 $\sigma_j=2^{-j}$，$g_j=2^{-j}$，其中 $j\ge1$。在 $\ell^2$ 上，$\|Ax-g\|^2$ 的下确界是 $0$，但没有最小解。

**证明。** $g$ 平方可和，因为 $\sum_j4^{-j}<\infty$。取 $x^{(N)}$ 的前 $N$ 项为 $1$、其余为 $0$，则 $x^{(N)}\in\ell^2$，而
$$
\|Ax^{(N)}-g\|^2=\sum_{j>N}4^{-j}\longrightarrow0.
$$
残差平方非负，所以下确界为 $0$。若有 $x\in\ell^2$ 达到它，就必须有 $2^{-j}x_j=2^{-j}$ 对每个 $j$ 成立。逐项相除得到 $x_j=1$，但这一序列不属于 $\ell^2$。困难不在于某一项不能除，而在于除完以后拼不成允许的解。

## 2.3 数据误差会被放大多少

固定参数 $\alpha$，对两份记录分别重建。此时要比较的是两个重建之差，而不是其中某个重建与真解之差。前一种比较只问：数据改动一点，答案会变多少？

**命题 2.4（噪声放大上界）。** 设 $A$ 是 $\ell^2$ 上具有非负有界对角元 $\sigma_j$ 的算子。对任意 $\alpha>0$ 和 $g,h\in\ell^2$，命题 2.2 所定义的重建满足
$$
\|R_\alpha g-R_\alpha h\|\le \frac{1}{2\sqrt{\alpha}}\|g-h\|.
\tag{2.2}
$$
如果某个 $\sigma_k=\sqrt{\alpha}$，这个上界可以取到等号。

**证明。** 由 $(\sigma_j-\sqrt{\alpha})^2\ge0$，有 $\sigma_j^2+\alpha\ge2\sigma_j\sqrt{\alpha}$，所以
$$
0\le\frac{\sigma_j}{\sigma_j^2+\alpha}\le\frac{1}{2\sqrt{\alpha}}.
$$
对 $g,h$ 分别使用命题 2.2 的公式 (2.1)，再相减。第 $j$ 项的差是 $g_j-h_j$ 乘以上述系数。将各项的平方相加并开方，得到 (2.2)。若 $\sigma_k=\sqrt{\alpha}$，取 $g-h=t e_k$，其中 $t\ne0$，唯一非零的差恰好乘以 $1/(2\sqrt{\alpha})$，所以取等号。

对 $\sigma_j>0$，还可以把 (2.1) 看成先直接相除，再乘以 $\sigma_j^2/(\sigma_j^2+\alpha)$。当 $\sigma_j^2\le\alpha$ 时，这个比例至多为 $1/2$；当 $\sigma_j^2$ 远大于 $\alpha$ 时，被减掉的比例 $\alpha/(\sigma_j^2+\alpha)$ 就很小。这种缩减作用在整项记录上，不能只缩掉噪声而保留信号。

## 2.4 准确数据也会有偏差

为了看清误差从哪里来，可以在真解与带噪重建之间插入一个中间量：用同一个参数处理准确数据得到的重建。带噪重建与它的差来自数据扰动；它与真解的差叫作**确定性偏差**。这里的偏差不是统计平均，即使完全没有噪声也可能存在。

**命题 2.5（误差分解）。** 设 $A$ 是 $\ell^2$ 上具有非负有界对角元 $\sigma_j$ 的算子。给定真解 $x^\dagger\in\ell^2$ 和扰动 $\eta\in\ell^2$，设 $\|\eta\|\le\delta$、$\delta\ge0$，并记 $y=Ax^\dagger$、$y^\delta=y+\eta$。对每个 $\alpha>0$，确定性偏差 $b_\alpha=R_\alpha y-x^\dagger$ 满足
$$
R_\alpha y^\delta-x^\dagger=R_\alpha\eta+b_\alpha,
\qquad
(b_\alpha)_j=-\frac{\alpha}{\sigma_j^2+\alpha}x^\dagger_j .
\tag{2.3}
$$
把 $x^\dagger$ 在 $\sigma_j=0$ 的坐标置零，所得序列记为 $x^\dagger_+$，并令 $x^\dagger_0=x^\dagger-x^\dagger_+$。对 $b_\alpha$ 做同样的置零，得到 $b_{\alpha,+}$。则 $b_\alpha=b_{\alpha,+}-x^\dagger_0$，并且
$$
\begin{aligned}
\|R_\alpha y^\delta-x^\dagger\|^2
&=\|R_\alpha\eta+b_{\alpha,+}\|^2+\|x^\dagger_0\|^2,\\
\|R_\alpha y^\delta-x^\dagger_+\|
&\le \frac{\delta}{2\sqrt{\alpha}}+\|b_{\alpha,+}\|.
\end{aligned}
\tag{2.4}
$$

**证明。** 公式 (2.1) 对 $y^\delta$、$y$ 和 $\eta$ 都适用。因为每一项都是把输入乘以固定系数，所以 $R_\alpha y^\delta-R_\alpha y=R_\alpha\eta$。再把 $y_j=\sigma_j x_j^\dagger$ 代入 (2.1)，减去 $x_j^\dagger$，便得到 (2.3)。

在 $\sigma_j=0$ 的坐标上，$(b_\alpha)_j=-x_j^\dagger$，而 $(R_\alpha\eta)_j=0$。因此 $R_\alpha\eta+b_{\alpha,+}$ 与 $x^\dagger_0$ 没有共同的非零坐标，按坐标求平方和即得 (2.4) 的第一式。另一方面，$R_\alpha y^\delta-x^\dagger_+=R_\alpha\eta+b_{\alpha,+}$。用三角不等式，再对输入 $\eta$ 和 $0$ 应用命题 2.4，得到第二式。

能够直接分开平方的是正对角坐标与零对角坐标。噪声项与偏差项若落在同一个坐标，可能相互抵消，也可能叠加，不能把它们的范数平方直接相加。

**例题 2.6（同一份记录，两种参数）。** 设 $\sigma_1=1$、$\sigma_2=10^{-3}$，其余对角元为零。真解为 $e_1$，记录为 $y^\delta=e_1+10^{-3}e_2$。分别取 $\alpha=10^{-6}$ 和 $\alpha=10^{-4}$，求重建，并比较噪声项与确定性偏差。

**解。** 准确数据是 $e_1$，扰动是 $10^{-3}e_2$。由命题 2.2 和命题 2.5，
$$
R_\alpha y^\delta=\frac{1}{1+\alpha}e_1+
  \frac{10^{-6}}{10^{-6}+\alpha}e_2,\qquad
b_\alpha=-\frac{\alpha}{1+\alpha}e_1.
$$
重建的第二项全来自噪声。当 $\alpha=10^{-6}$ 时，它等于 $1/2$，恰好达到命题 2.4 的上界 $10^{-3}/(2\sqrt{\alpha})$。当 $\alpha$ 增为 $10^{-4}$ 时，它降到 $1/101$，但第一项的偏差绝对值从 $10^{-6}/(1+10^{-6})$ 增至 $10^{-4}/(1+10^{-4})$。这个例子中，较大的参数把第二项的噪声压得更低，也把第一项的真实信号压得更多。

## 2.5 参数趋零时能恢复什么

随着记录变准，可以考虑逐渐减小 $\alpha$，让准确数据受到的缩减少一些。但命题 2.4 的放大上界会随之升高。参数不但要趋于零，还要给数据误差留下足够的下降余地。

**命题 2.7（固定真解的恢复）。** 设 $A$ 是 $\ell^2$ 上具有非负有界对角元 $\sigma_j$ 的算子，固定 $x^\dagger\in\ell^2$，令 $y=Ax^\dagger$。将 $x^\dagger$ 在 $\sigma_j=0$ 的坐标置零，得到 $x^\dagger_+$。则当 $\alpha\downarrow0$ 时，$R_\alpha y$ 在范数下趋于 $x^\dagger_+$。若对充分小的 $\delta>0$ 选取 $\alpha(\delta)>0$，且
$$
\alpha(\delta)\longrightarrow0,\qquad
\frac{\delta}{\sqrt{\alpha(\delta)}}\longrightarrow0
\qquad(\delta\downarrow0),
$$
则
$$
\lim_{\delta\downarrow0}
\ \sup_{\substack{\eta\in\ell^2\\\|\eta\|\le\delta}}
\|R_{\alpha(\delta)}(y+\eta)-x^\dagger_+\|=0.
$$

**证明。** 按命题 2.5，准确数据的重建与 $x^\dagger_+$ 的差正是 $b_{\alpha,+}$，且
$$
\|b_{\alpha,+}\|^2
=\sum_{\sigma_j>0}
\left(\frac{\alpha}{\sigma_j^2+\alpha}\right)^2|x^\dagger_j|^2.
$$
给定 $\varepsilon>0$，由 $x^\dagger\in\ell^2$，可取 $N$ 使 $\sum_{j>N}|x^\dagger_j|^2<\varepsilon^2/2$。括号里的系数不超过 $1$，所以不论 $\alpha$ 多大，上式的尾部都小于 $\varepsilon^2/2$。在前 $N$ 项中，每个参与求和的 $\sigma_j$ 都固定且为正，对应系数随 $\alpha\downarrow0$ 趋于零。有限项之和因此也趋于零；若没有正对角元参与这部分求和，该和本来就是零。于是对充分小的 $\alpha$，有 $\|b_{\alpha,+}\|<\varepsilon$。

再用 (2.4) 的第二式。取 $\alpha=\alpha(\delta)$ 后，偏差项由刚才的结论趋于零，噪声项上界由参数条件趋于零。右边不依赖具体的 $\eta$，因此取上确界后仍趋于零。

例如，可对 $\delta>0$ 取 $\alpha(\delta)=\delta$。如果没有零对角元，极限就是 $x^\dagger$；如果有，准确数据也只能确定正对角坐标。事实上，任意满足 $Ax=y$ 的 $x$ 在正对角坐标上都等于 $x^\dagger_+$，其余坐标只会增加范数平方。因此 $x^\dagger_+$ 是精确解中唯一范数最小的一个。

**反例 2.8（偏差不一定在单位球上一致趋零）。** 取 $\sigma_j=2^{-j}$，其中 $j\ge1$。虽然每个对角元都为正，但对每个 $\alpha>0$，
$$
\sup_{\substack{x^\dagger\in\ell^2\\\|x^\dagger\|\le1}}
\|R_\alpha Ax^\dagger-x^\dagger\|=1.
$$

**证明。** 由命题 2.5 的公式 (2.3)，每个偏差系数的绝对值都不超过 $1$，故上确界至多为 $1$。取真解 $x^\dagger=e_j$，偏差范数就是 $\alpha/(4^{-j}+\alpha)$。固定 $\alpha>0$ 并令 $j\to\infty$，这个数趋于 $1$，故上确界等于 $1$。

命题 2.7 可以先固定真解，再截掉它很小的尾部。这里取上确界时，真解却可以换到任意靠后的坐标，整个范数都落在尾部。这正是两种结论的区别。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1** 设 $A$ 的对角元为 $(2,\tfrac12,0,0,\ldots)$，取 $\alpha=1$、$g=(4,1,3,0,\ldots)$。求 $J_1(\,\cdot\,;g)$ 的最小解和最小值。若只把 $g_3$ 改成任意实数 $t$，两者如何变化？

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2** 设 $A$ 的对角元 $\sigma_j$ 非负有界，固定 $\alpha>0$。定义
$$
L_\alpha=\sup_{\substack{g,h\in\ell^2\\g\ne h}}
\frac{\|R_\alpha g-R_\alpha h\|}{\|g-h\|}.
$$
证明 $L_\alpha=\sup_{j\ge1}\sigma_j/(\sigma_j^2+\alpha)$。若 $\sigma_j=j/(j+1)$ 且 $\alpha=1$，求 $L_1$，并判断是否存在 $g\ne h$ 使商达到这个值。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3** 对具有非负有界对角元的 $A$，固定 $g\in\ell^2$，取 $0<\alpha<\beta$，记 $x_\alpha=R_\alpha g$、$x_\beta=R_\beta g$。先只用两次最小性证明
$$
\|x_\beta\|\le\|x_\alpha\|,\qquad
\|Ax_\alpha-g\|\le\|Ax_\beta-g\|.
$$
再用坐标公式，说明何时两个不等式都取等号，何时两个都严格。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4** 设 $A$ 的对角元非负有界，真解有形式 $x^\dagger=Aw$，其中 $w\in\ell^2$、$\|w\|\le C$，且 $C>0$。设 $g=Ax^\dagger+\eta$、$\|\eta\|\le\delta$、$\delta>0$。证明对每个 $\alpha>0$，
$$
\|R_\alpha g-x^\dagger\|\le
\frac{\delta}{2\sqrt{\alpha}}+\frac{C\sqrt{\alpha}}{2}.
$$
求使右边最小的参数和相应的上界。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5** 取 $\sigma_j=2^{-j}$、$x^\dagger=0$。对每个 $n\ge1$，设 $\delta_n=2^{-n}$、$\alpha_n=\delta_n^2$。构造一列满足 $\|\eta^{(n)}\|\le\delta_n$ 的扰动，使 $R_{\alpha_n}\eta^{(n)}$ 不在范数下趋于零。解释这为何不与命题 2.7 矛盾。若改用 $\alpha_n=\delta_n$，给出对所有允许扰动都成立的重建误差上界。

</div>
