# 第六章　布朗运动的首达与最优停止阈值

一个读数在零附近随机游动，越高时收下的收益越大，但等得越久，同一个数值也越不值。我们可以先试一条容易执行的规则：设一道横线，读数第一次碰到它就停。困难在于，不只是要在所有横线里挑出最好的一道，还要排除根据整段过去记录临时反悔的其他规则。本章先精确算出碰线的折扣，再构造一条覆盖所有可能收益的上鞅，让那条横线恰好碰到上界。

## 6.1　碰到横线，需要折掉多少

设 $B_t$ 是从 $0$ 出发的标准布朗运动，路径连续，$B_t-B_s$ 在 $s<t$ 时独立于 $\mathcal F_s$ 且服从均值为零、方差为 $t-s$ 的实高斯分布。取 $X_t=x+\sigma B_t$，其中 $x\in\mathbb R$、$\sigma>0$，固定折扣率 $r>0$。记
$$
\alpha=\frac{\sqrt{2r}}{\sigma},\qquad
H_b=\inf\{t\ge0:X_t\ge b\},
$$
空集的下确界取 $+\infty$。由于路径连续，$\{H_b\le t\}=\{\sup_{0\le u\le t}X_u\ge b\}$，右边可用稠密时刻的读数计算，故 $H_b$ 为停时。若 $x<b$ 且 $H_b<\infty$，连续性还保证 $X_{H_b}=b$。以下停时可取 $\infty$，无限时刻的折扣收益定义为零，不对 $X_\infty$ 作任何赋值。

**命题 6.1（首达时刻的折扣变换）。** 对任意 $x\le b$，
$$
\mathbb E[e^{-r H_b}\mathbf1_{\{H_b<\infty\}}]=e^{-\alpha(b-x)}.
\tag{6.1}
$$

**证明。** 当 $x=b$ 时 $H_b=0$。设 $x<b$，令 $M_t=e^{\alpha(X_t-b)-rt}$。由于高斯增量的矩生成函数是 $\mathbb E e^{\alpha\sigma(B_t-B_s)}=e^{\alpha^2\sigma^2(t-s)/2}=e^{r(t-s)}$，$M$ 是连续鞅。每个确定 $T<\infty$ 的 $M_T$ 有二阶矩，由引理 5.2 可用定理 5.1 对 $H_b\wedge T$ 停止。分开两种情况：
$$
e^{-\alpha(b-x)}
=\mathbb E[e^{-r H_b}\mathbf1_{\{H_b\le T\}}]
 +\mathbb E[e^{\alpha(X_T-b)-rT}\mathbf1_{\{H_b>T\}}].
$$
末项在 $\{H_b>T\}$ 上至多为 $e^{-rT}$，趋于零；首项按事件单调增加，取极限得 (6.1)。这里没有假定 $H_b$ 有界或具有有限期望。证毕。

如果只许用横线规则且 $b\ge\max\{x,0\}$，在 $H_b$ 有限时收下的读数就是 $b$，未达到则为零，平均折扣收益为 $b e^{-\alpha(b-x)}$。固定 $x$，对 $b$ 求导得到 $e^{-\alpha(b-x)}(1-\alpha b)$，故最佳无约束正横线为 $b_*=\alpha^{-1}$。若已经站在这道线以上，以目前的 $x$ 为门槛就是立即停止。现在还需要证明不论使用什么停法都不能超过这条规则。

## 6.2　验证上界，不必先假设最优规则是横线

定义非负读数收益 $g(x)=x_+=\max\{x,0\}$，考虑全部停时的值
$$
V(x)=\sup_{\tau}\mathbb E[e^{-r\tau}g(X_\tau)\mathbf1_{\{\tau<\infty\}}],
\qquad X_0=x .
$$

**定理 6.2（阈值与停止值）。** 取 $b_*=1/\alpha$，则
$$
V(x)=v(x):=
\begin{cases}
b_* e^{\alpha(x-b_*)},&x<b_*,\\
x,&x\ge b_*.
\end{cases}
\tag{6.2}
$$
当 $x<b_*$ 时第一次到达 $b_*$ 最优；当 $x\ge b_*$ 时立即停止最优。这也描述了继续区与停止区：$v(x)>g(x)$ 恰在 $x<b_*$，$v(x)=g(x)$ 恰在 $x\ge b_*$。

**证明。** **先检查候选。** 当 $x<b_*$，指数函数的图像严格高于在 $b_*$ 的切线 $x$，且指数函数为正，故 $v(x)>g(x)$。在 $b_*$，函数两侧取值相同，左导数 $\alpha b_*=1$ 与右导数相同。因此 $v$ 是 $C^1$，导数有界且 Lipschitz，二阶导数在两侧各自连续、整体几乎处处有界。定义 $\mathcal L f=(\sigma^2/2) f''-r f$，则
$$
\mathcal L v(x)=0\quad(x<b_*),\qquad
\mathcal L v(x)=-r x<0\quad(x>b_*).
\tag{6.3}
$$

**再把微分不等式变成所有停时的上界。** 用光滑非负、积分为 $1$、支撑在 $[-\epsilon,\epsilon]$ 的核 $\psi_\epsilon$ 卷积，记 $v_\epsilon=v*\psi_\epsilon$。因 $v'$ 在 $b_*$ 连续，对二阶导数分两侧做分部积分时边界项消失，得到 $v_\epsilon''=v''*\psi_\epsilon$（右侧 $v''$ 取几乎处处的二阶导数）。因此 $\mathcal L v_\epsilon=(\mathcal L v)*\psi_\epsilon\le0$。卷积不改变至多线性的增长，且由 $v$ 的 Lipschitz 界有 $\|v_\epsilon-v\|_\infty\le\epsilon$。
对任意固定初值 $z$，时间为 $t>0$ 的高斯过渡密度 $p_t(y)$ 满足 $\partial_t p_t=(\sigma^2/2)\partial_y^2 p_t$。把它代入 $e^{-rt}\int v_\epsilon(z+y)p_t(y)\,dy$ 的导数，再对 $y$ 分部积分两次，得
$$
\frac{d}{dt}\left(e^{-rt}\mathbb E[v_\epsilon(z+\sigma B_t)]\right)
=e^{-rt}\mathbb E[(\mathcal L v_\epsilon)(z+\sigma B_t)]\le0 .
$$
换序求导在任意紧的正时间区间由高斯尾控制；分部积分的无穷端点项也因线性增长和高斯尾而消失。让 $t\downarrow0$，因 $v_\epsilon$ 也 Lipschitz、$\mathbb E|B_t|\to0$，初值是 $v_\epsilon(z)$。再令 $\epsilon\downarrow0$，得到 $\mathbb E[e^{-rt}v(z+\sigma B_t)]\le v(z)$。用增量独立性，将这里的初值换成时刻 $s$ 已知的 $X_s$，便知 $Y_t=e^{-rt}v(X_t)$ 是非负连续上鞅。

对任意有限 $T$，$Y$ 的上确界可积：$v$ 至多线性增长，而 $\mathbb E\sup_{t\le T}|B_t|<\infty$ 由引理 5.2 得出。定理 5.1 给 $\mathbb E Y_{\tau\wedge T}\le v(x)$。在 $\{\tau<\infty\}$，$Y_{\tau\wedge T}$ 随 $T\to\infty$ 最终取 $e^{-r\tau}v(X_\tau)$；不必知道它在 $\{\tau=\infty\}$ 上的极限，Fatou 引理和非负性已给
$$
\mathbb E[e^{-r\tau}g(X_\tau)\mathbf1_{\{\tau<\infty\}}]
\le\mathbb E[e^{-r\tau}v(X_\tau)\mathbf1_{\{\tau<\infty\}}]\le v(x).
$$

**最后检验可达。** 当 $x<b_*$，取 $\tau=H_{b_*}$，由 (6.1) 得到正好 $b_*e^{\alpha(x-b_*)}=v(x)$。当 $x\ge b_*$，取 $\tau=0$ 即得 $x=v(x)$。式 (6.2) 因此是全体停时的值，不只是横线规则的最好表现。证毕。

**例 6.3（阈值不是“达到正收益”）。** 取 $\sigma=\sqrt{2}$、$r=1$，有 $b_*=1$。从 $x=1/2$ 开始，立刻停只得 $1/2$，到 $1$ 再停的平均折扣收益为 $e^{-1/2}$。此时收益已为正，仍应继续。若从 $x=0$ 开始，值为 $e^{-1}$，不是零；若把折扣加强，以同样波动幅度比较，阈值 $\sigma/\sqrt{2r}$ 则会下降。

证明只在这个连续、高斯增量、折扣线性收益的模型下推出阈值。候选在边界的一阶导数接合，使二阶导数没有额外的点质量；它不是主张任何最优停止问题的值函数都必然在边界可微。对其他模型，更可靠的顺序仍是：先给一个上界，再找一个真实停时达到它。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1（只在横线规则中优化）。** 对 $x\in\mathbb R$，求 $\sup_{b\ge\max\{x,0\}}b e^{-\alpha(b-x)}$ 及使其达到的 $b$。说明为何仅这步优化还不能证明是全体停时的最优值。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2（抬高收益的零点）。** 把收益改为 $g_k(x)=(x-k)_+$，$k\in\mathbb R$ 固定，波动和折扣不变。求最优阈值、值函数和一个最优停时，说明是否需要重新证明上鞅性质。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3（预先约定停止时刻能得多少）。** 设 $x=0$，停止时刻限于确定的 $t\ge0$。计算最优的 $t$ 和收益，求它与定理 6.2 中可适应停止的最优收益之比。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4（加常漂移）。** 令 $X_t=x+\mu t+\sigma B_t$，其中 $\mu\in\mathbb R$、$\sigma>0$，收益仍为 $x_+$、折扣率 $r>0$。求正根 $\alpha$ 使 $e^{\alpha(X_t-b)-rt}$ 为鞅。证明阈值仍为 $1/\alpha$，并说明为何在阈值以上 $\mu-rx\le0$。可将正文过渡密度的论证改为在高斯平均中增加平移 $\mu t$。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5（几乎必到，不代表平均等得起）。** 对无漂移情形的 $x<b$，用 (6.1) 证明 $H_b$ 几乎处处有限，但 $\mathbb E H_b=\infty$。再说明若 $x=0$ 时把原最优停止问题的折扣去掉，为什么即使只选确定时刻，收益上确界也为无穷。

</div>
