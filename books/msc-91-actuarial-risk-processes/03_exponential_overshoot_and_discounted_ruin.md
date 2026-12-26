# 第三章　赔付具有记忆无关性时，怎样读出破产时刻

在破产的那一轮，赔付额超过了赔付前的余额。把超过的部分记为超调，可以将越界跳跃的大小分成“这笔赔付前还剩多少”和“越界后欠了多少”。对指数赔付，后者有一个与前者无关的条件分布。结合停止后的指数鞅，就能计算首过时刻的折现变换。到期限仍未破产的路径会留下一项贡献，折现让这项贡献随期限延长而消失。

## 3.1　指数赔付的条件超调

沿用前两章的模型，假设 $X_j$ 服从率参数 $\beta>0$ 的指数分布，即 $\mathbb P(X_j>x)=e^{-\beta x}$ 对 $x\ge0$ 成立。$\beta$ 的量纲为金额的倒数。在事件 $\{\tau<\infty\}$ 上定义超调 $O=-U_\tau=V_\tau-u>0$。由于余额在两次到达之间上升，破产发生在某个到达时刻 $T_j$。

**命题 3.1（保留时刻信息的超调公式）** 对任意有界非负 Borel 函数 $h$ 和任意 $y\ge0$，

$$
\mathbb E[h(\tau){\bf1}_{\{O>y\}};\tau<\infty]
=e^{-\beta y}\mathbb E[h(\tau);\tau<\infty].
$$

这里分号表示只在指定事件上积分。因此即使把破产时刻限定在某个有正概率的时段内，超调仍服从同一个指数分布。对 $0\le r<\beta$ 还成立

$$
\mathbb E[h(\tau)e^{rO};\tau<\infty]
=\frac{\beta}{\beta-r}\mathbb E[h(\tau);\tau<\infty].
$$

**证明。** 给定到达时刻 $T_1,\ldots,T_j$ 与此前所有赔付 $X_1,\ldots,X_{j-1}$。令 $B_j$ 表示此前各次赔付都未使余额跌破零。事件 $B_j$ 及第 $j$ 笔到达前的余额

$$
A_j=u+cT_j-\sum_{k<j}X_k
$$

是这些信息中的量。在 $B_j$ 上有 $A_j\ge0$。要在第 $j$ 笔破产且超调大于 $y$，恰需 $B_j$ 成立且 $X_j>A_j+y$。因为 $X_j$ 与给定信息独立，此事件的条件概率为

$$
{\bf1}_{B_j}e^{-\beta(A_j+y)}
=e^{-\beta y}{\bf1}_{B_j}e^{-\beta A_j}.
$$

乘以给定信息中的 $h(T_j)$，再取期望。右端除去 $e^{-\beta y}$ 后正是 $\mathbb E[h(T_j);\tau=T_j]$。在互不重叠的破产到达时刻上求和得到第一式。最后使用恒等式 $e^{rO}=1+\int_0^\infty r e^{ry}{\bf1}_{\{O>y\}}\,dy$。由于被积项非负，可以交换积分与期望，得到乘子

$$
1+\int_0^\infty r e^{ry}e^{-\beta y}\,dy=\frac{\beta}{\beta-r}.
$$

## 3.2　折现首过时间的变换

假设净保费条件 $c>\lambda/\beta$ 成立。对 $0<r<\beta$，指数赔付的矩生成函数为 $M_X(r)=\beta/(\beta-r)$，因而

$$
\kappa(r)=r\left(\frac{\lambda}{\beta-r}-c\right).
$$

其正根是 $R=\beta-\lambda/c\in(0,\beta)$。在 $r=R$，导数 $\kappa'(R)=\lambda\beta/(\beta-R)^2-c>0$。$\kappa'(r)=\lambda\beta/(\beta-r)^2-c$ 随 $r$ 增长，所以 $\kappa$ 在 $[R,\beta)$ 上严格递增，并在右端趋于正无穷。对任意 $\delta>0$，存在唯一 $r_\delta\in(R,\beta)$ 使 $\kappa(r_\delta)=\delta$。$\delta$ 是时间的倒数，在这里起到指数折现的数学参数的作用。

**定理 3.2（指数赔付的折现首过变换）** 在上述模型和净保费条件下，对每个 $\delta>0$，

$$
\Psi_\delta(u):=\mathbb E[e^{-\delta\tau};\tau<\infty]
=\left(1-\frac{r_\delta}{\beta}\right)e^{-r_\delta u}.
$$

**证明。** 取第二章的指数鞅在 $\sigma=\tau\wedge T$ 停止，使用 $\kappa(r_\delta)=\delta$。由引理 2.2，

$$
1=\mathbb E[e^{r_\delta V_\tau-\delta\tau};\tau\le T]
+\mathbb E[e^{r_\delta V_T-\delta T};\tau>T].
$$

在 $\{\tau>T\}$ 上有 $U_T=u-V_T\ge0$，所以第二项非负且不超过 $e^{r_\delta u-\delta T}$，随 $T$ 增大趋于零。在停止于破产的分支上，$V_\tau=u+O$。将命题 3.1 应用于 $h(t)=e^{-\delta t}{\bf1}_{\{t\le T\}}$，得

$$
\mathbb E[e^{r_\delta V_\tau-\delta\tau};\tau\le T]
=e^{r_\delta u}\frac{\beta}{\beta-r_\delta}
\mathbb E[e^{-\delta\tau};\tau\le T].
$$

令 $T\to\infty$，右端的事件逐渐增加到 $\{\tau<\infty\}$，可用单调收敛取极限。第二项已趋于零，故第一项的极限是 $1$。整理便得到变换公式。

若希望约束期限 $T$ 内的破产概率，注意 $e^{-\delta\tau}\ge e^{-\delta T}$ 在 $\{\tau\le T\}$ 上成立。因此还得到

$$
\mathbb P(\tau\le T)\le e^{\delta T}\Psi_\delta(u).
$$

与定理 2.3 在同一 $r_\delta$ 上的指数界相比，本式保留了超调带来的因子 $1-r_\delta/\beta$。这里仍得到的是有限期限上界。

## 3.3　零折现边界和条件破产平均时间

当 $\delta\downarrow0$，由 $\kappa$ 在 $[R,\beta)$ 上的严格递增与连续性，有 $r_\delta\downarrow R$。另一方面，$e^{-\delta\tau}$ 在 $\{\tau<\infty\}$ 上单调趋于 $1$，因此由定理 3.2 得到零折现边界

$$
\Psi_0(u):=\mathbb P(\tau<\infty)=\left(1-\frac R\beta\right)e^{-Ru}
=\frac{\lambda}{c\beta}e^{-Ru}.
$$

这一边界同样可以通过《排队论》第十七章的嵌入最大值来获得。折现变换还保留了时间信息，可以计算在确实发生破产的条件下需要等多久。

**推论 3.3（给定破产时的平均首过时间）** 在定理 3.2 的条件下，

$$
\mathbb E[\tau\mid\tau<\infty]=
\frac{u+1/(\beta-R)}{\kappa'(R)},\qquad
\kappa'(R)=\frac{\lambda\beta}{(\beta-R)^2}-c.
$$

**证明。** 在破产事件上，有 $(1-e^{-\delta\tau})/\delta=\int_0^\tau e^{-\delta s}\,ds$，当 $\delta\downarrow0$ 时单调趋于 $\tau$。由单调收敛，$(\Psi_0(u)-\Psi_\delta(u))/\delta$ 趋于 $\mathbb E[\tau;\tau<\infty]$，此时暂不假定极限有限。由 $\kappa(r_\delta)-\kappa(R)=\delta$ 和 $\kappa'(R)>0$，

$$
\lim_{\delta\downarrow0}\frac{r_\delta-R}{\delta}
=\frac1{\kappa'(R)}.
$$

对 $f(r)=(1-r/\beta)e^{-ru}$ 求导，有 $-f'(R)=f(R)(u+1/(\beta-R))$。代入变换的差商，得到有限的 $\mathbb E[\tau;\tau<\infty]=\Psi_0(u)(u+1/(\beta-R))/\kappa'(R)$。由于 $\Psi_0(u)>0$，除以它即得条件均值。

例如取 $\lambda=\beta=1,c=2$，则 $R=1/2$。取 $\delta=3/2$ 时，$r_\delta=3/4$，所以 $\Psi_{3/2}(u)=e^{-3u/4}/4$。零折现边界为 $e^{-u/2}/2$。又 $\kappa'(R)=2$，若破产最终发生，其平均首过时间是 $(u+2)/2$ 个归一时间单位。这三个量分别保留了带权时刻、纯事件概率和条件时长的信息。

## 习题

<div data-mb-exercise="actuarial-discount-explicit-transform">

**练习 3.1** 取 $\lambda=2,\beta=3,c=1$。计算调节系数 $R$，以及折现率 $\delta=2$ 时的正根 $r_\delta$。写出 $\Psi_2(u)$ 与零折现边界。

</div>

<div data-mb-exercise="actuarial-exponential-first-arrival-ruin">

**练习 3.2** 指数赔付模型中，给定初始余额 $u\ge0$ 和期限 $T>0$。对第一次到达时间取条件，计算“在第一次赔付时破产且第一次到达不晚于 $T$”的概率。取 $\lambda=\beta=1,c=2,u=0$，求这项概率在 $T\to\infty$ 的极限，并与最终破产概率比较。

</div>

<div data-mb-exercise="actuarial-overshoot-conditioned-horizon">

**练习 3.3** 证明对任何 $T>0$，条件于 $\tau\le T$ 时超调的均值为 $1/\beta$，且 $\mathbb E[e^{\beta O/2}\mid\tau\le T]=2$。说明为什么这个条件事件具有正概率。

</div>

<div data-mb-exercise="actuarial-conditional-ruin-time">

**练习 3.4** 令 $\lambda=1,\beta=2,c=1,u=2$。计算给定最终破产时的平均首过时间。说明若把未破产路径的 $\tau$ 定义为 $\infty$，无条件期望 $\mathbb E\tau$ 会是什么。

</div>

<div data-mb-exercise="actuarial-discount-refines-horizon-bound">

**练习 3.5** 取正文的 $\lambda=\beta=1,c=2$，并设 $u=2,T=1/2$。用 $\delta=3/2$ 的折现变换给出有限时破产上界。再使用同一参数 $r_\delta$ 的定理 2.3，比较两个上界，并检查折现上界是否小于最终破产概率。

</div>
