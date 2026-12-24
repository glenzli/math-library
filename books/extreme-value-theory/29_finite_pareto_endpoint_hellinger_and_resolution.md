# 第二十九章　有限尾端点能辨认到什么精度

上一章在广义 Pareto 的负形状里看到一个界线：端点附近的概率若下降得不够快，按固定支持求出的信息便不合适。本章先固定尾部的形状，只改变那个有限上端点。两个参数差很小时，分布的差有两部分：旧端点之外新增的一薄段，以及原区间内密度高度的改变。把这两笔合起来，恰好出现三个不同尺度，其中临界情形还多一个对数。我们再把这种单样本差异放大到 $n$ 个读数，区分什么时候两个端点几乎不能辨认、什么时候已经可以分开。

## 29.1 将形状固定，只移动尾的末端

在[上一章](28_generalized_pareto_scores_and_information.md)取 $\xi=-1/\kappa<0$，$\sigma=b/\kappa$，固定 $\kappa>0$，将 $b>0$ 作为未知端点。记 $P_b$ 的密度为
$$
 f_b(x)=\frac{\kappa}{b}(1-x/b)^{\kappa-1}1_{\{0<x<b\}}.
 \tag{29.1}
$$
因此 $P_b(b-X\le y)=(y/b)^\kappa$（$0\le y\le b$），$\kappa$ 正是端点边上那一薄段的概率幂。用 Hellinger 距离的平方约定 $H^2(P,Q)=\int(\sqrt p-\sqrt q)^2$；亲和度 $\rho(P,Q)=\int\sqrt{pq}=1-H^2/2$。从 $b$ 改到 $b(1+\delta)$，同尺度坐标换元表明距离不依赖 $b$。本文先取 $\delta>0$。

## 29.2 三种端点幂，三笔不同的小量

**定理 29.1（端点的 Hellinger 渐近）。** 当 $\delta\downarrow0$ 时，
$$
 H^2(P_b,P_{b(1+\delta)})\sim
 \begin{cases}
   C_\kappa\,\delta^\kappa,&0<\kappa<2,\\
   \tfrac12\delta^2\log(1/\delta),&\kappa=2,\\
   \dfrac{\kappa}{4(\kappa-2)}\delta^2,&\kappa>2,
 \end{cases}
 \tag{29.2}
$$
其中 $C_\kappa=1+\kappa\int_0^\infty[(v+1)^{(\kappa-1)/2}-v^{(\kappa-1)/2}]^2\,dv$ 为正且有限。

**证明。** 约去 $b$，改写为 $b=1$，设 $a=(\kappa-1)/2$。旧支持和新支持差的那一段给新律概率质量 $(\delta/(1+\delta))^\kappa$。在共同支持内置 $u=1-x$，剩下的距离平方恰为
$$
 \kappa\int_0^1
  [u^a-(1+\delta)^{-\kappa/2}(u+\delta)^a]^2\,du .
 \tag{29.3}
$$

若 $\kappa<2$，先暂去归一化因子 $(1+\delta)^{-\kappa/2}$。对应误差在 $L^2(0,1)$ 中为 $O(\delta)$，因为 $\|(u+\delta)^a\|_2$ 一致有界：当 $a<0$ 时以 $u^a$ 控制且 $2a=\kappa-1>-1$。主差项换元 $u=\delta v$ 后的平方范数是 $\delta^\kappa\int_0^{1/\delta}[(v+1)^a-v^a]^2dv$。积分在零附近由 $1+v^{\kappa-1}$ 控制，在无穷由 $C v^{\kappa-3}$ 控制，均可积；$a=0$ 时主差项恒零也符合公式。因 $O(\delta)=o(\delta^{\kappa/2})$，恢复归一化后的平方范数仍给同一首项。加新支持质量的系数一，得第一行。

若 $\kappa=2$，$a=1/2$。从 $\sqrt{u+\delta}-\sqrt u=\delta/(\sqrt{u+\delta}+\sqrt u)$ 出发，先不放归一化因子，主积分为
$2\delta^2\int_0^1(\sqrt{u+\delta}+\sqrt u)^{-2}du$。在 $0<u<\delta$ 该积分的无量纲部分至多一；在 $\delta\le u\le1$，被积式是 $1/(4u)+O(\delta/u^2)$，误差的积分有界。归一化项本身的平方为 $O(\delta^2)$，与主差的叉积也为 $O(\delta^2)$：直接用 $\sqrt{u+\delta}/(\sqrt{u+\delta}+\sqrt u)\le1$ 即可。加上新支持质量 $O(\delta^2)$，得到第二行的首项。

若 $\kappa>2$，处在命题 28.3 的平方根可微域。固定 $\xi=-1/\kappa$，尺度的相对变化与端点相同，$h_\sigma=\sigma\delta$。故由（28.4）和每个样本的尺度信息，
$$
 H^2(P_b,P_{b(1+\delta)})
       =\frac14(\sigma\delta)^2 I_{\sigma\sigma}+o(\delta^2)
       =\frac{\kappa}{4(\kappa-2)}\delta^2+o(\delta^2).
$$
也可直接在（29.3）中对因子求一阶导数：$a u^{a-1}-(\kappa/2)u^a$ 在这里平方可积。可见不是端点只要移动就必定不正则，而要量化端点附近的概率厚度。更一般的端点模型及极大似然问题见 [Smith 的原论文](https://academic.oup.com/biomet/article-abstract/72/1/67/242523)；本章只从距离来比较两套给定参数。

## 29.3 单样本的细小区别如何在 $n$ 份里累积

**推论 29.2（两点区分尺度）。** 对 $n$ 个独立读数，比较 $P_b^{\otimes n}$ 与 $P_{b(1+\delta_n)}^{\otimes n}$，设 $\delta_n\downarrow0$。以下尺度依次对应 $\kappa<2,\kappa=2,\kappa>2$：
$$
 r_n=n^{-1/\kappa},\qquad r_n=(n\log n)^{-1/2},
       \qquad r_n=n^{-1/2}.
 \tag{29.4}
$$
若 $\delta_n/r_n\to0$，两实验总变差趋零；若比值趋于无穷，则两实验总变差趋一。

**证明。** 独立乘积的亲和度为 $\rho(P_b,P_{b(1+\delta_n)})^n=(1-H^2/2)^n$。总变差至少为一减亲和度（逐点有 $\min(p,q)\le\sqrt{pq}$），至多为 $H$（由密度差分解和 Cauchy–Schwarz）。于是 $nH^2\to0$ 与 $nH^2\to\infty$ 分别推出两结论。式（29.2）在两种幂率时直接给尺度。临界时，函数 $\delta^2\log(1/\delta)$ 在足够小正数上严格增长。对固定 $c>0$，$n(c r_n)^2\log(1/(c r_n))\to c^2/2$，故用任意小或任意大的固定 $c$ 夹住 $\delta_n/r_n$，分别得到零或无穷。这说明两套端点实验的分离量级，并不证明在所有端点参数上有达到该速度的估计量。

**例题 29.3（样本最大值的速度也会变）。** 记 $M_n=\max_i X_i$，由（29.1），当 $x>0$ 固定且 $n$ 充分大时，
$$
 P_b(n^{1/\kappa}(1-M_n/b)>x)=(1-x^\kappa/n)^n\longrightarrow e^{-x^\kappa}.
$$
$\kappa<2$ 时，最大值恰在两点区分的量级上波动。$\kappa>2$ 时，最大值的 $n^{-1/\kappa}$ 比根号样本量尺度慢；旧支持上多数读数的密度变化已提供了更多信息。临界时也不能因为最大值是 $n^{-1/2}$ 阶就漏掉（29.4）的对数因子。

## 29.4 小结：支持之外是否见点，只是证据的一部分

在最重的端点附近，新支持质量已与 Hellinger 距离同阶；临界时，内部一串尺度的薄层累积出一个对数；更平缓的端点附近则恢复通常的二次局部变化。把三种情形全部归结为「是否观察到超出旧端点的一点」，会漏掉后两种情形里不可忽视的内部证据。

## 习题

[查看本章题解](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01">

**练习 29.1。** $\kappa=1$ 时两律是不同端点的均匀分布。直接算亲和度与平方 Hellinger 的首项，和定理 29.1 的常数核对。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2。** 当 $\kappa=2$，分别取 $\delta_n=n^{-1/2}$、$(n\log n)^{-1/2}$、$n^{-1/2}/\log n$，判断 $nH^2$ 的首阶极限。临界量级下总变差能否仅凭本章的两条不等式得到一个精确极限数？

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3。** 验证例题 29.3 的最大值公式，并计算 $\kappa=1$ 时最大值缩放的连续极限。对 $\kappa=3$，比较它与定理的两点区分速度。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4。** 用 $\widehat b=(\kappa+1)\bar X$ 估计端点。求它的方差，并在 $\kappa>2$ 时与信息的逆 $b^2(\kappa-2)/(n\kappa)$ 比较。

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5。** 若新端点比 $b$ 小，即变成 $b(1-\delta)$（$0<\delta<1$），说明如何利用对称性把它转成本文已算的比例移动。式（29.2）的三个首项会怎样改变？

</div>
