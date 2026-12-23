# 第十一章　反复校正残差，怎样利用更光滑的真解

一次 Tikhonov 不会把残差全部解释掉。把余下的残差重新当作读数，再做一次 Tikhonov 校正，留下的就不是原来的比例，而是那个比例的平方。这样的迭代需要付出多次线性求解，并且步数越多越容易放进噪声。值得换来的是什么？可以明确回答：固定次数迭代提高了能稳定利用的源条件阶数，而且先验选参和后验选参的阶数界限不同。

## 11.1 不改变算子，只改变右端

仍取紧线性算子 $A:H\to G$、$T=A^*A$，沿用第十章的 $s_j,t_j=s_j^2,u_j,v_j$ 及 $x^\dagger,y,y^\delta,\delta$。固定 $\alpha>0$，令 $x_{0,\alpha}^\delta=0$，对 $k=0,\ldots,m-1$ 定义
$$
x_{k+1,\alpha}^\delta
=x_{k,\alpha}^\delta+(T+\alpha I)^{-1}A^*
            (y^\delta-Ax_{k,\alpha}^\delta),
$$
其中 $m\ge1$ 是选定的校正次数。等价地，$x_{k+1,\alpha}^\delta$ 最小化
$$
\|Ax-y^\delta\|^2+\alpha\|x-x_{k,\alpha}^\delta\|^2.
$$
因为正规方程为 $(T+\alpha I)x=A^*y^\delta+\alpha x_{k,\alpha}^\delta$。同一线性算子可以反复使用，罚项中心由零移到上一步估计；这不是把同一个带零中心的问题重复求一遍。

**定理 11.1（迭代滤波器）。** 定义正谱上的 $q_{\alpha,m}(t)=(\alpha/(t+\alpha))^m$。第 $m$ 步的输出在 $u_j$ 方向是
$$
\langle x_{m,\alpha}^\delta,u_j\rangle
=\frac{1-q_{\alpha,m}(t_j)}{\sqrt{t_j}}
   \langle y^\delta,v_j\rangle,
$$
并在 $\ker A$ 方向为零。数据残差在 $v_j$ 方向是原始读数的 $-q_{\alpha,m}(t_j)$ 倍，在 $\ker A^*$ 方向仍是 $-y_\perp^\delta$。

**证明。** 从第 $k$ 步到第 $k+1$ 步，$v_j$ 方向的残差 $y^\delta-Ax_{k,\alpha}^\delta$ 被减去自身的 $t_j/(t_j+\alpha)$ 倍，所以正好乘 $\alpha/(t_j+\alpha)$。初始残差是 $y^\delta$，而落在 $\ker A^*$ 的数据从不进入校正。每次校正都正交于 $\ker A$，对 $\ker A$ 的输出仍为零。从第 $m$ 步数据残差反解估计在 $u_j$ 方向上的系数即可。

**例 11.2（一次和两次有什么不同）。** 只有一个奇异值 $s=1/2$，真参数为 $2$，读数为 $1$。取 $\alpha=s^2=1/4$，第一次得到 $1$，留下数据残差 $1/2$；第二次用同一算子校正又补 $1/2$，参数估计变为 $3/2$，数据残差变为 $1/4$。若该方向的读数中含有误差，两次也比一次接受了更多误差。

固定 $\alpha$ 迭代只是迭代 Tikhonov 的一个版本；允许每步参数不同的情形见 [Hanke 与 Groetsch 的原论文](https://publikationen.bibliothek.kit.edu/en/178297)。以下只证明参数固定且 $m$ 预先选定的结论。

## 11.2 偏差上界的阶数可以提高

令 $x_{m,\alpha}$ 表示对精确读数 $y$ 进行同样校正的输出。由定理 11.1，
$$
\langle x^\dagger-x_{m,\alpha},u_j\rangle
=q_{\alpha,m}(t_j)\langle x^\dagger,u_j\rangle.
$$
如果 $x^\dagger=T^\nu w$、$\|w\|\le\rho$，把 $v=t/\alpha$ 代入便有
$$
t^\nu q_{\alpha,m}(t)
=\alpha^\nu\frac{v^\nu}{(1+v)^m}\le\alpha^\nu
\qquad(0<\nu\le m).
$$
最后一个不等式在 $v\le1$ 时来自 $v^\nu\le1$，在 $v\ge1$ 时来自 $(1+v)^m\ge v^m$。因此偏差不超过 $\rho\alpha^\nu$。能对所有正谱坐标提供同一幂次上界的最大源指数称为这种滤波器的**资格阶数**。这里至多到 $m$：对任一固定 $t>0$，$t^\nu q_{\alpha,m}(t)$ 在 $\alpha\downarrow0$ 时与 $t^{\nu-m}\alpha^m$ 等价；当 $\nu>m$ 时，除以 $\alpha^\nu$ 即发散。这个结论已由单一非零谱方向证明，不依赖谱的间距。

噪声则按另一条线增长。因
$$
1-(1+v)^{-m}=\int_0^v m(1+r)^{-m-1}\,dr\le \min(1,mv),
$$
滤波器的噪声放大倍数满足
$$
\frac{1-q_{\alpha,m}(t)}{\sqrt t}
\le \min\left\{\frac1{\sqrt t},\frac{m\sqrt t}{\alpha}\right\}
\le\sqrt{\frac m\alpha}.
$$

**定理 11.3（先验选参）。** 若 $x^\dagger=T^\nu w$、$\|w\|\le\rho$、$0<\nu\le m$，则
$$
\|x_{m,\alpha}^\delta-x^\dagger\|
\le\rho\alpha^\nu+\delta\sqrt{m/\alpha}.
$$
当 $\rho,\delta>0$ 时，取 $\alpha=(\sqrt m\,\delta/\rho)^{2/(2\nu+1)}$ 给出上界 $2\rho^{1/(2\nu+1)}(\sqrt m\,\delta)^{2\nu/(2\nu+1)}$。

**证明。** 将误差拆成 $x_{m,\alpha}^\delta-x_{m,\alpha}$ 与 $x_{m,\alpha}-x^\dagger$，对二者分别用刚才的噪声和偏差乘子上界及 Parseval 恒等式。代入参数后两项恰相等，计算即得。

## 11.3 换成后验选参，为什么少半阶

用 $D_{\delta,m}(\alpha)=\|Ax_{m,\alpha}^\delta-y^\delta\|$ 选 $\alpha$。因 $q_{\alpha,m}(t)$ 对 $\alpha$ 从 $0$ 严格增至 $1$（$t>0$），第十章的受控收敛和严格单调论证原封不变：活动分支 $\|y^\delta\|>\tau\delta$ 有唯一有限正根，取 $D_{\delta,m}(\alpha)=\tau\delta$；非活动分支取零估计。不要将第十章的范数极小比较直接套在第 $m$ 步；这里每一步的罚项中心在变。

**定理 11.4（后验选参）。** 若 $x^\dagger=T^\nu w$、$\|w\|\le\rho$、$0<\nu\le m-1/2$，对上述规则有
$$
\|\widehat x^\delta-x^\dagger\|
\le \rho^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)}
\left[(\tau+1)^{2\nu/(2\nu+1)}
    +\sqrt m\,(\tau-1)^{-1/(2\nu+1)}\right].
$$

**证明。** 先证一个只涉及奇异坐标的插值不等式。若 $b=T^\nu z$，则对 $t_j^{2\nu}|\langle z,u_j\rangle|^2$ 用 Hölder（指数 $(2\nu+1)/(2\nu)$ 与 $2\nu+1$），得到
$$
\|b\|
\le \|Ab\|^{2\nu/(2\nu+1)}\|z\|^{1/(2\nu+1)}.
$$
因为 $\|Ab\|^2=\sum_j t_j^{2\nu+1}|\langle z,u_j\rangle|^2$，另一个因子由 $\sum_j|\langle z,u_j\rangle|^2\le\|z\|^2$ 控制。

在活动分支令 $b=x^\dagger-x_{m,\alpha}$。它等于 $T^\nu z$，其中 $z$ 的正谱系数是 $w$ 的对应系数乘 $q_{\alpha,m}(t_j)$，核上分量可取零，因此 $\|z\|\le\rho$。读数空间的残差算子在 $v_j$ 上是 $q_{\alpha,m}(t_j)$，在 $\ker A^*$ 上是恒等，故算子范数不超过 $1$。精确数据的残差就是 $Ab$，与活动分支的噪声数据残差之差至多 $\delta$。由三角不等式，
$$
(\tau-1)\delta\le\|Ab\|\le(\tau+1)\delta.
$$
右侧代入插值不等式控制偏差。左侧用来控制噪声：$\|Ab\|\le \rho\,\sup_{t>0} t^{\nu+1/2}q_{\alpha,m}(t)\le\rho\alpha^{\nu+1/2}$。这一步要求 $\nu+1/2\le m$，因为比较的是数据误差而非参数误差。活动分支中必有 $\rho>0$，从而 $\delta\sqrt{m/\alpha}$ 不超过 $\sqrt m\,(\tau-1)^{-1/(2\nu+1)}\rho^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)}$。两项相加得到公式。

在零估计分支，$\|y\|\le(\tau+1)\delta$，对 $b=x^\dagger=T^\nu w$ 直接用插值即可，只需上式的第一项。若 $\rho=0$，必为这个分支。

两种选参都不应把 $m$ 当成可以无限增加且免费的常数。先验法的界限来自参数偏差，后验法来自对数据残差作比较时多乘的 $\sqrt t$。习题 11.5 的固定真解说明，此后验界限并非只是证明过程遗漏了更巧妙的不等式。

## 习题

<div data-mb-exercise="ch11-ex01">

**习题 11.1。** 设 $A=\operatorname{diag}(2,1/2)$，$y^\delta=(4,1)$，$\alpha=1$。求 $x_{1,\alpha}^\delta,x_{2,\alpha}^\delta$ 及第二步的数据残差向量 $y^\delta-Ax_{2,\alpha}^\delta$。

</div>

<div data-mb-exercise="ch11-ex02">

**习题 11.2。** 固定 $\alpha>0$。在一个正谱值 $t$ 上，求使一次 Tikhonov 和两次固定参数迭代留下相同数据残差比例的单次参数 $\beta$。当算子有两个不同正谱值时，为什么不存在统一的 $\beta$ 使二者在所有数据上相同？

</div>

<div data-mb-exercise="ch11-ex03">

**习题 11.3。** 对 $0<\nu<m$，在整个正半轴求 $t^\nu q_{\alpha,m}(t)$ 的精确最大值和最大点；再说明端点 $\nu=m$ 在正半轴上有无最大点。这不是要求离散谱必能取到同一点。

</div>

<div data-mb-exercise="ch11-ex04">

**习题 11.4。** 设 $A$ 紧且无限秩。固定 $\alpha>0$，证明无噪声时 $x_{m,\alpha}\to x^\dagger$，但从 $y^\delta$ 到 $x_{m,\alpha}^\delta$ 的线性映射的算子范数随 $m$ 趋于无穷。为何两者不矛盾？

</div>

<div data-mb-exercise="ch11-ex05">

**习题 11.5。** 用例 10.5 的对角算子与真解，但取 $\delta_j=t_j^m$ 且 $y^{\delta_j}=e_0+\delta_j e_j$，其中 $t_j=2^{-j}$。对固定 $m$、$\tau>1$，证明活动分支所选的 $\alpha\le C t_j$（充分大 $j$），从而误差至少为 $c\,\delta_j^{1-1/(2m)}$，其中 $c>0,C<\infty$ 与 $j$ 无关。与定理 11.4 的哪一个指数一致？

</div>
