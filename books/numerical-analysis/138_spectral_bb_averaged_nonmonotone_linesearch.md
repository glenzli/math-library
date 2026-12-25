# 第一百三十八章 谱梯度试探步与平均参考非单调搜索

有限最大窗口具有明确的分块下降，但需要保留最近的函数值，并且只从每个块的最小梯度得到累计预算。另一类非单调方法以带权平均参考值替代最大窗口，从而建立逐步的参考值下降账本。同时，Barzilai–Borwein 谱步长可利用相邻点之间的割线信息自动选择试探步，本章将二者结合，并证明带保护的算法的全梯度收敛、复杂度和梯度支配线性率。

## 138.1 从割线拟合得到谱梯度步

设 $f:\mathbb R^d\to\mathbb R$ 连续可微，梯度全局 $L$-Lipschitz，$L>0$，$f_{\inf}>-\infty$。记 $g_k=\nabla f(x_k)$，对于 $k\ge1$，令 $s=x_k-x_{k-1}$、$y=g_k-g_{k-1}$。最简单的拟 Newton 思路是用标量阵 $\vartheta I$ 近似局部 Hessian，要求大致满足割线式 $\vartheta s\approx y$。若 $s\ne0$、$s^Ty>0$，则最小化 $\|\vartheta s-y\|^2$ 得正标量 $\vartheta=s^Ty/(s^Ts)$，相应步长为

$$
\alpha_{\rm BB1}=\frac{s^Ts}{s^Ty}.
$$

反过来，用标量逆矩阵 $\alpha I$ 拟合 $s\approx\alpha y$，最小化 $\|s-\alpha y\|^2$，若 $s^Ty>0$ 同样确保 $y\ne0$，得到

$$
\alpha_{\rm BB2}=\frac{s^Ty}{y^Ty}.
$$

两试探值均正，并且由 Cauchy–Schwarz 有 $\alpha_{\rm BB2}\le\alpha_{\rm BB1}$，等号当且仅当非零 $s,y$ 共线。若 $s^Ty\le0$，两式不再给可靠正步长，不能无条件使用。故实际预设 $0<\underline a\le\overline a$；有正曲率时选择任一 BB 步并裁剪至 $[\underline a,\overline a]$，其他情形退回某个预设区间内步长。初始步也独立选择在此区间。算法不要求目标凸性。

对额外满足 $\mu I\preceq\nabla^2 f(x)\preceq LI$、$\mu>0$ 的二阶连续可微目标，割线可写为 $y=Hs$，$H=\int_0^1\nabla^2 f(x_{k-1}+ts)dt$，且 $\mu I\preceq H\preceq LI$。于是 $\alpha_{\rm BB1}$ 是 $H$ Rayleigh 商的倒数；$\alpha_{\rm BB2}=s^THs/(s^TH^2s)$ 是 $H^2$ 相对于 $H$ 的广义 Rayleigh 商的倒数。由 $H$ 的正交谱分解，两者均位于 $[1/L,1/\mu]$。这个事实解释了谱步长的尺度选择，但不保证它在单步目标值上总是下降。

例如在二次目标中若上一步割线几乎沿最平缓本征向量，则两 BB 步都可能接近 $1/\mu$。对于仍含微小高曲率分量的下一梯度，这一较大的试探可能将其显著放大。因而即便目标强凸，也仍需将谱步骤作为有保护的试探，而不是把割线曲率当成全局 Lipschitz 常数。

## 138.2 平均参考序列与回溯

设 $Q_0=1,C_0=f_0=f(x_0)$。选择记忆因子 $\eta_k\in[0,\bar\eta]$，其中 $0\le\bar\eta<1$ 固定；它可以依历史迭代自适应。每步用上一节的试探值 $\alpha_k^{(0)}$ 或其他任意限制在 $[\underline a,\overline a]$ 内的正试探，按因子 $\beta\in(0,1)$ 进行回溯，要求

$$
f_{k+1}=f(x_k-\alpha_k g_k)\le C_k-\sigma\alpha_k\|g_k\|^2 ,\qquad 0<\sigma<1 .
$$

接受后更新迭代点，再计算

$$
Q_{k+1}=\eta_k Q_k+1,\qquad
C_{k+1}=\frac{\eta_k Q_k C_k+f_{k+1}}{Q_{k+1}}.
$$

这些量均为标量，只需要保存当前参考和权重，不需要显式存储整个窗口。归纳可见

$$
1\le Q_k\le\frac1{1-\bar\eta},\qquad
f_k\le C_k,\qquad C_{k+1}\le C_k .
$$

证明：对 $Q$ 由权重非负及上界作归纳；初点 $C_0=f_0$，若 $C_k\ge f_k$，用第137章同一下降引理便能保证当前回溯有限终止且 $f_{k+1}\le C_k$。更新 $C_{k+1}$ 是 $C_k$ 与 $f_{k+1}$ 的凸组合，因此夹在二者之间，得到下一步的两条参考不等式。这样同时证明算法始终有定义。

取

$$
a_{\min}=\min(\underline a,2\beta(1-\sigma)/L),\qquad h=\sigma a_{\min}.
$$

由第137章回溯证明，该步长下界对这里亦成立；试探是否来自 BB 公式并不影响它。$\eta_k=0$ 时，$C_{k+1}=f_{k+1}$，算法恢复单调参考。若 $\eta_k$ 接近1，参考更久地保留过去的较高目标，但必须在分析中记住 $\bar\eta<1$ 的统一限制。

## 138.3 逐步累计下降与非凸全梯度复杂度

参考值更新的精确差为

$$
C_k-C_{k+1}=\frac{C_k-f_{k+1}}{Q_{k+1}}
\ge\frac{h\|g_k\|^2}{Q_{k+1}}
\ge h(1-\bar\eta)\|g_k\|^2 .
$$

因此每步均建立下降账本，而不用等完整窗口被替换。令 $a_*=h(1-\bar\eta)>0$，因 $C_k\ge f_k\ge f_{\inf}$，望远镜求和得到

$$
a_*\sum_{k=0}^{N-1}\|g_k\|^2\le f_0-f_{\inf},
\qquad
\min_{0\le k<N}\|g_k\|^2\le\frac{f_0-f_{\inf}}{a_*N}.
$$

特别整个平方和有限，故 $\|g_k\|\to0$，无需使用前章的有限块梯度传播论证。要取得梯度范数 $\le\epsilon$，可取 $N\ge(f_0-f_{\inf})/(a_*\epsilon^2)$。所有迭代点满足 $f_k\le C_k\le f_0$，因此若初始子水平集有界，每个聚点为驻点。目标评价的每步回溯上界也与第137章相同，因为试探值和安全步长的界相同。

此外 $\sum_k\|x_{k+1}-x_k\|^2\le\overline a^2\sum_k\|g_k\|^2<\infty$。这不能直接升级成路径总长度有限：平方可和不意味着绝对可和，也不足以独立证明点列收敛。

## 138.4 在梯度支配下的线性参考率

再假设 $\|g\|^2\ge2\mu(f-f_{\inf})$ 全局成立，$\mu>0$。保留第137章增长上界：下降引理与 $\|g\|^2\le2L(f-f_{\inf})$ 给

$$
f_{k+1}-f_{\inf}\le D_0(f_k-f_{\inf}),\qquad D_0=1+L^2\overline a^2 .
$$

令 $\Delta_k=C_k-f_{\inf}\ge0$。若 $f_k-f_{\inf}\le\Delta_k/(2D_0)$，则 $f_{k+1}-f_{\inf}\le\Delta_k/2$，所以 $C_k-f_{k+1}\ge\Delta_k/2$。否则 $f_k-f_{\inf}>\Delta_k/(2D_0)$，梯度支配和接受条件给 $C_k-f_{k+1}\ge h\|g_k\|^2\ge(h\mu/D_0)\Delta_k$。令 $\theta_0=\min(1/2,h\mu/D_0)>0$，两情形统一得到参考下降

$$
\Delta_{k+1}
\le[1-(1-\bar\eta)\theta_0]\Delta_k.
$$

故

$$
\boxed{0\le f_k-f_{\inf}\le C_k-f_{\inf}
\le[1-(1-\bar\eta)\theta_0]^k(f_0-f_{\inf}).}
$$

若目标强凸，按第137章可转成点误差界；并且在本章的线性率下，光滑反向界还给 $\|g_k\|\le\sqrt{2L(f_0-f_{\inf})}\,[1-(1-\bar\eta)\theta_0]^{k/2}$，因此步长总和有限。事实上即使没有强凸，只要这里的梯度支配、全局光滑和步长上界成立，此线性率仍给 $\sum\|x_{k+1}-x_k\|<\infty$，所以点列 Cauchy，收敛到某个达到 $f_{\inf}$ 的点（由连续性）。该额外结论来自几何梯度率，而不是一般非凸平方可和账本；也不意味着所有初值都收敛到同一个极小点。

## 138.5 具体曲率与记忆参数的边界

对单变量正二次目标 $f(x)=\tfrac12 a x^2$、$a>0$，若相邻点不同，则 $y=as$，两个 BB 步均恰等于 $1/a$。若其不受裁剪，试探一步到原点，而且满足任意已有 $C_k\ge f_k$ 的 Armijo 判据只要 $\sigma\le1/2$，因为

$$
f(0)=0,\qquad C_k-\sigma\alpha_{\rm BB}\|g_k\|^2\ge(1/2-\sigma)a x_k^2\ge0 .
$$

若 $\sigma>1/2$ 且 $C_k=f_k$，这一精确一步试探反而会被 Armijo 拒绝，因此使用回溯仍有实际意义。同样，若曲率在多个方向变化，最小二乘割线给单位标量矩阵的某一拟合，而不等同于应用真正 Hessian 的逆；不能把 BB 步宣称成多维 Newton 步。

对于平均参考方法，若仅设 $\eta_k\le1$ 而没有 $\bar\eta<1$，则 $Q_k$ 可能随步数增长（例如 $\eta_k\equiv1$ 时 $Q_k=k+1$）。第3节的精确账本仍给 $\sum_k\|g_k\|^2/Q_{k+1}<\infty$，但不能直接推出无权平方和有限。本文所有统一复杂度与线性参考率明确以记忆权上界远离1为条件。这样将谱步长的经验选择、非单调参考规则以及证明所需的保护条件清楚分开。

## 习题

<div data-mb-exercise="ch138-ex01">

从两个标量最小二乘割线拟合推导 BB1 和 BB2，证明大小关系及正定 Hessian 条件下的步长区间。

</div>

<div data-mb-exercise="ch138-ex02">

证明平均参考序列的权重上界、参考值单调和回溯可行性；指出 BB 试探为何不破坏步长下界。

</div>

<div data-mb-exercise="ch138-ex03">

证明逐步下降账本、全梯度趋零及非凸复杂度，解释平方可和与路径总长度的区别。

</div>

<div data-mb-exercise="ch138-ex04">

在梯度支配假设下证明线性参考率和点列 Cauchy 收敛。若目标不强凸，此结论仍说明什么？

</div>

<div data-mb-exercise="ch138-ex05">

对于单变量正二次函数验证两个 BB 步及 Armijo 接受条件；分析 $\eta_k\equiv1$ 时权重上界的失效，并说明为什么不能直接沿用无权平方和结论。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十八章)
