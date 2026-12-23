# 第十八章　多用一些最大的读数，什么时候反而把尾指数估偏了

只用前十场大浪，尾指数的估计往往跟着个别记录来回跳；改用前一百场虽然曲线平滑，却可能把还没到幂律区间的读数算进去。我们要分别问：门槛变低让系统性误差增加多少，记录增多又让抽样波动减少多少？本章沿用第四章的 Pareto 坐标，把二阶尾变化写成可积分的斜率条件。从随机门槛的精确分布出发算出均方误差的两个主项，再找出给定模型下门槛数量的适宜尺度。

## 18.1　把局部斜率积分到整段比值

令 $T$ 是标准 Pareto，即 $\mathbb P(T>t)=1/t$ 对 $t\ge1$，设 $X=U(T)$，其中 $U$ 正、连续、严格递增，$\log U$ 可微。取 $\xi>0,\rho>0,\delta>0$、$a\ne0$，并在 $t\ge1$ 假定
$$
t(\log U)'(t)=\xi+a t^{-\rho}+R(t),\qquad
|R(t)|\le C t^{-\rho-\delta}.
\tag{18.1}
$$
这是明确的二阶幂率条件，不只说“最终是 Pareto 尾”。若条件最初只在大 $t$ 成立且斜率在有限起始段有界，可增大 $C$ 来满足这里的全区间假设。

**引理 18.1（对所有比值统一的误差项）。** 对任意 $t\ge1,y\ge1$，
$$
\log U(ty)-\log U(t)
=\xi\log y+\frac{a}{\rho}t^{-\rho}(1-y^{-\rho})+r(t,y),
\qquad
|r(t,y)|\le\frac{C}{\rho+\delta}t^{-\rho-\delta}.
\tag{18.2}
$$

**证明。** (18.1) 使 $\log U$ 在任意有限区间上导数有界，由平均值定理得局部 Lipschitz，故可积分其导数。在 $[t,ty]$ 对 (18.1) 乘 $ds/s$ 积分，头两项分别给 $\xi\log y$ 和 $a(t^{-\rho}-(ty)^{-\rho})/\rho$；对余项，用积分上界 $\int_t^\infty C s^{-1-\rho-\delta}ds$。由于 $\rho+\delta>0$，这个界与比值 $y$ 无关，所以特别适合门槛以上的随机读数。

[第四章](04_pareto_hill_estimators.md)显式模型 $\log U(t)=\log C_0+\xi\log t+\eta t^{-\rho}$ 正是 $a=-\eta\rho$、$R=0$。本章用斜率系数 $a$ 记正负，可直接看出局部尾斜率比渐近斜率更陡还是更缓。

## 18.2　平均平方误差由两种刻度拼成

仍取 $1\le k<n$，$k\to\infty$、$k/n\to0$，令 $h_n=k/n$，把 Hill 估计写作 $H_{n,k}$。记门槛 $T_\star=T_{(n-k)}$、$P_\star=1/T_\star$。因为 $1/T_i$ 均匀，$P_\star$ 是均匀第 $k+1$ 小值，所以有 $\operatorname{Beta}(k+1,n-k)$ 分布。其密度可按“第 $k+1$ 个在 $x$ 附近，其余前 $k$ 个在左、后 $n-k-1$ 个在右”计数，常数是 $n!/[k!(n-k-1)!]$，再乘 $x^k(1-x)^{n-k-1}$。对固定 $q>0$，积分此密度乘 $x^q$ 给
$$
\mathbb EP_\star^q=\frac{\Gamma(k+1+q)\Gamma(n+1)}{\Gamma(k+1)\Gamma(n+1+q)}
\sim h_n^q,
\tag{18.3}
$$
末式用固定偏移的 Gamma 商渐近式（由 Stirling 公式得到）。

**定理 18.2（二阶均方误差）。** 设 $B=a/(1+\rho)$。在 (18.1) 与上述门槛条件下，
$$
\mathbb E H_{n,k}-\xi=B h_n^\rho+o(h_n^\rho),\qquad
\mathbb E(H_{n,k}-\xi)^2=\frac{\xi^2}{k}+B^2h_n^{2\rho}+o(k^{-1}+h_n^{2\rho}).
\tag{18.4}
$$
若 $\sqrt{k}h_n^\rho\to\ell\in[0,\infty)$，则 $\sqrt{k}(H_{n,k}-\xi)\Rightarrow N(B\ell,\xi^2)$。

**证明。** 在标准 Pareto 对数坐标，前 $k$ 个相对门槛的差可表示成独立率一指数 $E_1,\ldots,E_k$ 的排序，并且这段与门槛独立；这是第四章引理 4.1 的末端间距计算。对顶端各项用 (18.2) 并求平均，得到联合表示
$$
H_{n,k}=\xi\bar E+\frac{a}{\rho}P_\star^\rho \bar V+\bar r,\qquad
V_j=1-e^{-\rho E_j},\qquad
|\bar r|\le \frac{C}{\rho+\delta} P_\star^{\rho+\delta}.
$$
由 (18.3) 的 $\rho$ 与 $2\rho$ 阶结果，$\mathbb E[(P_\star^\rho/h_n^\rho-1)^2]\to0$；对余项，用 $2(\rho+\delta)$ 阶结果得 $\|\bar r\|_2=O(h_n^{\rho+\delta})$。$\bar V$ 在 $[0,1]$ 且在 $L^2$ 下趋于 $\rho/(1+\rho)$，所以
$$
H_{n,k}-\xi=N_n+B h_n^\rho+e_n,\qquad
N_n=\xi(\bar E-1),\qquad \|e_n\|_2=o(h_n^\rho).
$$
前一项均值零、方差 $\xi^2/k$；因此先取期望得偏差。平方时，前两项的交叉均值为零；其余含 $e_n$ 的项由 Cauchy–Schwarz 估计，使用 $k^{-1/2} h_n^\rho\le(k^{-1}+h_n^{2\rho})/2$，给总余量 $o(k^{-1}+h_n^{2\rho})$。最后独立指数平均的中心极限定理给 $\sqrt{k}N_n\Rightarrow N(0,\xi^2)$，而在给定的有限 $\ell$ 条件下，$\sqrt k\, e_n\to0$ 于概率；代入便是所述极限。

## 18.3　如何理解最优的门槛规模

**推论 18.3（均方主项的平衡）。** 若 $\xi,B,\rho$ 已知，最小化右侧两项 $\xi^2/k+B^2(k/n)^{2\rho}$ 的实数解为
$$
k_*=\left(\frac{\xi^2}{2\rho B^2}\right)^{1/(2\rho+1)}
       n^{2\rho/(2\rho+1)} .
\tag{18.5}
$$
它趋于无穷并且 $k_*/n\to0$。在 $k\sim c n^{2\rho/(2\rho+1)}$ 这一族内，(18.5) 也给出严格最小的渐近均方误差常数。

**证明。** 对正实 $k$ 求导，条件是 $\xi^2/k=2\rho B^2(k/n)^{2\rho}$。左边严格下降、右边严格上升，故唯一交点是全局最小点。或者在 $k\sim c n^{2\rho/(2\rho+1)}$ 中，用 (18.4) 把均方误差除以 $n^{-2\rho/(2\rho+1)}$，得到 $\xi^2/c+B^2c^{2\rho}$，同样只有一个最小值。

这不是让未知的三个量随意代成样本估计就能保持覆盖的定理。尤其是在均方主项的平衡点上，$\sqrt{k}(k/n)^\rho$ 有正极限，普通以 $\xi$ 为中心的正态区间会忽略二阶偏移。为做未偏移的近似区间，可以还用更少的极端点；若目的是更远的分位数，还要看这点尾指数误差会被外推放大多少，[下一章](19_weissman_extrapolation_and_log_scale.md)将此问题写成独立的一项。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 对 $\log U(t)=c_0+\xi\log t+\eta t^{-\rho}$，求 (18.1) 的 $a$、定理 18.2 的 $B$，并解释 $\eta>0$ 时 Hill 的主要偏差方向。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 若 $t(\log U)'(t)=\xi+a t^{-\rho}+b t^{-\rho-\delta}\cos(\log t)$，在通常的单调前提下，估计 (18.2) 的余项；当 $y$ 随 $t$ 变得很大时，界是否还适用？

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 由 (18.3) 计算 $P_\star$ 的均值和方差，并证明 $\sqrt{k}(P_\star/h_n-1)$ 的二阶矩保持有界。这与只知道 $P_\star/h_n\to1$ 相比有什么更强的信息？

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 取 $\xi=1,\rho=1,a=2$。求 (18.5) 的主项最优门槛数，并比较这个点上方差项和偏差平方项的比率。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 假设 $B\ne0$。分别在 $k/n^{2\rho/(2\rho+1)}\to0$ 和 $k/n^{2\rho/(2\rho+1)}\to\infty$ 时，判断均方误差中谁占主导；后一个情形中 $\sqrt{k}(H_{n,k}-\xi)$ 在概率上的偏移方向如何？

</div>

## 继续阅读

Peter Hall，[On Some Simple Estimates of an Exponent of Regular Variation](https://doi.org/10.1111/j.2517-6161.1982.tb01183.x)，Journal of the Royal Statistical Society: Series B，1982。
