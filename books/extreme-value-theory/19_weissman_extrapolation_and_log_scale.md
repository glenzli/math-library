# 第十九章　把尾部外推到未见过的地方，误差被放大了多少

一条测站记录里见过不少大浪，但想问更罕见的水位，样本中可能根本没有与目标概率对应的观测。尾分位估计通常从一个还看得见的门槛出发，再按估出的幂律走一段距离。门槛不稳会改变起点，尾指数不稳则会随着路走得更远被放大。本章把这两项误差在对数尺度上精确拆开，并算出多远仍能相对一致地估计，以及推得太远时为什么区间不能保证越来越窄。

## 19.1　用看得见的门槛制定外推距离

沿用[上一章](18_hill_second_order_mse_and_threshold.md)的模型：$X=U(T)$，$T$ 为标准 Pareto，$\log U$ 的斜率满足 (18.1)。令 $k\to\infty,k/n\to0$，写 $h_n=k/n$。要估计超越概率 $p_n$ 对应的分位，目标为 $q_n=U(1/p_n)$。若 $0<p_n<h_n$，设
$$
T_n=n/k,\qquad d_n=\frac{k}{np_n},\qquad L_n=\log d_n,\qquad
\widehat q_n=X_{(n-k)} d_n^{H_{n,k}} .
\tag{19.1}
$$
$d_n$ 说明目标尾概率比门槛小多少倍；若尾部真是斜率 $\xi$ 的幂律，对数分位就是起点的对数再加上 $\xi L_n$。式 (19.1) 以观测门槛与 Hill 斜率分别替代这两个量，是 Weissman 型高分位估计。在估计根本没有落进样本的分位时，尾模型假设是计算的一部分，而不是可省略的小修正。

令 $T_\star$ 为实际 Pareto 坐标门槛。则对数误差严格分解为
$$
\log(\widehat q_n/q_n)
=\underbrace{\log U(T_\star)-\log U(T_n)}_{\text{门槛移动}}
+L_n(H_{n,k}-\xi)
-\underbrace{\big(\log U(T_nd_n)-\log U(T_n)-\xi L_n\big)}_{\text{真实尾偏离纯幂律}} .
\tag{19.2}
$$
三项的口径必须摆对：先把实际门槛拉回理论门槛，再用尾斜率跨过 $L_n$，最后减去真实尾形偏离幂律的修正。

## 19.2　只有斜率误差会被对数距离直接乘大

**引理 19.1（两端误差的阶）。** 在上述条件下，
$$
\log U(T_\star)-\log U(T_n)=O_{\mathbb P}(k^{-1/2}),
\qquad
\sup_{d\ge1}|\log U(T_nd)-\log U(T_n)-\xi\log d|
=O(h_n^\rho).
\tag{19.3}
$$

**证明。** 上一章的 $\operatorname{Beta}(k+1,n-k)$ 均值与方差给 $\sqrt k(P_\star/h_n-1)=O_{\mathbb P}(1)$，其中 $P_\star=1/T_\star$。$P_\star/h_n$ 依概率趋于一，且对接近一的 $u$，$|\log u|\le2|u-1|$，所以 $\log(T_\star/T_n)=-\log(P_\star/h_n)=O_{\mathbb P}(k^{-1/2})$。由 (18.1) 所给斜率在 $t\ge1$ 有界，对数尺度上的平均值定理将这一阶界传给 $\log U$ 的差。对第二项用 (18.2) 并取 $t=T_n$, $y=d$；因 $0\le1-d^{-\rho}\le1$，余项也有与 $d$ 无关的界，得到所需结果。两个界都不依赖门槛和斜率在一般尾模型下独立。

**定理 19.2（深尾分位的对数极限）。** 设 $d_n\to\infty$，且 $\sqrt k h_n^\rho\to\ell\in[0,\infty)$。以 $B=a/(1+\rho)$ 表示上一章的尾偏差常数，则
$$
\frac{\sqrt k}{L_n}\log(\widehat q_n/q_n)
\ \Rightarrow\ N(B\ell,\xi^2).
\tag{19.4}
$$
进一步，若 $L_n/\sqrt k\to0$，有 $\widehat q_n/q_n\to1$ 依概率；若 $L_n/\sqrt k\to\lambda\in(0,\infty)$，其对数误差依分布趋于 $N(\lambda B\ell,\lambda^2\xi^2)$，并不相对一致。

**证明。** 乘 (19.2) 以 $\sqrt k/L_n$。门槛项由引理 19.1 变为 $O_{\mathbb P}(1/L_n)$；真实尾修正是 $O(\sqrt k h_n^\rho/L_n)$。因为 $L_n\to\infty$ 且 $\sqrt k h_n^\rho$ 有限收敛，两项都消失。中间项正是 $\sqrt k(H_{n,k}-\xi)$，其极限由定理 18.2 取得。若外推距离比 $\sqrt k$ 短，将同一变量乘趋零的 $L_n/\sqrt k$，得对数误差趋零，取指数即一致。若距离恰同阶，则乘正的极限，得到非退化正态，故分位比不收敛到一。

其实更长的尺度也可直接读出后果：若 $L_n/\sqrt k\to\infty$ 且其余条件不变，对每个有限 $R>0$，$\mathbb P(|\log(\widehat q_n/q_n)|\le R)\to0$。这是因为 (19.4) 的连续极限没有零点原子，而相应事件在放缩后把绝对值限制在趋零的宽度内。这不是说误差总向同一方向变大，而是说它难以落在任意一个固定的相对倍数窗口里。

## 19.3　区间应当乘在估计值上，而不宜加同样的尺寸

**推论 19.3（忽略二阶偏差时的乘法区间）。** 若还满足 $\sqrt k h_n^\rho\to0$，令 $z=\Phi^{-1}(1-\alpha/2)$，则
$$
\left[
\widehat q_n\exp(-z H_{n,k} L_n/\sqrt k),\
\widehat q_n\exp( z H_{n,k} L_n/\sqrt k)
\right]
\tag{19.5}
$$
对 $q_n$ 的覆盖概率趋于 $1-\alpha$。

**证明。** (19.4) 在 $\ell=0$ 时以零为中心、方差 $\xi^2$。由 (18.4)，$H_{n,k}\to\xi>0$ 于概率，可以用它将极限正态标准化。因而 $|\log(\widehat q_n/q_n)|\le z H_{n,k} L_n/\sqrt k$ 的概率趋于 $1-\alpha$；将不等式取指数就是 (19.5)。

若按上一章的均方主项最优 $k$ 选，$\ell$ 一般不为零，(19.5) 便未自动消掉偏移；看完数据后再挑出最窄的区间也没有同一保证。正常报告除了给出凸显相对误差的区间，还应注明用了多少极端点及外推倍率。若把目标改成单个未见读数会不会出现，这根区间也不能直接当成预测区间：它估计的是总体分位这个参数，不是下一次样本的落点。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 观测门槛为 $2$、对应经验尾概率 $k/n=0.01$、$H_{n,k}=0.5$。把尾概率推到 $p_n=0.0001$，求 $d_n,\widehat q_n$。若斜率估计改成 $0.6$ 而门槛不动，估计值会乘几倍？

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 取 $k=\lfloor n^{0.4}\rfloor$、$p_n=n^{-1.2}$、$\rho=1/2$。算 $L_n$ 主阶、$L_n/\sqrt k$ 的极限和 $\sqrt k h_n^\rho$ 的极限，判断 (19.4) 的中心及分位估计是否相对一致。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 设 $\sqrt k h_n^\rho\to0$，令 $p_n=(k/n)e^{-c\sqrt k}$，$c>0$。求 $\widehat q_n/q_n$ 的极限分布，并解释为什么即使 $k\to\infty$ 也仍有相对误差。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 若是真正的 Pareto 尾 $U(t)=C_0t^\xi$，(19.2) 的哪一项会完全消失？说明另外两项何时独立，并比较它们在 $L_n\to\infty$ 时的随机阶。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 若适用 (19.5)，取 $k=100,d_n=20,H_{n,k}=0.5,\widehat q_n=100$，求名义 $95\%$ 区间的乘法因子与两个端点（近似值即可）。若改用最优均方的门槛而产生 $B\ell\ne0$，为什么不能只靠同样的区间宽度获得正确覆盖？

</div>

## 继续阅读

Ishay Weissman，[Estimation of Parameters and Large Quantiles Based on the k Largest Observations](https://doi.org/10.1080/01621459.1978.10480104)，Journal of the American Statistical Association，1978。这里的中间阶数与二阶尾假设是本章明确限定的设定。
