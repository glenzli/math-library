# 第五十八章　单纯形 Bernstein 的导数逼近与保形边界

上一章从概率平均证明了多元 Bernstein 多项式能一致逼近连续函数。但如果目标是图形或曲面的光滑表示，仅控制函数值仍不足以控制升降方向、斜率及曲率。现在将重心权重求导，得出多元有限差分的精确表示，从而证明光滑函数的同时导数逼近，同时指出一元保凸性质不能不加区别地推广为多元联合保凸性。

## 58.1 一阶导数就是两个邻接节点的差

沿用 [第五十七章](57_simplex_bernstein_multinomial_and_uniform_bias.md) 的 $\Delta_d$ 与 $k',x_0$ 记号。对 $1\le i\le d$，$x_0$ 随 $x_i$ 的导数为 $-1$。逐项对权重求导，分别处理 $x_i$ 和 $x_0$ 的指数并重标索引，得到

$$
\partial_i (B_nf)(x)
=n\sum_{|\ell|=n-1}\binom{n-1}{\ell} x_0^{\ell_0}\cdots x_d^{\ell_d}
\left[f\left(\frac{\ell'+e_i}{n}\right)-f\left(\frac{\ell'}{n}\right)\right].
$$

这里 $e_i$ 是实际 $d$ 维坐标中的第 $i$ 个单位向量。增加 $e_i$ 代表将一个重心单位分配给第 $i$ 坐标，另一节点相当于将该单位分配给第零重心坐标。两者都仍在单纯形内。求导过程可直接视为多项式恒等式，因此不需在边界除以某个可能为零的重心坐标。

若函数沿单纯形内的每条第 $i$ 坐标方向线段非减，那么方括号中的差非负，所有权重也非负，故 $\partial_i B_nf\ge0$。这给出坐标方向的保单调性。

## 58.2 高阶混合有限差分

用 $\alpha=(\alpha_1,\dots,\alpha_d)$ 表示实际坐标的多指标，记 $r=|\alpha|=\sum_i\alpha_i$。定义前向差分 $\Delta_i f(z)=f(z+e_i/n)-f(z)$，并将各方向差分按 $\alpha_i$ 次组成 $\Delta^\alpha$。差分步长始终为 $1/n$。重复上一节的求导恒等式，每次降低权重次数一，得到对 $0\le r\le n$，

$$
\partial^\alpha B_nf(x)=n(n-1)\cdots(n-r+1)
\sum_{|\ell|=n-r}\binom{n-r}{\ell} x^\ell
\Delta^\alpha f(\ell'/n).
$$

这里 $x^\ell=x_0^{\ell_0}\cdots x_d^{\ell_d}$，当 $r=0$，前因子及差分均理解为恒等。所有差分涉及的节点向实际坐标增加最多 $r$ 个 $1/n$ 单位，而起点来自 $|\ell|=n-r$，因此和不超过一，各节点均在 $\Delta_d$。

由该式可知，如果对每条坐标线上的函数二阶差非负，则对应二阶偏导数在输出中非负。如果所有纯二阶偏导数都非负，则每个坐标方向上保持凸性，但这还不能推出 Hessian 半正定，因为混合项也会影响联合方向的二次型。

## 58.3 光滑函数的同时导数逼近

假设 $f$ 在单纯形的开邻域内为 $C^r$。对 $|\alpha|=r$，重复使用一维微积分基本定理，得

$$
n^r\Delta^\alpha f(z)=\int_{[0,1]^r}
\partial^\alpha f\left(z+\frac1n\sum_{j=1}^r t_j e_{i_j}\right)\,dt,
$$

其中序列 $i_1,\ldots,i_r$ 中每个 $i$ 出现 $\alpha_i$ 次。由 58.2，$\partial^\alpha B_nf$ 等于 $n(n-1)\cdots(n-r+1)/n^r$ 乘上这种导数读数的平均值。

令 $L'$ 是 $n-r$ 次以同一组重心概率进行采样得到的实际坐标计数，令 $t_j$ 在各自的 $[0,1]$ 上均匀平均。因此被读取的随机点为 $Z=L'/n+n^{-1}\sum_j t_j e_{i_j}$。由上一章的协方差和 $\|x\|\le1$，

$$
\mathbb E\|Z-x\|_2\le n^{-1/2}+2r/n.
$$

这里第一项控制 $L'/n$ 相对其均值 $(n-r)x/n$ 的随机误差，两项 $r/n$ 分别控制均值偏移和差分积分带来的附加位移。由于 $\partial^\alpha f$ 在单纯形上连续且有界，固定距离阈值 $\delta>0$，将平均误差分为 $Z$ 距 $x$ 小于等于 $\delta$ 与较远的部分，再用 Markov 不等式控制远距离概率；便知导数平均一致趋于 $\partial^\alpha f(x)$。而前面的下降阶乘因子趋于一，所以

$$
\|\partial^\alpha B_nf-\partial^\alpha f\|_{\infty,\Delta_d}\to0.
$$

同理对所有 $|\alpha|\le r$ 均成立（当 $|\alpha|=0$ 可直接使用上一章）。这不是在边界取单侧导数的特殊定理，而是明确假设 $f$ 具有邻域中的相应连续导数。

## 58.4 联合凸性的反例

在二维单纯形 $x,y\ge0,\ x+y\le1$，令 $f(x,y)=|x-y|$，这是一个联合凸函数。取 $n=2$，六个二次 Bernstein 节点的函数值分别为

$$
\begin{array}{c|cccccc}
(x,y)&(0,0)&(1/2,0)&(0,1/2)&(1,0)&(0,1)&(1/2,1/2)\\
f(x,y)&0&1/2&1/2&1&1&0
\end{array}
$$

代入权重式，

$$
B_2 f=x^2+y^2+x(1-x-y)+y(1-x-y)=x+y-2xy.
$$

它在任一固定坐标方向上都是仿射的，纯二阶偏导数为零，但 Hessian 为

$$
\begin{pmatrix}0&-2\\-2&0\end{pmatrix},
$$

沿 $(1,1)$ 方向的二次型为负，因此不是联合凸函数。更直接地，沿对角线 $x=y=t$，$B_2 f=2t-2t^2$ 在 $0\le t\le1/2$ 上严格凹。

结论是：正权、保仿射和坐标方向的差分符号，不能代替一般多变量联合凸性的 Hessian 条件。若某项应用真正要求保持联合凸性，必须另加能够保证混合曲率的约束，而不能仅依赖这一正线性逼近算子的名称。

## 58.5 习题

<div data-mb-exercise="ch58-ex01">

直接对重心权重求 $\partial_i$，用索引重排推导 58.1 的导数公式，不允许在边界除以 $x_i$ 或 $x_0$。

</div>

<div data-mb-exercise="ch58-ex02">

对 $\Delta_d$ 上的光滑函数，证明 $\partial_i\partial_j B_nf$ 的混合差分公式（$i,j$ 可以相同），并说明每个差分节点都在单纯形内。

</div>

<div data-mb-exercise="ch58-ex03">

严格验证 58.3 中 $\mathbb E\|Z-x\|\le n^{-1/2}+2r/n$ 的三项分解，并用它证明对任意固定阈值 $\delta>0$ 的导数平均误差界。

</div>

<div data-mb-exercise="ch58-ex04">

在二维单纯形上，独立核对 $f(x,y)=|x-y|$ 的二次 Bernstein 多项式，并用两个点与中点给出联合凸性失败的明确不等式。

</div>

<div data-mb-exercise="ch58-ex05">

设 $f(x)=x^{\mathsf T}Ax+b^{\mathsf T}x+c$、$A$ 为对称半正定实矩阵，证明 $B_nf$ 仍联合凸，说明这与反例不矛盾。

</div>

[本章习题解答](SOLUTIONS.md#第五十八章)
