# 第二十三章　只读谱点半径，光滑统计量的波动有多大

上两章里，圆周外的点数会在不断增长的尺度上波动，而固定次数的迹还留有常量尺度的波动。若改成对每个谱点读一份光滑的径向权重，读数不会因为刚刚跨过一条线就突然跳一下。径向分解还带来一个便利：可以把这项统计写成独立变量的和，然后分别检查小波动和平均值。这样不仅能确定高斯方差，还能看见直接用圆律中心化时漏掉的常数。

## 23.1　独立的半径平方与它们的四阶误差

沿用 $A_n=G_n/\sqrt n$，令其谱为 $\lambda_1,\ldots,\lambda_n$。对实函数 $g:[0,\infty)\to\mathbb R$，考虑
$$
 S_n(g)=\sum_{j=1}^n g(|\lambda_j|^2).
$$
由[第二十一章](21_ginibre_radial_gamma_and_edge_counts.md)的径向分解，$S_n(g)$ 与 $\sum_{k=1}^n g(Y_k/n)$ 同分布，其中 $Y_k$ 独立、$Y_k\sim\operatorname{Gamma}(k,1)$，第二参数为率。联合比较多个 $g$ 时也可在同一组 $Y_k$ 上读。以下写 $t_{n,k}=k/n$、$\Delta_{n,k}=(Y_k-k)/n$。

率一指数变量的中心二阶矩为一、中心四阶矩为九。从 $Y_k$ 是 $k$ 个独立指数变量的和（中心后均值零），展开四次方只有同一项的四次方、以及两项各平方的类型能留下。因此
$$
 \mathbb E\Delta_{n,k}=0,\qquad
 \mathbb E\Delta_{n,k}^2=\frac{k}{n^2},\qquad
 \mathbb E\Delta_{n,k}^4=\frac{3k^2+6k}{n^4}.
\tag{23.1}
$$
最后分子就是 $9k+6\binom k2$；特别地，四阶矩在 $k=1,\ldots,n$ 上求和是 $O(n^{-1})$。

## 23.2　中心化以后，只剩一阶 Taylor 项

**定理 23.1（光滑径向中心极限定理）。** 若 $g$ 二次连续可微且 $g''$ 全局有界，则
$$
 S_n(g)-\mathbb ES_n(g)\ \Longrightarrow\ \mathcal N(0,V_g),
 \qquad V_g=\int_0^1 t\,g'(t)^2\,dt .
\tag{23.2}
$$
$V_g=0$ 表示收敛到零中的点质量。

**证明。** Taylor 公式给
$$
 g(t_{n,k}+\Delta_{n,k})
      =g(t_{n,k})+g'(t_{n,k})\Delta_{n,k}+R_{n,k},
 \qquad |R_{n,k}|\le\tfrac12\|g''\|_\infty\Delta_{n,k}^2 .
\tag{23.3}
$$
各 $R_{n,k}$ 来自不同的独立 $Y_k$，所以中心化余项之和的平方均值为 $\sum_k\operatorname{Var}R_{n,k}$，至多是常数乘 $\sum_k\mathbb E\Delta_{n,k}^4$。由 (23.1) 趋零。这里是先中心化再用独立性；不能从逐项余项小就断定未中心化的总和趋零。

线性项均值为零，方差之和为
$$
 \sum_{k=1}^n g'(t_{n,k})^2\frac{k}{n^2}
       =\frac1n\sum_{k=1}^n t_{n,k}g'(t_{n,k})^2
       \longrightarrow V_g.
$$
由于 $g'$ 在 $[0,1]$ 上有界，这些项的四阶矩总和也为 $O(n^{-1})$。对任意固定门槛 $\epsilon>0$，超门槛的二阶矩和至多为 $\epsilon^{-2}$ 乘这个四阶矩和。若 $V_g>0$，便是 Lindeberg 条件，中心化线性和趋于所给的高斯；若 $V_g=0$，线性和直接在二次均值中趋零。将中心化余项加回不改变分布极限。$\square$

对有限组这样的实函数 $g,h,\ldots$，取实线性组合与同一组 Gamma 变量，再用 Cramér–Wold，得到联合高斯极限，其交叉协方差为 $\int_0^1 t\,g'(t)h'(t)\,dt$。这个积分也正是圆盘能量：若 $F(z)=g(|z|^2)$，则
$$
 V_g=\frac1{4\pi}\int_{|z|<1}|\nabla F(z)|^2\,dV(z).
\tag{23.4}
$$
代 $\nabla F(z)=2z\,g'(|z|^2)$（把 $z$ 视为实平面向量），再用极坐标 $t=r^2$ 即可。一般非径向统计还出现角向边界项，可参阅 [Rider 与 Virág 的 The Noise in the Circular Law and the Gaussian Free Field](https://arxiv.org/abs/math/0606663)；这里不从径向证明推出那个结论。

## 23.3　圆律给的主项还缺半份边界导数

**命题 23.2（均值的常数修正）。** 再假设 $g$ 三次连续可微，且 $g'''$ 全局有界，则
$$
 \mathbb ES_n(g)=n\int_0^1 g(t)\,dt+\tfrac12 g'(1)+o(1).
\tag{23.5}
$$

**证明。** 将 (23.3) 展开到二阶，取期望并用 (23.1)，得到
$$
 \mathbb ES_n(g)
   =\sum_{k=1}^n g(t_{n,k})
     +\frac1{2n}\sum_{k=1}^n t_{n,k}g''(t_{n,k})+o(1).
\tag{23.6}
$$
误差由常数乘 $\sum_k\mathbb E|\Delta_{n,k}|^3$ 控制；用 $\mathbb E|\Delta|^3\le(\mathbb E\Delta^4)^{3/4}$，(23.1) 给总和 $O(n^{-1/2})$。对第一和使用梯形的误差公式：每一小区间的积分与梯形面积相差 $O(n^{-3})$，由有界二阶导数即可得出。于是
$$
 \sum_{k=1}^n g(k/n)
    =n\int_0^1g(t)\,dt+\tfrac12(g(1)-g(0))+O(n^{-1}).
$$
第二和趋于 $\frac12\int_0^1 t g''(t)\,dt=\tfrac12(g'(1)-g(1)+g(0))$。端点的函数值相消，合起来就是 (23.5)。$\square$

例如 $g(t)=t$，$\mathbb ES_n(g)=(n+1)/2$；如果只减去圆律主项 $n/2$，极限不是中心高斯，而是均值 $1/2$、方差 $1/2$ 的高斯。与上一章的角向读数比较：因 $A_n$ 乘任意单位复数不改分布，径向统计与每个正次数 $T_{n,k}$ 的交叉协方差恰为零（旋转将协方差乘上 $e^{ik\theta}$ 或其共轭）。单凭这条不能推出它们的全体联合极限独立，也不能把这里的平滑估计用于圆周外的指示函数。

## 习题

<div data-mb-exercise="ch23-ex01">

从率一指数变量的原始矩 $\mathbb EX^j=j!$ 算出其中心二阶和四阶矩，并复算 (23.1) 的最后一式。

</div>

<div data-mb-exercise="ch23-ex02">

取 $g(t)=t$。用独立的 Gamma 和求 $S_n(g)$ 的精确分布（注明率），核对精确均值、方差及以 $n/2$ 为中心时的极限。

</div>

<div data-mb-exercise="ch23-ex03">

取 $g(t)=t^2$。直接从 $Y_k$ 的矩计算精确均值，以及有限 $n$ 方差的求和式；再让 $n\to\infty$，核对方差极限与均值中的常数项。

</div>

<div data-mb-exercise="ch23-ex04">

对 $g(t)=t$ 和 $h(t)=t^2$，计算 $S_n(g),S_n(h)$ 的精确协方差并求极限，再与联合极限定理的公式比较。

</div>

<div data-mb-exercise="ch23-ex05">

取 $g(t)=(t-1)^2$。证明减去单纯的圆律主项已经足够，并给出这个中心化统计的非退化高斯极限。为什么消掉常数偏差不等于消掉波动？

</div>

[本章习题解答](SOLUTIONS.md#第二十三章)
