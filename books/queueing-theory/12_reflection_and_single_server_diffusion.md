# 第十二章　单服务台工作量的反射映射与 Brownian 扩散极限

接近满载时，单个顾客的净工作量仍是普通大小，但积压反复跨越零点，整条等待曲线就需要换一套刻度。把每位顾客的平均净输入调到 $-\varepsilon$，经过大约 $\varepsilon^{-2}$ 个顾客后，累计漂移和随机起伏才会同时达到 $\varepsilon^{-1}$ 的量级。把纵轴乘上 $\varepsilon$ 后，未截断的累计输入趋于带负漂移的 Brownian 运动；等待不能为负，关键是先说明截断的整条路径怎样连续依赖于输入。

## 12.1 单侧 Skorokhod 反射映射

固定观察窗 $[0,T]$。给定连续输入路径 $x$ 且 $x(0)\ge0$，定义补偿 $L_x$ 和反射后的路径 $\Gamma x$：
$$
L_x(t)=\max_{0\le s\le t}(-x(s))_+,\qquad
(\Gamma x)(t)=x(t)+L_x(t).
\tag{12.1}
$$
这里 $L_x$ 累计的是为维持非负而放弃的净服务，不是将来可以调用的库存。

**引理 12.1（反射及其稳定性）。** $y=\Gamma x$ 是唯一形如 $y=x+L$ 的连续非负路径，其中 $L(0)=0$、$L$ 连续非降，而且只在 $y=0$ 时增加（即 $L$ 在 $\{y>0\}$ 的每个内部区间上为常数）。对两条输入在 $[0,T]$ 的一致范数，有
$$
\|L_x-L_{\widetilde x}\|_\infty\le\|x-\widetilde x\|_\infty,\qquad
\|\Gamma x-\Gamma\widetilde x\|_\infty\le2\|x-\widetilde x\|_\infty .
\tag{12.2}
$$

**证明。** (12.1) 的运行最大值连续非降，且 $L_x(0)=0$、$x+L_x\ge0$。若 $L_x$ 在一个区间内上升，则在该段的某个时刻产生了新的严格正记录 $-x(s)=L_x(s)$；此处 $y(s)=0$。故它满足增加条件。若有另一对 $(L,y)$，非负及单调性给 $L(t)\ge L_x(t)$ 对每个 $t$ 成立。若某时刻 $L(t)>L_x(t)$，取中间水平 $a\in(L_x(t),L(t))$，令 $s$ 为 $L$ 第一次达到 $a$ 的时刻。对 $s\le u\le t$，有 $L(u)\ge a>L_x(t)\ge -x(u)$，故 $y(u)>0$。按增加条件，$L$ 在这一段恒为 $a$，矛盾。最后，两条路径运行最大值的差不超过两输入的最大差，正部运算也不放大距离，得到第一式；再用三角不等式得到第二式。

与第六章的 Lindley 递推相容的是输入的**运行最低点**。给节点累计值 $x_n=w+\sum_{k=0}^{n-1}z_k$，记 $L_n=\max_{0\le j\le n}(-x_j)_+$，便有
$$
x_{n+1}+L_{n+1}=\max(x_{n+1}+L_n,0)=(x_n+L_n+z_n)_+,
$$
故 $x_n+L_n$ 就是对应的节点等待。连接节点的分段线性输入在每个节点区间的最小值在其端点取到，因此用 (12.1) 反射它，仍与每个节点的等待一致。

## 12.2 一般独立周期输入的重交通族

以顾客编号 $k=0,1,\ldots$ 为离散时钟。设 $(S_k,A_k)$ 是独立同分布的对，$S_k\ge0$、$A_k>0$，且 $\mathbb E S_k=\mathbb E A_k=m\in(0,\infty)$。同一对内可以相关。用 $Z_k=S_k-A_k$ 表示**临界**居中输入，设 $\sigma^2=\operatorname{Var}(Z_k)<\infty$。在重交通族中把到达间隔改为 $A_k+\varepsilon$，服务分布不动，于是实际净输入为 $Z_k-\varepsilon$。第十一章曾令 $\varepsilon$ 表示利用率余量；这里它表示**每位顾客的负漂移量**，利用率实际为
$$
\rho_\varepsilon=\frac{m}{m+\varepsilon},\qquad
1-\rho_\varepsilon=\frac{\varepsilon}{m+\varepsilon}.
$$
两种小参数相关，但不是同一个量。以下把第 $n$ 个顾客的观察时刻标为 $t_n=\varepsilon^2n$，并不表示从系统开始后经过了这么多物理秒。

**定理 12.2（有限时间的反射扩散极限）。** 设非负确定初值 $W^{(\varepsilon)}_0$ 满足 $\varepsilon W^{(\varepsilon)}_0\to w\in[0,\infty)$。令 $\overline W_\varepsilon$ 在节点 $t_n$ 取值 $\varepsilon W^{(\varepsilon)}_n$，并在线段上插值。则在每个固定 $[0,T]$，以 $C([0,T])$ 的一致范数拓扑，有
$$
\overline W_\varepsilon\ \Rightarrow\
\Gamma\big(w+\sigma B(t)-t\big),
\tag{12.3}
$$
其中 $B$ 是标准 Brownian 运动。若 $\sigma=0$，右边是确定路径 $(w-t)_+$。

**证明。** 令 $X_\varepsilon$ 为在节点 $t_n$ 上取值
$$
X_\varepsilon(t_n)=\varepsilon W^{(\varepsilon)}_0+\varepsilon\sum_{k=0}^{n-1}Z_k-\varepsilon^2n
$$
的分段线性输入。这里引用 Donsker 不变性原理的线性插值版本：对平方可积的独立同分布零均值增量，$n^{-1/2}$ 倍插值部分和在有限时间窗中依分布趋于方差率为该增量方差的 Brownian 运动。用 $n_\varepsilon=\lfloor\varepsilon^{-2}\rfloor$ 应用它，并把时间参数乘 $1/(n_\varepsilon\varepsilon^2)\to1$、振幅乘 $\varepsilon\sqrt{n_\varepsilon}\to1$；可在 $[0,T+1]$ 上先用不变性原理，再限制回 $[0,T]$。确定性时间变换趋于恒等，在连续极限上不影响弱收敛。漂移的线性插值正好是 $-t$，故 $X_\varepsilon\Rightarrow w+\sigma B(t)-t$。若 $\sigma=0$，居中输入恒为零，直接得到同样的结论。

由 (12.2) 和连续映射定理，$\Gamma X_\varepsilon$ 已收敛到 (12.3) 的右端。它和 $\overline W_\varepsilon$ 在每个节点一致；在任一网格区间内，输入沿直线单调，反射后的路径也单调（如果下降到零，就在零处停住）。所以两种曲线在该区间都落在两个节点等待值之间，差至多是 $\varepsilon|Z_k-\varepsilon|$。对任意 $a>0$，
$$
x^2\mathbb P(|Z_0|>x)\le\mathbb E[Z_0^2\mathbf1_{\{|Z_0|>x\}}]\longrightarrow0,
\quad\text{故}\quad
\mathbb P\!\left(\varepsilon\max_{k\le\lfloor T/\varepsilon^2\rfloor}|Z_k|>a\right)\longrightarrow0
$$
（对至多 $\lfloor T/\varepsilon^2\rfloor+1$ 个事件取并上界）。故两个过程在一致范数下的差依概率趋零，得 (12.3)。当 $\sigma=0$，输入 $w-t$ 在碰零后由补偿抵掉继续下降，显式得到 $(w-t)_+$。

**例 12.3。** 若基础服务时长和到达间隔相互独立，分别以相同概率取 $\{1,3\}$ 和 $\{1,3\}$，其均值都为 $2$，净输入方差为 $1+1=2$，极限驱动项是 $\sqrt2\,B(t)-t$。若保持同样的两个边缘分布，却每次令 $A_k=S_k$，净输入在临界点恒为零，加入相同的 $\varepsilon$ 后只剩确定性漂移，没有随机扩散。比较两例时，均值和两个边缘方差都没有变，变的是同一对内的协方差。

扩散证明的其他版本可对读 [Whitt 的单服务台 Brownian 近似讲义](https://www.columbia.edu/~ww2040/8100F09/lect0909.pdf)。本定理只在固定重标窗口上作比较，不能取 $T=\infty$ 后直接宣称已得到平稳分布；下一章单独估计极远过去的影响。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 输入 $x$ 在时刻 $0,1,2,3$ 分别为 $1,-1,1/2,-2$，节点之间线性插值。求 $L_x$ 和 $\Gamma x$ 的节点值与各自发生斜率变化的时刻。为什么只在相邻节点之间对反射后数值再做直线连接，会漏掉部分行为？

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 对任一连续输入 $x$ 和 $s\in[0,T]$，记 $y=\Gamma x$。证明从 $s$ 开始观察 $y(s+t)$，等于从 $y(s)$ 出发、再加上 $x(s+t)-x(s)$ 后重新作单侧反射。给出对应的补偿路径。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 若基础服务时长以相等概率取 $1,3$，到达间隔以相等概率取 $1/2,7/2$，且二者独立，求 $m,\sigma^2$，写出加 $\varepsilon$ 到达间隔后的利用率。对相同节点时钟，若把纵轴的乘数换为 $1-\rho_\varepsilon$，极限路径应如何改写？

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 不用 Donsker 定理，直接在 $A_k=S_k$ 几乎处处成立的情形中解出重交通族的节点等待过程，证明它的线性插值在有限窗上一致趋于 $(w-t)_+$。再说明为何不能从两个边缘方差皆非零推出 Brownian 驱动系数非零。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 若初值不确定，假设每个 $W^{(\varepsilon)}_0$ 独立于该族未来输入，并且 $\varepsilon W^{(\varepsilon)}_0\Rightarrow U$ 为某个有限非负随机变量。说明如何将 (12.3) 改写，并明确极限的初值与 Brownian 运动的关系。

</div>
