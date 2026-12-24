# 第三十一章　不许单项式相消时，Newton 图的对角线怎样给出阈值

上一章中，$x^p+y^q$ 不但在原点小，还会因为相消而在一条曲线上等于零。这一次把 $x^p,y^q$ 分开测量：$N(x,y)=(|x|^{2p}+|y|^{2q})^{1/2}$。对 $N^{-2c}$，相消消失了，决定临界指数的就是有哪些方向允许所有单项式一起变小。

**先修。** 复平面极坐标、凸包与线性泛函分离，以及[第三十章](30_weighted_cones_and_analytic_integrability_thresholds.md)的负幂积分约定。

## 31.1　把坐标轴附近的细管拉直

令 $A\subset\mathbb Z_{\ge0}^n\setminus\{0\}$ 非空且有限，$z^\alpha=\prod_i z_i^{\alpha_i}$。定义

$$
N_A(z)=\left(\sum_{\alpha\in A}|z^\alpha|^2\right)^{1/2},
\qquad
c_A=\sup\left\{c\ge0:\int_{\{|z_i|<\epsilon\}}N_A(z)^{-2c}\,dV(z)<\infty\right\}.
$$

此处 $dV$ 是 $\mathbb C^n$ 上的实 $2n$ 维 Lebesgue 测度，$0<\epsilon<1$。坐标超平面是零测集，在积分里可以去掉。取 $t_i=-\log|z_i|$、$T=-\log\epsilon>0$，记

$$
h(t)=\min_{\alpha\in A}\alpha\cdot t,
\qquad G_c(t)=\sum_i t_i-c\,h(t).
$$

最大的单项式模是 $e^{-h(t)}$，而 $N_A$ 介于这个量与它的 $\sqrt{|A|}$ 倍之间。再用 $|z_i|\,d|z_i|= -e^{-2t_i}\,dt_i$，消去相位后，收敛性恰等同于

$$
\int_{[T,\infty)^n}e^{-2G_c(t)}\,dt<\infty. \tag{31.1}
$$

负对数坐标的好处是：原来靠近任意坐标轴、尺度相差很多的区域，现在都在同一象限中，不需要另列边界奇点。

令 $\Delta=\{u\ge0:\sum u_i=1\}$，$M=\max_\Delta h(u)$。$h$ 连续，故 $M$ 可达；在 $u_i=1/n$ 时各 $\alpha\cdot u\ge1/n$，所以 $M>0$。若 $c<1/M$，从正齐次性得

$$
G_c(t)\ge (1-cM)\sum_i t_i.
$$

此时 (31.1) 由乘积指数积分控制。反之，取达到最大值的 $u$，有 $G_c(u)\le0$。由于 $h$ 是有限多个线性函数的最小值，它是 Lipschitz 的，$G_c$ 亦然。对 $v\in[T,T+1]^n$ 和 $s\ge0$，

$$
G_c(su+v)\le sG_c(u)+C\le C,
$$

其中 $C$ 与 $s$ 无关。取 $u_i>0$ 的一个坐标，让 $s$ 以大于 $1/u_i$ 的固定步长递增，便得到无穷多个两两不交的单位盒。每个盒贡献至少 $e^{-2C}$；故临界点和临界点以上都发散。仅在一条射线上看到衰减消失并不足以推出发散，这些定宽盒才把射线变成正体积证据；即使 $u$ 位于 $\Delta$ 的边上也一样适用。

## 31.2　为什么算的是对角线第一次撞到的位置

Newton 多面体定义为

$$
P=\operatorname{conv}(A)+\mathbb R_{\ge0}^n.
$$

它是闭凸集（紧凸包与闭正交象限之和），并且向正坐标方向上闭。令 $\mathbf 1=(1,\ldots,1)$。若 $\lambda\mathbf1\in P$，则对任意 $t\ge0$，

$$
\lambda\sum_i t_i\ge\inf_{a\in P}a\cdot t=h(t).
$$

反过来，若 $\lambda\mathbf1\notin P$，闭凸集的严格分离给出 $t$ 满足 $\lambda\mathbf1\cdot t<\inf_P a\cdot t$。此 $t$ 不可能有负坐标，否则沿对应的正坐标射线可使右边下确界变成 $-\infty$。因此只需用 $t\ge0$ 的检验。对非零 $t$ 归一化为 $u\in\Delta$，得到

$$
\lambda\mathbf1\in P\ \Longleftrightarrow\
\lambda\ge \max_{u\in\Delta}h(u).
$$

写 $\delta=\min\{\lambda:\lambda\mathbf1\in P\}$，于是

$$
\boxed{c_A=\delta^{-1},\qquad \text{积分在 }c=c_A\text{ 发散。}} \tag{31.2}
$$

这两个问题恰有同一数字：画图时从原点沿对角线向外走，第一次碰到的坐标值是 $\delta$；积分时沿让 $G_c$ 衰减最慢的方向走，最危险的归一化斜率给出 $M=\delta$。

## 31.3　例子：一次对角线交点与一次角向反例

对 $A=\{(7,0),(2,1),(0,5)\}$，令 $u$ 表示第一坐标权重，则

$$
h(u,1-u)=\min\{7u,\ 1+u,\ 5(1-u)\}.
$$

后两个量在 $u=2/3$ 相交于 $5/3$，且 $7u=14/3$ 不限制最小值；因为这两个量的最小值在此达到全局最大值，故 $M=5/3$。在指数图上，$(5/3,5/3)$ 正位于 $(2,1)$ 与 $(0,5)$ 的连线，其到前一端的相对权重为 $1/6$。因此 $c_A=3/5$。

再取 $N=(|x|^2+|y|^4)^{1/2}$。这时 $h(u,1-u)=\min\{u,2(1-u)\}$，$M=2/3$、$c_A=3/2$。不能把结果直接套给 $f=x+y^2$：换坐标 $(u,v)=(x+y^2,y)$，负幂积分横过 $u=0$ 的零曲线，阈值只有 $1$。反过来，单项式组合也不能被任意换成一个主生成元；此处不相消正是定理用到的假设。

**本章带走什么？** 先用最慢衰减的对数方向定位阈值，再用定宽盒证明端点确实发散。Newton 对角线只是把同一个方向优化画成了凸几何。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 求 $N=(|x|^{2p}+|y|^{2q})^{1/2}$ 的阈值（$p,q\ge1$），并与 $x^p+y^q$ 的单函数阈值比较。哪一种情形两者不同？

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 对 $N=|x|^a|y|^b$（$a,b\ge0$，$a+b>0$），分别用乘积积分和 Newton 多面体求阈值。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 对 $A=\{(4,0),(1,1),(0,5)\}$，在 $\Delta$ 上求出所有最危险方向，并解释为何并不需要它们构成一个单点。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 将一个非零整数指数 $\beta\ge0$ 加进 $A$。证明阈值不会降低；若 $\beta\in P$，证明阈值不变。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 把 $A$ 中每个指数乘以同一正整数 $k$。证明新阈值为原来的 $1/k$，并判断新的临界点能否收敛。

</div>
