# 第一章　在上半平面解由实函数驱动的方程

上半平面的实轴上有一个标记。让一条竖直裂缝从标记向上伸长，同一个初始点在裂缝外的区域里，离裂缝尖端可能越来越近。若每个时刻都把剩下的区域送回上半平面，可以用一条微分方程直接计算这个初始点的像。再让实轴标记随时间任意连续移动，需要先确定哪些初始点还可以继续追踪，以及追踪所得的映射能否覆盖上半平面。

## 1.1 点的像何时停止演化

记 $\mathbb H=\{z\in\mathbb C:\operatorname{Im}z>0\}$。给定连续的实驱动 $U\colon[0,\infty)\to\mathbb R$，对初值 $z\in\mathbb H$ 考虑
$$
\frac{d}{dt}g_t(z)=\frac{2}{g_t(z)-U_t},\qquad g_0(z)=z.
\tag{1.1}
$$
这里时间导数是对实变量 $t$ 的导数，解保持在 $\mathbb H$ 内。这个要求让分母始终有正的虚部。

**命题 1.1（演化的最大时间）。** 对每个 $z\in\mathbb H$，式（1.1）有唯一的最大解，定义于 $[0,\tau(z))$，其中 $0<\tau(z)\le\infty$。若 $\tau(z)<\infty$，则 $\operatorname{Im}g_t(z)\to0$ 当 $t\uparrow\tau(z)$。并且 $\tau(z)\ge(\operatorname{Im}z)^2/4$。

**证明。** 局部构造也适用于任意初始时刻和方程右侧带负号的情形。若初值为 $v_0$ 且 $h=\operatorname{Im}v_0>0$，在闭圆盘 $|v-v_0|\le h/2$ 上，右侧的模至多为 $4/h$，两点的右侧值之差的模至多为 $8|v-w|/h^2$。这是将分式相减、再用两个分母的模均至少为 $h/2$ 得出的估计。从初始时刻起取长度至多为 $h^2/32$ 的时段，在取值于闭圆盘的连续函数空间上以积分形式逐次逼近。积分算子把这些函数送回同一空间，并以至多 $1/4$ 的因子缩小上确界距离。相邻迭代的距离呈几何下降，所以迭代一致收敛，极限满足积分方程，在该空间里唯一。任意解开始时都会留在圆盘内，这给出局部唯一性。拼接相容的局部解得到最大时间。

写 $Y_t=\operatorname{Im}g_t(z)$。从式（1.1）取虚部，
$$
\dot Y_t=-\frac{2Y_t}{|g_t(z)-U_t|^2}.
\tag{1.2}
$$
因此虚部递减。若有限最大时间处的虚部极限为 $\eta>0$，速度的模始终至多 $2/\eta$。解就能在终点取到 $\mathbb H$ 内的极限，并从这一极限继续解方程，与最大性矛盾。最后，$\frac{d}{dt}Y_t^2=-4Y_t^2/|g_t(z)-U_t|^2\ge-4$。若 $\tau(z)$ 有限，积分并让 $t\uparrow\tau(z)$，得到 $0\ge(\operatorname{Im}z)^2-4\tau(z)$。若最大时间无穷，下界自动成立。

**定义 1.2（解域）。** 令 $D_t=\{z\in\mathbb H:\tau(z)>t\}$，称为时刻 $t$ 的解域。区域随时间缩小，$D_0=\mathbb H$。记 $K_t=\mathbb H\setminus D_t$，表示在时刻 $t$ 已离开方程解域的上半平面点。

## 1.2 差值方程与反向流

**定理 1.3（共形映射）。** 对每个有限 $t\ge0$，$D_t$ 是开连通集，$g_t\colon D_t\to\mathbb H$ 是双全纯映射。对 $z\in D_t$，有
$$
g_t'(z)=\exp\left(-\int_0^t\frac{2}{(g_s(z)-U_s)^2}\,ds\right).
\tag{1.3}
$$

**证明。** 对同一时间段内存在的两个解取差，右端相减得到一个线性方程。它的解为
$$
g_s(z)-g_s(w)=(z-w)
\exp\left(-\int_0^s
\frac{2}{(g_r(z)-U_r)(g_r(w)-U_r)}\,dr\right).
\tag{1.4}
$$
被积函数在一切两解均存在的闭时间段上连续。指数因子始终非零，所以不同初值的像保持不同。

固定 $w\in D_t$，令 $\eta=\min_{0\le s\le t}\operatorname{Im}g_s(w)>0$。从靠近 $w$ 的点 $z$ 出发，只要两解之差的模小于 $\eta/2$，两分母的模分别至少为 $\eta/2$ 和 $\eta$。式（1.4）于是给出
$$
|g_s(z)-g_s(w)|\le |z-w|\exp(4t/\eta^2).
$$
若 $|z-w|<(\eta/4)\exp(-4t/\eta^2)$，该上界小于 $\eta/4$。由连续性，两解之差无法首达 $\eta/2$。在这种条件下，$\operatorname{Im}g_s(z)$ 也保持在 $\eta/2$ 以上，命题 1.1 排除了在 $t$ 或此前终止。于是 $D_t$ 开，而且 $z\to w$ 时两解在 $[0,t]$ 上一致靠近。在式（1.4）除以 $z-w$ 后令 $z\to w$，分母有统一正下界，得到式（1.3）。这证明复导数存在且非零。

为证明满射，给定 $v\in\mathbb H$，在 $0\le u\le t$ 解反向方程
$$
\dot f_u(v)=-\frac{2}{f_u(v)-U_{t-u}},\qquad f_0(v)=v.
\tag{1.5}
$$
虚部的导数变成 $2\operatorname{Im}f_u(v)/|f_u(v)-U_{t-u}|^2$，所以虚部至少为 $\operatorname{Im}v>0$。速度的模因此有统一上界，局部存在性和延拓论证保证反向解完成整个 $[0,t]$。取 $z=f_t(v)$，反向轨道倒放即从 $z$ 出发满足式（1.1），在 $t$ 到达 $v$。此时仍在 $\mathbb H$，故还可继续解，$z\in D_t$。所以每个 $v\in\mathbb H$ 都有原像。

反向方程对两个初值的差也有式（1.4）那样的表示，指数中的负号改为正号，驱动取 $U_{t-u}$。在任意 $v\in\mathbb H$ 的一个小邻域中，各反向路径的虚部都统一有正下界。由差值公式先得关于初值的一致连续，再除以初值差取极限，便得 $v\mapsto f_t(v)$ 的复导数存在。因此 $f_t$ 是全纯逆映射。$D_t=f_t(\mathbb H)$ 作为连通集的连续像连通。

## 1.3 无穷远的归一化

**命题 1.4（流体动力学归一化）。** 对固定的有限 $t\ge0$，$D_t$ 包含上半平面中模足够大的点，并且在这些点处有
$$
g_t(z)=z+\frac{2t}{z}+O(|z|^{-2})\qquad(|z|\to\infty,\ z\in\mathbb H).
\tag{1.6}
$$

**证明。** 令 $R=|z|$，$M=\max_{0\le s\le t}|U_s|$。选择 $R>4M$ 且 $R^2>16t$。在 $\left|g_s(z)-z\right|<R/4$ 的时段内，$\left|g_s(z)-U_s\right|\ge R/2$，所以 $|\dot g_s(z)|\le4/R$。从 0 积分至任一 $s\le t$，位移的模至多为 $4t/R<R/4$。连续性排除了在解存在时第一次达到位移阈值。若最大时间至多为 $t$，由式（1.2）积分可得 $Y_s\ge Y_0\exp(-8t/R^2)>0$，与命题 1.1 矛盾。这就保证了整个时间段上 $\left|g_s(z)-z\right|\le4t/R$。

在这个时间段上，
$$
\left|\frac{2}{g_s(z)-U_s}-\frac2z\right|
\le \frac{4(M+4t/R)}{R^2}.
$$
对式（1.1）积分并用此上界，得到式（1.6）。称 $1/z$ 项的系数 $2t$ 为本归一化下的半平面容量。

## 1.4 常驱动给出一条竖直裂缝

**例题 1.5（计算裂缝的高度）。** 设 $U_t=c\in\mathbb R$ 恒定。对 $(g_t(z)-c)^2$ 求导，得到
$$
(g_t(z)-c)^2=(z-c)^2+4t.
\tag{1.7}
$$
若 $z=c+iy$ 且 $y>0$，则在 $t<y^2/4$ 时 $g_t(z)=c+i\sqrt{y^2-4t}$，并且在时间 $y^2/4$ 到达实轴。若 $\operatorname{Re}z\ne c$，平方的虚部 $2(\operatorname{Re}z-c)\operatorname{Im}z$ 非零且不随时间变化。每一时刻都存在唯一虚部为正的平方根，这个根随 $t$ 连续，微分式（1.7）可核对它一直满足方程。因此
$$
D_t=\mathbb H\setminus\{c+iy:0<y\le2\sqrt t\}.
$$
当 $|z|$ 足够大时，将平方根写成
$$
g_t(z)-c=(z-c)\sqrt{1+\frac{4t}{(z-c)^2}},
$$
其中接近 1 的平方根分支由式（1.6）确定。展开到一次项，得 $g_t(z)=z+2t/(z-c)+O(|z|^{-3})$，直接看到 $1/z$ 项的系数为 $2t$。例如 $c=0,t=1$ 时，$3i$ 的像为 $i\sqrt5$，$i$ 已于时间 $1/4$ 离开解域。

连续实驱动已给出每个时刻的共形映射。下一章让驱动随布朗路径变化，仍从这些映射和由方程直接定义的实标记出发。

## 习题

<div data-mb-exercise="loewner-01-shortest-lifetime">

**练习 1.1。** 对 $z=x+iy\in\mathbb H$，证明若 $\tau(z)=y^2/4$，则驱动在 $[0,\tau(z)]$ 上恒为 $x$。反之，驱动在 $[0,y^2/4]$ 上恒为 $x$ 时，最大时间恰为 $y^2/4$。

</div>

<div data-mb-exercise="loewner-01-shifted-slit-values">

**练习 1.2。** 令 $U_t=1$、$t=1$。判断 $1+i,1+2i,1+3i,2+i$ 哪些属于 $D_1$，并求属于 $D_1$ 的各点的像。

</div>

<div data-mb-exercise="loewner-01-slit-derivative">

**练习 1.3。** 对 $U_t=0$，从式（1.7）推出 $g_t'(z)$。求 $g_1'(3i)$，并求 $y\downarrow2$ 时 $g_1'(iy)$ 的极限。

</div>

<div data-mb-exercise="loewner-01-reflected-drive">

**练习 1.4。** 把驱动 $U$ 换成 $-U$，用 $\widetilde g_t,\widetilde D_t$ 表示新映射和解域。令 $Jz=-\overline z$。求 $\widetilde D_t$ 与 $D_t$ 的关系，并验证 $\widetilde g_t(Jz)=Jg_t(z)$。

</div>

<div data-mb-exercise="loewner-01-next-coefficient">

**练习 1.5。** 对常驱动 $U_t=c$ 与固定 $t>0$，从式（1.7）算出 $g_t(z)$ 的 $1/z^2$ 项。说明用无穷远展开的前两个非常数系数如何恢复 $t$ 和 $c$。

</div>
