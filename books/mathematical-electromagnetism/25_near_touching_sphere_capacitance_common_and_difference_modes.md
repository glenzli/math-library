# 第二十五章　两球快接触时，为什么等势电容有限而差势电容发散

把同样的两球推近，既可以让它们连在同一电位上，也可以维持一正一负的电压。前一种没有电势落差强迫电场穿过最窄的间隙；后一种要在越来越短的距离上维持同样的落差。这两种边值问题对应同一个电容矩阵的不同模态。上一章的级数把区别压缩成一个符号：同势时交错相减，差势时同号相加。本章证明这一符号足以决定接近接触时的极限，并从间隙的几何形状独立核对发散的首项。

## 1　小参数是间隙的平方根

沿用[上一章](24_two_conducting_spheres_alternating_images_and_capacitance.md)的参数 $a,c,t$ 及 $C_0=4\pi\epsilon a$。两个球面之间的最短距离记为 $g$，则
$$
 \frac ga=2(\cosh t-1)=t^2+O(t^4).
$$
因此 $\log(1/t)=\tfrac12\log(a/g)+o(1)$。差势电容中的发散若按双曲角 $t$ 表成一个对数，改用实际间隙 $g$ 时，系数要少一半。

## 2　交错和保持有限，正项和保留调和发散

**定理 25.1（接近接触的两个电容模态）。** 固定 $a,\epsilon>0$，使间隙从正侧趋零。以 $\gamma=\lim_{N\to\infty}(\sum_{m=1}^N 1/m-\log N)$ 为 Euler 常数，有
$$
 \frac{C_+}{C_0}\longrightarrow\log 2,\qquad
 \frac{C_-}{C_0}=\log(1/t)+\gamma+\log2+o(1). \tag{25.1}
$$

**证明。** 先看同势级数。对每个 $m$，$\sinh t/\sinh(mt)\to1/m$；并且 $\sinh(mt)\ge m\sinh t$，因为 $\sinh$ 在正轴上凸而在零处为零。截在第 $M$ 项后的交错余项不超过 $1/(M+1)$，对所有 $t>0$ 一致。这使逐项极限合法，得到交错调和和 $\log2$。

再看差势级数。令
$$
 h(x)=\frac1{\sinh x}-\frac{\mathbf 1_{(0,1]}(x)}x .
$$
零附近 $h(x)=O(x)$，远处 $h(x)$ 指数衰减；截在 $x=1$ 的那一处跳变不妨碍 Riemann 积分。按网格 $t,2t,\ldots$ 分项，可写
$$
 t\sum_{m\ge1}\frac1{\sinh(mt)}
     = H_{\lfloor1/t\rfloor}+t\sum_{m\ge1}h(mt),
 \qquad H_M=\sum_{m=1}^M\frac1m .
$$
后一个和趋于 $\int_0^\infty h(x)\,dx$：在有限区间上是 Riemann 和，在无穷尾上用等比和 $t\sum_{mt>B}O(e^{-mt})=O(e^{-B})$ 一致控制。用 $\log\tanh(x/2)$ 是 $1/\sinh x$ 的原函数，
$$
 \int_0^\infty h(x)\,dx
 =\lim_{\eta\downarrow0}\bigl[-\log\tanh(\eta/2)+\log\eta\bigr]
 =\log 2 .
$$
而 $H_{\lfloor1/t\rfloor}=\log(1/t)+\gamma+o(1)$。最后把左边再乘 $\sinh t/t=1+O(t^2)$，改变的量为 $O(t^2\log(1/t))=o(1)$。$\square$

同势时，总电量与电压之比趋于 $2C_0\log 2$。差势时，若用两端电压差 $U=V_R-V_L$、两球电量为 $Q_R=-Q_L$，真正的两端电容 $C_{\rm diff}=Q_R/U=C_-/2$ 满足
$$
 C_{\rm diff}
 =\pi\epsilon a\log(a/g)
  +2\pi\epsilon a(\gamma+\log 2)+o(\epsilon a). \tag{25.2}
$$
这两个极限都从两个**仍分开的球**定义。并未在 $g=0$ 的同一点上同时指定两个不同的势，也未把正间隙的逐像求和直接用于接触几何。更一般的两种半径及高阶展开，可读 [Lekner 的双球电容论文](https://doi.org/10.1016/j.elstat.2010.10.002)。

## 3　从几何和能量再看一次对数系数

为说明为什么一个对数就够了，先不用像序列。以两球轴为 $z$ 轴，在距轴 $s<a/2$ 处，两球之间的竖直间距为
$$
 h_g(s)=g+2(a-\sqrt{a^2-s^2}) .
$$
差势为 $U$ 时，每条这样的竖直线上，两个端点的势差都是 $U$。沿线用 Cauchy–Schwarz，
$$
 \int_{\rm segment}|\partial_z\phi|^2\,dz\ \ge\ \frac{U^2}{h_g(s)}.
$$
全外域的场能 $E=\tfrac12\epsilon\int|\nabla\phi|^2$ 因此至少为 $\pi\epsilon U^2\int_0^{a/2}s/h_g(s)\,ds$。Green 恒等式给 $E=\tfrac12(V_R Q_R+V_L Q_L)=\tfrac12 C_{\rm diff}U^2$：外域内边界的外法向与导体向外的法向相反，在远处的积分消失。故
$$
 C_{\rm diff}\ge 2\pi\epsilon\int_0^{a/2}\frac{s}{h_g(s)}\,ds.
$$
在这段区间 $h_g(s)=g+s^2/a+O(s^4/a^3)$，且 $h_g(s)\ge g+s^2/a$。两个倒数之差的绝对值由 $O(1/a)$ 一致控制，因为分母至少为 $(s^2/a)^2$。因此
$$
 \int_0^{a/2}\frac{s\,ds}{h_g(s)}
 =\frac a2\log\!\left(1+\frac{a}{4g}\right)+O(a)
 =\frac a2\log(a/g)+O(a).
$$
这个下界已经捕捉到 (25.2) 的整个对数系数。它来自二维横截面的环面积 $2\pi s\,ds$ 与二次增长的缝宽 $g+s^2/a$，而不是把最小缝宽 $g$ 当作整个横截面的常数厚度。能量不等式在此并没有独立给出精确常数项；常数项仍由前一节的级数得到。

## 4　固定电压与固定电量是不同的实验

如果保持差势 $U$，电量 $Q_R=C_{\rm diff}U$ 与场能 $\tfrac12C_{\rm diff}U^2$ 都随间隙缩小而增大。反过来，若固定等量异号电量 $\pm Q$，电压差为 $Q/C_{\rm diff}$，场能为 $Q^2/(2C_{\rm diff})$，两者都趋零。这不矛盾，前者允许外电源向系统补入电量，后者则不允许。

甚至在保持电压、$|Q_R|$ 发散的实验中，远处的偶极矩仍可有有限极限。令 $V_R=V,V_L=-V$。左起像列是右起像列做空间反射再取反电量，故轴向偶极矩为
$$
 p_z
 =2\sum_{n\ge0}q_n z_n
 =2C_0 Va\,\sinh^2 t\sum_{m\ge1}\frac{\cosh(mt)}{\sinh^2(mt)} . \tag{25.3}
$$
每个正间隙时，总净电量为零，所以远势的 $|x|^{-2}$ 项由此矩确定：它等于 $K p_z(x\cdot e_z)/|x|^3$。当 $t\downarrow0$，(25.3) 的每个归一化级数项趋于 $1/m^2$。又因为 $u^2\cosh u/\sinh^2u$ 在正轴上有界、$\sinh t/t$ 在小 $t$ 时有界，便能用 $O(m^{-2})$ 独立控制尾项。因此 $p_z\to2C_0 Va\sum_{m\ge1}m^{-2}$。电量发散与偶极矩有界能够同时出现，因为两个异号贡献的间距也在变小；这正是只量总电荷不能判断远场的例子。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1　用缝宽而不是双曲角。** 从 $\cosh t=c/a$ 得出 $\log(1/t)$ 和 $\log(a/g)$ 的关系。若改用半间隙 $b=g/2$，将 (25.2) 改写成 $b$ 的式子，区分改变的是哪一项。

</div>

<div data-mb-exercise="ch25-ex02">

**25.2　差势系数为何随距离减小而增大。** 对 $m\ge2$，证明 $\sinh t/\sinh(mt)$ 随 $t$ 严格递减。可先证明 $u\coth u$ 在 $u>0$ 上严格递增，再求对数导数。由此比较有限间隙的 $C_-$ 和孤立球尺度 $C_0$。

</div>

<div data-mb-exercise="ch25-ex03">

**25.3　改变去奇异截点。** 在第 2 节把 $\mathbf 1_{(0,1]}(x)$ 改为 $\mathbf 1_{(0,b]}(x)$，其中 $b>0$ 是固定的无量纲数。计算新余函数的积分，说明最终常数 $\gamma+\log2$ 不随 $b$ 改变。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4　两球等量异号时的近接触能量。** 在固定 $Q_R=Q$、$Q_L=-Q$ 下，写出外域场能和两球电压差的领先等价式。若 $Q=0$ 应如何表述？

</div>

<div data-mb-exercise="ch25-ex05">

**25.5　同势和差势能量如何叠加。** 对任意固定的 $V_R,V_L$，将能量按 $V_{\rm av}=(V_R+V_L)/2$、$V_{\rm h}=(V_R-V_L)/2$ 分解。判断何时随间隙减小有对数发散，并说出发散系数对 $V_{\rm av}$ 的依赖。

</div>

[查看习题解答](SOLUTIONS.md#第二十五章)
