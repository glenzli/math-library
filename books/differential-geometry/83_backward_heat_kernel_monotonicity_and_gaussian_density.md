# 第八十三章　在正在收缩的空间放置一个反向热核

上一章的演化估计可以控制同一片曲面上的弯曲关系，但若要观察一个可能出现奇异的时空点，我们会不断把它附近的图像放大。普通面积随时间减少，缩放又会改变面积的数值。需要一个同时认识空间与时间的测量方式：它只给未来的目标点附近一定权重，并且在适合平均曲率流的抛物尺度下保持不变。

## 83.1 选择正好具有抛物尺度不变量的核

设 $F_t:M^m\to\mathbb R^N$ 为第八十章中的光滑法向平均曲率流，$m\ge1$、$M$ 紧闭，固定环境点 $p$ 和时间 $T$，以下只考虑 $t<T$ 内存在光滑流的时间区间。记 $\tau=T-t$、$X=F_t-p$、$\boldsymbol{\mathcal H}=\Delta_{g_t}F_t$，把
$$
 \rho=\rho_{p,T}(F_t,t)
       =(4\pi\tau)^{-m/2}\exp\left(-\frac{|X|^2}{4\tau}\right)
 \tag{83.1}
$$
作为沿流的函数。这里指数的分母是时间，前置因子使用曲面维数 $m$，而不是环境维数 $N$；把空间乘 $s$、时间乘 $s^2$ 时，$\rho$ 恰乘 $s^{-m}$，与 $m$ 维诱导体积的缩放抵消。

在固定参数点对 $t$ 求导，利用 $X_t=\boldsymbol{\mathcal H}$，
$$
 \partial_t\log\rho=\frac m{2\tau}
     -\frac{\langle X,\boldsymbol{\mathcal H}\rangle}{2\tau}
     -\frac{|X|^2}{4\tau^2}.
$$
同一时刻在曲面上求导，则 $\nabla\log\rho=-X^\top/(2\tau)$（把切向分量拉回至参数域），并由 $\Delta|X|^2=2m+2\langle X,\boldsymbol{\mathcal H}\rangle$ 得
$$
 \frac{\Delta\rho}{\rho}=\Delta\log\rho+|\nabla\log\rho|^2
       =-\frac{m+\langle X,\boldsymbol{\mathcal H}\rangle}{2\tau}
                            +\frac{|X^\top|^2}{4\tau^2}.
$$
这两个导数相加，恰好消去维数项，且只余 $|X^\perp|^2$：
$$
 \partial_t\rho+\Delta\rho
    =-\rho\left(\frac{\langle X,\boldsymbol{\mathcal H}\rangle}{\tau}
                      +\frac{|X^\perp|^2}{4\tau^2}\right).
$$

## 83.2 Huisken 单调式与精确平方项

再计入 (80.2) 的体积密度导数，把平方的最后一项补齐：
$$
 \partial_t\rho-|\boldsymbol{\mathcal H}|^2\rho
    =-\Delta\rho-\rho\left|
                  \boldsymbol{\mathcal H}+\frac{X^\perp}{2\tau}
                              \right|^2 .
 \tag{83.2}
$$
定义随流的 Gaussian 加权面积 $G_{p,T}(t)=\int_M\rho\,dV_{g_t}$。由于 $M$ 紧闭，空间 Laplace 的积分为零，可在光滑时间内对积分求导，得
$$
 \boxed{
  \frac d{dt}G_{p,T}(t)
   =-\int_M\rho\left|\boldsymbol{\mathcal H}
                  +\frac{(F_t-p)^\perp}{2(T-t)}\right|^2dV_{g_t}
   \le0 .
 }
 \tag{83.3}
$$
这就是紧闭 Euclidean 流的 Huisken 单调公式，且在任意余维都成立。它只比较固定的目标 $(p,T)$ 的加权面积；如果同时改变目标点，导数公式会多出项。对非紧流则需要额外的积分与边缘控制，不能直接把紧流中的 $\int\Delta\rho=0$ 移过去。

平方为零正是同位收缩的方程。更准确地说，如果 $G_{p,T}$ 在一个正长的时间区间上恒定，则由 $\rho>0$ 及连续性，该区间内处处满足
$$
 \boldsymbol{\mathcal H}=-\frac{(F_t-p)^\perp}{2(T-t)} .
 \tag{83.4}
$$
考虑放大后的曲面 $\widetilde F_t=(F_t-p)/\sqrt{\tau}$，其速度为
$$
 \partial_t\widetilde F_t=\frac1{\sqrt{\tau}}
                  \left(\boldsymbol{\mathcal H}+\frac{X}{2\tau}\right).
$$
由 (83.4) 这个速度纯为切向。因此在任意紧子时间段，可以把其拉回为参数域的时间依赖光滑切向量场，并沿相反方向作重参数化，使 $\widetilde F_t$ 完全不动。反过来，这样的几何同位缩放流必满足 (83.4)，因而使加权面积恒定。这是精确等号刚性，不是直接宣称每一个奇异点的放大极限都存在且唯一。

## 83.3 给局部观测函数加权

同一个计算还能让空间观测函数参与单调式。若 $u(x,t)$ 是沿流的任意光滑实函数，则 (83.2) 和分部积分给
$$
 \boxed{
 \frac d{dt}\int_M u\rho\,dV
   =\int_M\rho(\partial_t-\Delta)u\,dV
        -\int_M u\rho
           \left|\boldsymbol{\mathcal H}+\frac{X^\perp}{2\tau}\right|^2dV .
 }
 \tag{83.5}
$$
没有遗漏 $\nabla u$ 和 $\nabla\rho$ 的项，因为 $\int u\Delta\rho=\int \rho\Delta u$ 在当前紧闭度量上成立。若 $u\ge0$ 且 $(\partial_t-\Delta)u\le0$，则这个加权量也单调不增。如果 $u$ 可以为负，最后的平方项不再确保符号，不能对任意带符号观测量断言单调性。

## 83.4 为什么一个光滑观察点的极限通常为一

若流在 $t=T$ 仍光滑且是浸入，$p\in F_T(M)$，那么 $F_T^{-1}(p)$ 由局部嵌入性离散，又是紧集，因此有有限个点，记为 $k$。在每个原像点取互不相交的参数图，把坐标中心放在那里，并选取使 $dF_T(0):\mathbb R^m\to\mathbb R^N$ 等距的线性坐标。由光滑性和 Taylor 展开，当 $t=T-\tau$、固定 $z$ 时，
$$
 F_{T-\tau}(\sqrt{\tau}z)-p
    =\sqrt{\tau}\,dF_T(0)z+O\big(\tau(1+|z|^2)\big).
$$
坐标中的密度 $\sqrt{\det g_{T-\tau}(\sqrt{\tau}z)}$ 趋向一；换元 $y=\sqrt{\tau}z$ 后，分母中的 $\tau^{m/2}$ 被 Jacobian 消去。故每个图的 Gaussian 被积函数逐点趋向 $(4\pi)^{-m/2}e^{-|z|^2/4}$。

这一步还得保证远离中心处无剩余质量。可让各图足够小，使 $|F_T(y)-p|\ge c|y|$，例如利用 $dF_T(0)$ 等距并让一阶 Taylor 余项的范数小于 $|y|/2$。紧闭与光滑性给 $|F_t(y)-F_T(y)|\le C\tau$，从而
$$
 |F_t(y)-p|^2\ge\tfrac12c^2|y|^2-C^2\tau^2 .
$$
换元之后，被积函数由与 $\tau$ 无关的常数乘 $e^{-c^2|z|^2/8}$ 支配，并可在图外补零。用支配收敛，每个图贡献极限一。在所选图之外的紧集，与 $p$ 的距离在 $T$ 时有正下界；较小的 $\tau$ 下仍有一个统一正下界，Gaussian 指数衰减胜过 $\tau^{-m/2}$，故图外积分趋零。因此
$$
 \boxed{\lim_{t\uparrow T}G_{p,T}(t)=k.}
 \tag{83.6}
$$
若 $p\notin F_T(M)$，同样的正距离论证给极限零；若 $F_T$ 为嵌入且 $p$ 在像上，则 $k=1$。对不光滑的终点，(83.3) 仍可保证单侧极限存在且非负，只要此前有一段紧闭光滑流，因为 $G$ 单调不增。但该极限的数值与几何形状不能再用上面的 Taylor 论证猜测。

## 习题

<div data-mb-exercise="ch83-ex01">

**练习 83.1。** 对以 $p$ 为中心并在 $T$ 收缩到点的 $m$ 维圆球，求 $G_{p,T}(t)$ 的显式常数（用单位 $m$ 维球面的面积表示），验证 (83.4)，并说明为什么这不是 (83.6) 的一个光滑终点例子。

</div>

<div data-mb-exercise="ch83-ex02">

**练习 83.2。** 对静止的 Euclidean 仿射 $m$ 平面 $P$，记 $d=\operatorname{dist}(p,P)$。直接求 $\int_P\rho_{p,T}\,dV_P$ 及其时间导数。不要借用紧流的积分公式，最后将它和 (83.3) 的平方在此例中作比较。

</div>

<div data-mb-exercise="ch83-ex03">

**练习 83.3。** 给定第八十章练习 80.5 中的缩放 $F_t\mapsto sF_{t/s^2}$，同时把目标 $(p,T)$ 换成 $(sp,s^2T)$。证明 Gaussian 加权面积在对应时刻完全相同；再对曲率平方耗散的积分连同时间微元检查尺度。

</div>

<div data-mb-exercise="ch83-ex04">

**练习 83.4。** 对从 $t=0$ 开始的紧闭流，令 $u=|F_t-q|^2+2mt$，$q$ 为任意固定环境点。证明 $\int_M u\rho_{p,T}\,dV$ 不增加；若终时 $T>0$ 是光滑终点且 $p\in F_T(M)$，证明任意早期 $t$ 的该加权量至少为 $k(|p-q|^2+2mT)$（$k$ 如 (83.6)）。

</div>

<div data-mb-exercise="ch83-ex05">

**练习 83.5。** 假设某紧闭光滑流一直延伸到 $T$ 时刻且 $p$ 为终时像上的一点。证明任一更早时刻的 $G_{p,T}(t)$ 不小于 $k$，并且严格大于 $k$。后一结论的证明必须利用紧性和终点确实仍为正维浸入的条件。

</div>

[查看本章题解](SOLUTIONS.md#第八十三章)
