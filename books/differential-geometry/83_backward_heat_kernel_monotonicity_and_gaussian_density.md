# 第八十三章　反向热核、Huisken 单调性与 Gaussian 密度

研究平均曲率流在给定时空点附近的局部行为，需要与抛物缩放相容的面积测度。普通诱导面积虽随时间减小，却不具有尺度不变性。本章构造维数归一化的反向 Gaussian 热核，证明其加权面积的单调性，并分析等号及光滑终点的密度。

## 83.1 维数归一化的反向 Gaussian 热核

设 $F_t:M^m\to\mathbb R^N$ 为第八十章中的光滑法向平均曲率流，$m\ge1$、$M$ 紧闭，固定环境点 $p$ 和时间 $T$，以下只考虑 $t<T$ 内存在光滑流的时间区间。记 $\tau=T-t$、$X=F_t-p$、$\boldsymbol{\mathcal H}=\Delta_{g_t}F_t$，把
$$
 \rho=\rho_{p,T}(F_t,t)
       =(4\pi\tau)^{-m/2}\exp\left(-\frac{|X|^2}{4\tau}\right)
 \tag{83.1}
$$
作为沿流的函数。这里指数的分母是时间，前置因子使用曲面维数 $m$，而不是环境维数 $N$；把空间乘 $s$、时间乘 $s^2$ 时，$\rho$ 恰乘 $s^{-m}$，与 $m$ 维诱导体积的缩放抵消。

该核的环境变量是 $F_t$ 的位置，而非固定参数域的坐标；时间导数在固定参数点计算，包含位置随流运动的贡献。归一因子按浸入维数选取，正是为了使 $m$ 维切平面的 Gaussian 总积分等于一。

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
两式相加，维数项抵消，并将环境位置平方的差表示为法向长度平方 $|X^\perp|^2$：
$$
 \partial_t\rho+\Delta\rho
    =-\rho\left(\frac{\langle X,\boldsymbol{\mathcal H}\rangle}{\tau}
                      +\frac{|X^\perp|^2}{4\tau^2}\right).
$$

## 83.2 Huisken 单调公式及等号情形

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
式 (83.3) 为紧致无边界 Euclidean 平均曲率流的 Huisken 单调公式，在任意余维均成立。目标时空点 $(p,T)$ 在求导过程中保持固定；若目标也随时间变化，则需计入相应导数。对非紧流应用该公式还须验证可积性及无穷远边界项的消失，以论证 $\int\Delta\rho=0$。

将 (83.3) 从 $t_0$ 积分至 $t_1<T$ 得到严格的耗散恒等式
$$
 G_{p,T}(t_0)-G_{p,T}(t_1)=
 \int_{t_0}^{t_1}\!\int_M \rho
 \left|\boldsymbol{\mathcal H}+\frac{X^\perp}{2\tau}\right|^2dV_{g_t}\,dt.
$$
对于给定的紧时间区间，所有积分均有限；令 $t_1\uparrow T$ 时右端由单调收敛趋向相应的不定积分，因此即使终时不光滑，该加权平方耗散在半开时段上的总量也由初始值控制。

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
由 (83.4)，该速度为切向速度。在任意紧子时间段内，可将它拉回为参数域上随时间变化的光滑切向量场，并通过反向流作重参数化，使 $\widetilde F_t$ 不随时间变化。反之，几何上的同位缩放流满足 (83.4)，故加权面积恒定。这给出单调公式的等号刚性；一般奇异点的放大极限存在性与唯一性需要另行证明。

这里的反向命题须指定同一个 $p,T$ 以及比例 $\sqrt{T-t}$：若 $F_t(M)$ 经光滑重参数化写为 $p+\sqrt{T-t}\,F_*(M)$，则对该表示求导，法向速度为 $-(F_t-p)^\perp/[2(T-t)]$。这并非对任意变化中心或比例的相似运动都成立。

## 83.3 带权函数的局部积分演化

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
分部积分后不含 $\nabla u$ 和 $\nabla\rho$ 的额外交叉项，因为在当前紧致无边界度量上 $\int u\Delta\rho=\int \rho\Delta u$。若 $u\ge0$ 且 $(\partial_t-\Delta)u\le0$，则该加权积分单调不增。若 $u$ 可取负值，平方项对积分导数的贡献不再必为非正，故一般带符号权函数不具有此单调性。

## 83.4 光滑终点的 Gaussian 密度及原像重数

若流在 $t=T$ 仍光滑且是浸入，$p\in F_T(M)$，那么 $F_T^{-1}(p)$ 由局部嵌入性离散，又是紧集，因此有有限个点，记为 $k$。在每个原像点取互不相交的参数图，把坐标中心放在那里，并选取使 $dF_T(0):\mathbb R^m\to\mathbb R^N$ 等距的线性坐标。由光滑性和 Taylor 展开，当 $t=T-\tau$、固定 $z$ 时，
$$
 F_{T-\tau}(\sqrt{\tau}z)-p
    =\sqrt{\tau}\,dF_T(0)z+O\big(\tau(1+|z|^2)\big).
$$
坐标中的密度 $\sqrt{\det g_{T-\tau}(\sqrt{\tau}z)}$ 趋向一；换元 $y=\sqrt{\tau}z$ 后，分母中的 $\tau^{m/2}$ 被 Jacobian 消去。故每个图的 Gaussian 被积函数逐点趋向 $(4\pi)^{-m/2}e^{-|z|^2/4}$。

展开中 $F_{T-\tau}(0)-p=O(\tau)$，而 $dF_{T-\tau}(0)=dF_T(0)+O(\tau)$。因此换元后的一阶项正确，分母因子与坐标 Jacobian 恰好相消。Gaussian 极限按每个原像计数，而不是按环境像中不同切空间计数；若多个原像具有相同切空间，仍各贡献一。

这一步还得保证远离中心处无剩余质量。可让各图足够小，使 $|F_T(y)-p|\ge c|y|$，例如利用 $dF_T(0)$ 等距并让一阶 Taylor 余项的范数小于 $|y|/2$。紧闭与光滑性给 $|F_t(y)-F_T(y)|\le C\tau$，从而
$$
 |F_t(y)-p|^2\ge\tfrac12c^2|y|^2-C^2\tau^2 .
$$
换元之后，被积函数由与 $\tau$ 无关的常数乘 $e^{-c^2|z|^2/8}$ 支配，并可在图外补零。用支配收敛，每个图贡献极限一。在所选图之外的紧集，与 $p$ 的距离在 $T$ 时有正下界；较小的 $\tau$ 下仍有一个统一正下界，Gaussian 指数衰减胜过 $\tau^{-m/2}$，故图外积分趋零。因此

取固定小坐标球作为每张图的积分域，其余为紧集；图中的诱导体积密度在闭坐标子域及充分靠近 $T$ 的时刻一致有界。换元后的扩张球域逐渐覆盖 $\mathbb R^m$，补零后的函数既逐点收敛，又满足所述可积 Gaussian 上界。标准一维积分 $\int_{\mathbb R}e^{-z^2/4}dz=2\sqrt\pi$ 与乘积积分给每图极限一。
$$
 \boxed{\lim_{t\uparrow T}G_{p,T}(t)=k.}
 \tag{83.6}
$$
若 $p\notin F_T(M)$，同样由正距离估计可知极限为零；若 $F_T$ 为嵌入且 $p$ 在其像上，则 $k=1$。对不光滑终点，只要此前有一段紧致无边界光滑流，(83.3) 仍保证 $G$ 有非负的单侧极限，但这一极限的数值与相应的几何结构不能由上述光滑 Taylor 展开确定。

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
