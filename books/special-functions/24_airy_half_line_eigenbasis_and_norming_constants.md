# 第二十四章　一道上升的线性势，为什么把所有允许振型编号成 Airy 零点

半直线没有第二面墙，却也能只有离散的本征振型：让势能随距离增长，远处的质量就要付出越来越多能量。在线性势里，右端的平方可积解恰是一条平移后的 Airy 曲线，左端的墙再用它的零点筛选。这解释了候选本征值从哪来；要知道候选振型足以展开任意平方可积初值，还要补上一条紧性的证明。

## 24.1 势能代替远处的一面墙

在实 Hilbert 空间 $L^2(0,\infty)$ 上考虑微分式 $-u''+xu$ 与边界 $u(0)=0$。设
$$
 V=\left\{u\in H_0^1(0,\infty):\int_0^\infty x|u(x)|^2\,\mathrm dx<\infty\right\},\qquad
 q(u,v)=\int_0^\infty (u'v'+xuv)\,\mathrm dx .
$$
装上 $L^2$ 项后的 $q(u,u)+\|u\|_2^2$ 定义 $V$ 的平方范数。它使 $V$ 完备：Cauchy 列在 $H_0^1$ 中有极限，$\sqrt{x}u$ 的 $L^2$ 极限在每个有限区间内也与原极限相符，因而全线是同一个加权函数。

若一列 $u$ 的 $V$ 范数有统一上界，则对每个 $R>0$，
$$
 \int_R^\infty |u(x)|^2\,\mathrm dx\le R^{-1}
              \int_R^\infty x|u(x)|^2\,\mathrm dx .
 \tag{24.1}
$$
在固定的 $[0,R]$ 上，一维 $H^1$ 到 $L^2$ 的嵌入紧；对 $R$ 取一列趋于无穷的整数并抽对角子列，再用 (24.1) 控制尾部，得 $V$ 到半直线 $L^2$ 的紧嵌入。空旷的半直线本身不提供紧性，正是势能禁止一列等高的波形无代价地迁往远处。

给定 $f\in L^2$，以 $Kf\in V$ 表示
$$
 q(Kf,v)+\langle Kf,v\rangle=\langle f,v\rangle,\qquad v\in V
 \tag{24.2}
$$
的唯一解。存在唯一性由 $V$ 内积的 Riesz 表示，且 $\|Kf\|_V\le\|f\|_2$。把 $K$ 视为 $L^2$ 中的算子，由紧嵌入知它紧；在 (24.2) 中代入另一份解作测试便见它自伴、非负。$V$ 包含所有紧支光滑测试函数，稠密于 $L^2$，所以若 $Kf=0$ 则 $f=0$。紧自伴谱定理给出 $L^2$ 的一组标准正交本征基，非零本征值 $\rho>0$ 对应弱方程
$$
 q(u,v)=\lambda\langle u,v\rangle,\qquad
 \lambda=\rho^{-1}-1>0.
$$
最后的不等式来自 $q(u,u)>0$ 对每个非零 $u$。于是 $K$ 是 Dirichlet 算子 $A_D=-\mathrm d^2/\mathrm dx^2+x$ 的 $(A_D+I)^{-1}$；没有预先假定微分方程给出的候选已经完备。

## 24.2 对上平方可积的末端与 Dirichlet 的起端

对实 $\lambda$ 写 $a_\lambda(x)=\operatorname{Ai}(x-\lambda)$。把弱方程先在内点上解释成 $u''=(x-\lambda)u$；一维局部 $H^1$ 函数连续，由方程得到 $u$ 是经典解，且可延到左端。右端只有 $a_\lambda$ 一条平方可积方向：[第二十章](20_airy_contour_and_positive_axis_asymptotics.md)的正轴结果不仅给出它的指数衰减，也给出另一条独立解的指数增长，平移后结论不变。因此弱本征函数只能是 $a_\lambda$ 的倍数。

**定理 24.1（Dirichlet 谱及归一化）。** 按从大到小排列 $\operatorname{Ai}$ 的负实零点 $a_1>a_2>\cdots$。算子 $A_D$ 的本征值是 $\lambda_n=-a_n$，均为单本征值；选择如下符号得到标准正交基：
$$
 e_n(x)=\frac{\operatorname{Ai}(x-\lambda_n)}{\operatorname{Ai}'(-\lambda_n)} .
 \tag{24.3}
$$

**证明。** $a_\lambda(0)=0$ 正是 $\operatorname{Ai}(-\lambda)=0$。反过来每个这样的根产生一个属于 $V$ 的函数，由常微分方程和边界代入即可得到弱方程；测试函数可先取紧支光滑函数，再由截断与 $H_0^1$ 逼近在 $V$ 中稠密延伸。Ai 与 Ai 的导数不可能同点为零，否则初值唯一性使它恒为零。归一化直接由
$$
 \frac{\mathrm d}{\mathrm dt}
 \bigl(t\operatorname{Ai}(t)^2-\operatorname{Ai}'(t)^2\bigr)
 =\operatorname{Ai}(t)^2
$$
积分得
$$
 \int_0^\infty a_\lambda(x)^2\,\mathrm dx
   =\operatorname{Ai}'(-\lambda)^2+\lambda\operatorname{Ai}(-\lambda)^2 .
 \tag{24.4}
$$
无穷远端点项由正轴渐近消失；在 Dirichlet 零点第二项为零。因此 $e_n$ 长度为一，且这一符号约定让 $e_n'(0)=1$。正交与完备由第 24.1 节的紧算子构造。一条平方可积解方向也确保了每个本征值的单重性。$\square$

若只想核查零点记号或数表，可以对照 [NIST 的 Airy 零点表](https://dlmf.nist.gov/9.9)。在这里，零点的排列不是另为每个函数指定模态编号：紧算子的本征基证明了这些编号已经覆盖全部振型。

## 24.3 一个边界 Wronskian 能算出两个平移的重叠

用两个方程 $(-\mathrm d^2/\mathrm dx^2+x)a_\lambda=\lambda a_\lambda$ 与对应的 $\mu$ 方程互乘后相减，再积分得
$$
 (\lambda-\mu)\int_0^\infty a_\lambda(x)a_\mu(x)\,\mathrm dx
   =a_\lambda'(0)a_\mu(0)-a_\lambda(0)a_\mu'(0).
 \tag{24.5}
$$
无穷远项仍为零，左端项来自分部积分。若两参数是不同本征值，右端为零；若只有一个参数满足 Dirichlet 条件，公式则定量给出了另一次平移在该模态上的投影。[下一章](25_airy_green_resolvent_and_robin_interlacing.md)把同一个思路用到点源和 Robin 边界。

## 习题

<div data-mb-exercise="ch24-ex01">

**24.1　不给数表，先证明最低能量不太低。** 利用 $u(0)=0$ 证明对 $R>0$，
$$
 \|u\|_2^2\le \tfrac12 R^2\|u'\|_2^2
      +R^{-1}\int_0^\infty x|u|^2\,\mathrm dx .
$$
取 $R=1$ 给出 $\lambda_1$ 的下界。

</div>

<div data-mb-exercise="ch24-ex02">

**24.2　一个未命中边界的平移投影到已知模态上。** 固定 $n$、实数 $\mu\ne\lambda_n$，用 (24.5) 求 $\int_0^\infty e_n(x)a_\mu(x)\,\mathrm dx$，并检查 $\mu\to\lambda_n$ 时公式的极限。

</div>

<div data-mb-exercise="ch24-ex03">

**24.3　线性势的斜率改了，谱间距怎样变。** 对 $A_c=-\mathrm d^2/\mathrm dx^2+cx$，其中 $c>0$，求归一化本征函数与本征值如何由 (24.3) 缩放。

</div>

<div data-mb-exercise="ch24-ex04">

**24.4　扩散时最慢的一条模态。** 对 $f\in L^2$，令 $f_n=\langle f,e_n\rangle$，写出特征展开给出的 $u(t)=e^{-tA_D}f$。说明正时间该级数为何在 $V$ 内收敛，并证明 $\|u(t)\|_2\le e^{-t\lambda_1}\|f\|_2$。

</div>

<div data-mb-exercise="ch24-ex05">

**24.5　截去高能振型还剩多少误差。** 对 (24.2)，设 $u_N$ 是 $Kf$ 的前 $N$ 模态和。用 $\lambda_{N+1}$ 与 $f$ 的高模态剩余量，给出 $L^2$ 误差与 $V$ 误差的上界。

</div>
