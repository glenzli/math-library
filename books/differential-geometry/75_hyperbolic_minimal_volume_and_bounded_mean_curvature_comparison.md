# 第七十五章　有界平均曲率与双曲极小浸入的体积比较

在 Euclidean 环境中，径向函数 $\rho^2/2$ 的 Hessian 等于度量。常负曲率环境中的径向 Hessian 具有不同的比较系数，因此需要选取与双曲模型球体积相适配的径向积分函数。本章首先建立有界平均曲率对 Euclidean 体积单调性的指数校正，然后证明双曲空间中极小浸入相对于双曲模型球体积的单调性。

## 75.1 有界平均曲率的 Euclidean 单调性校正

先仍取 Euclidean 环境，设 $F:M^m\to\mathbb R^N$ 是适当等距浸入，固定点 $p$ 与半径 $R_0$，要求原边界不落在 $B_{R_0}(p)$ 内。采用 (64.1) 的平均曲率向量规范，即 $\Delta_g F=mH$。假设在这片区域中 $|H|\le H_0$，其中 $H_0\ge0$。当 $H_0=0$ 时无需额外半径限制；否则先只考虑 $0<r<\min\{R_0,1/H_0\}$。仍写 $\rho=|F-p|$ 和 $V(r)=\operatorname{Vol}_g(\{\rho<r\})$。有
$$
 \Delta_g(\rho^2/2)=m+m\langle H,F-p\rangle
                   \ge m(1-H_0\rho)>0 .
$$
这个正性使第七十四章关于临界集零体积和余面积的论证仍然适用；因此在所述半径区间内 $V$ 绝对连续、满足 (74.3)。积分精确散度式，在正则半径得

在 $H_0>0$ 的所述半径范围，$\rho^2/2$ 的 Laplace 严格为正，因而临界集零体积及每层面零体积；层面积公式及绝对连续性与上一章的推导完全相同。这里平均曲率采用迹的平均，故指数校正系数为 $mH_0$。
$$
 r\int_{\{\rho=r\}}|\nabla\rho|\,dS_g
       =mV(r)+m\int_{M_r}\langle H,F-p\rangle\,dV_g
       \ge m(1-H_0r)V(r).
$$
由 $|\nabla\rho|\le1$，将层积分替换为 $V'(r)$ 所得的左端不小于原值，故

事实上 $rV'(r)\ge m(1-H_0r)V(r)$ 对几乎处处半径成立，故 $V'(r)-(m/r-mH_0)V(r)\ge0$。乘以正因子 $e^{mH_0r}r^{-m}$ 即为下式，不需假定 $V(r)>0$ 后使用对数微分。
$$
 \boxed{\frac{d}{dr}\bigl(e^{mH_0r}r^{-m}V(r)\bigr)\ge0
           \quad\text{几乎处处}.}
 \tag{75.1}
$$
若 $p$ 位于像中，局部图像的计算仍给出小球密度极限 $d\ge1$（无需极小性），因此 $V(r)\ge d\omega_m r^m e^{-mH_0r}$。该校正单调量适用于允许非零平均曲率的情形。上述半径限制用于保证绝对连续性；不能仅凭指数表达式对全部正半径有定义，就扩大本证明所得的适用区间。

## 75.2 双曲模型的径向向量场

现在环境为单连通双曲空间 $\mathbb H^N_{-\beta^2}$，$\beta>0$。设 $F:M^m\to\mathbb H^N_{-\beta^2}$ 为适当等距极小浸入，$m\ge2$，固定环境点 $p$，仍在半径 $r<R_0$ 的球内排除原流形边界。取环境距离 $\rho$ 沿浸入的拉回。双曲极坐标中的单位球面角向尺度为
$$
 s_\beta(r)=\frac{\sinh(\beta r)}{\beta}.
$$
这是常曲率 Jacobi 方程 $s''=\beta^2s$、$s(0)=0$、$s'(0)=1$ 的解；由法坐标（第十六章）及恒定径向曲率，极坐标度量为 $dr^2+s_\beta(r)^2g_{S^{N-1}}$。没有割点（第十五章的 Cartan–Hadamard）。记 $h(r)=s_\beta'(r)/s_\beta(r)$。由这一翘曲度量的联络公式（第四十二章），距离 Hessian 在环境内为
$$
 \nabla_X^2 \rho=h(\rho)(g_X-d\rho\otimes d\rho)
 \qquad(\rho>0).
$$
这里下标 $X$ 表示环境度量。沿极小浸入取切空间迹，平均曲率项为零，故
$$
 \Delta_g\rho=h(\rho)(m-|\nabla_g\rho|^2),
 \qquad |\nabla_g\rho|\le1 .
$$
同样由链式法则，环境中的 $\cosh(\beta\rho)$ 在中心也光滑，其 Hessian 为 $\beta^2\cosh(\beta\rho)g_X$，所以沿 $M$ 的 Laplace 为 $m\beta^2\cosh(\beta\rho)>0$。这保证临界集零体积，适用同样的余面积导数 (74.3)。

在环境中心的法坐标中，$\rho^2$ 光滑，$\cosh(\beta\rho)$ 可展开为 $\rho^2$ 的光滑偶幂级数；在中心以外，由距离 Hessian 公式逐项计算得到 Hessian 恒等式，再由连续性延至中心。拉回后的临界点与正半径距离临界点一致，故可用严格正 Laplace 排除正体积临界集。

定义 $m$ 维双曲模型球体积的径向积分
$$
 I(r)=\int_0^r s_\beta(u)^{m-1}\,du,\qquad
 \xi(r)=\frac{I(r)}{s_\beta(r)^{m-1}}>0 .
$$
模型球体积为 $m\omega_m I(r)$。由于 $s_\beta(r)$ 等于 $r$ 乘以关于 $r^2$ 的光滑正函数，$I(r)$ 为 $r^m$ 乘以光滑偶函数，故 $\xi$ 等于 $r$ 乘以光滑偶函数。因此 $\xi(\rho)\nabla_g\rho$ 在 $\rho=0$ 处仍光滑（利用 $\rho\nabla_g\rho=\nabla_g(\rho^2/2)$），从而可以应用散度定理。

由 $\xi'=1-(m-1)h\xi$，
$$
 \operatorname{div}_g(\xi(\rho)\nabla_g\rho)
    =1+(m h(\rho)\xi(\rho)-1)(1-|\nabla_g\rho|^2).
 \tag{75.2}
$$
为了确定这一额外项的符号，写
$$
 B(r)=\frac{s_\beta(r)^m}{m s_\beta'(r)}
     =\frac{s_\beta(r)^{m-1}}{m h(r)} .
$$
由 $s_\beta''=\beta^2s_\beta$，有
$$
 B'(r)=s_\beta(r)^{m-1}-\frac{s_\beta(r)^m s_\beta''(r)}
                                      {m s_\beta'(r)^2}
        \le I'(r).
$$
$B(0)=I(0)=0$，故 $B(r)\le I(r)$，从中得到 $m h(r)\xi(r)\ge1$（双曲情况下 $r>0$ 时严格）。

对于 $\beta>0$ 且 $r>0$，$s_\beta(r)>0,s_\beta''(r)>0,s_\beta'(r)>0$，故 $I'(r)-B'(r)>0$，积分得 $I>B$，从而 $mh\xi>1$。这同时说明 (75.2) 的额外项仅在 $|\nabla_g\rho|=1$ 时为零（对于正半径）。

## 75.3 双曲模型球体积的归一单调性

由 (75.2)，$\operatorname{div}_g(\xi\nabla\rho)\ge1$。积分到 $\{\rho<r\}$，对正则半径得到
$$
 V(r)\le \xi(r)\int_{\{\rho=r\}}|\nabla\rho|\,dS_g
        \le \xi(r)V'(r).
$$
由 $1/\xi=I'/I$ 及绝对连续性可得
$$
 \boxed{\frac{d}{dr}\frac{V(r)}{m\omega_m I(r)}\ge0
        \quad\text{几乎处处}.}
 \tag{75.3}
$$
若中心 $p$ 在像内有 $d$ 个原像，环境法坐标与 Euclidean 切平面的局部图像面积估计（第七十四章）给 $V(r)/(\omega_m r^m)\to d$；而 $m\omega_m I(r)\sim\omega_m r^m$，所以
$$
 V(r)\ge d\,m\omega_m\int_0^r s_\beta(u)^{m-1}\,du .
$$
经过中心的单层全测地双曲 $m$ 维子空间，其球内体积恰等于上述下界（$d=1$），故模型常数可以达到。与 Euclidean 情形相比，双曲模型的球体积在大半径处为指数增长而非多项式增长，反映了环境曲率对体积比较的影响。

事实上在正则半径处还可保留两个非负余量。记 $J(r)=\int_{\{\rho<r\}}(m h(\rho)\xi(\rho)-1)(1-|\nabla_g\rho|^2)\,dV_g$（中心处按光滑散度差的连续值理解）。由 (75.2)，$V(r)+J(r)=\xi(r)\int_{\{\rho=r\}}|\nabla_g\rho|\,dS_g$。因此
$$
 \frac{d}{dr}\frac{V(r)}{I(r)}
   =\frac{1}{I(r)}\int_{\{\rho=r\}}
        \frac{1-|\nabla_g\rho|^2}{|\nabla_g\rho|}\,dS_g
     +\frac{J(r)}{I(r)\xi(r)}\ge0 .
$$
各项均来自前述正则层面和绝对连续性；这一精确导数分解不需要将双曲模型的面积增长近似为 Euclidean 幂函数。若归一比在某个开放半径区间恒定，则对该区间几乎处处的半径 $J(r)=0$，而 $mh\xi>1$ 迫使相应球内所有正半径点满足 $|\nabla_g\rho|=1$。本章只将此作为等号的径向切性条件，不另声称未经证明的全局几何分类。

## 习题

<div data-mb-exercise="ch75-ex01">

**练习 75.1。** 在 Euclidean 空间的半径 $R$ 圆球面 $S^2_R$ 上，固定一个面的点作为环境球的中心 $p$，计算 $0<r<2R$ 时球面落在环境球 $B_r(p)$ 内的面积。为什么未经指数修正的面积比即使恒定，也不能对非极小浸入推出平面结论？

</div>

<div data-mb-exercise="ch75-ex02">

**练习 75.2。** 对双曲径向函数 $\xi=I/s_\beta^{m-1}$，求 $r\downarrow0$ 时展开式直至 $r^3$ 项，并核对 Euclidean 极限 $\xi=r/m$。

</div>

<div data-mb-exercise="ch75-ex03">

**练习 75.3。** 对经过中心的全测地 $\mathbb H^m_{-\beta^2}$ 单层嵌入，直接由极坐标计算 $V(r)$ 和层积分；检查 (75.2) 中的额外项为何为零，及 (75.3) 的等号。

</div>

<div data-mb-exercise="ch75-ex04">

**练习 75.4。** 若双曲环境中的适当极小浸入没有边界且中心在像内，求 (75.3) 的模型下界在大半径时的指数主阶。推断这样的外部球内体积能否始终只按半径的任意固定幂增长。

</div>

<div data-mb-exercise="ch75-ex05">

**练习 75.5。** 证明不存在正维数的闭极小浸入到双曲空间。用 $\cosh(\beta\rho)$ 在浸入上的 Laplace 恒等式直接给反证，而不先假设当前有适当的全局径向坐标图。

</div>

[查看本章题解](SOLUTIONS.md#第七十五章)
