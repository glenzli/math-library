# 第十二章　温度大于零时，区间粒子数留下多少边界涨落

第九章的零温费米海把一段动量模式恰好填满，因而区间数涨落只剩对数项。稍微升温，原先全满或全空的分界变软，区间中的涨落重新有了与长度成正比的一项。下面在一条最简单的色散带上求出这项的热力学含义，还能将边界修正与剩余误差分开：固定正温度时，误差随区间变长指数减小。

## 12.1 从热占据到区间计数

在一维格点链上用 $k\in[-\pi,\pi]$ 记无量纲波数，取能量单位使相邻跃迁的系数为一，色散为 $\varepsilon(k)=-2\cos k$。逆温度 $\beta>0$、化学势 $\mu\in\mathbb R$ 固定。按第三章的费米巨正则分布，动量占据函数和位置核为
$$
p_\beta(k)=\frac{1}{1+e^{\beta(\varepsilon(k)-\mu)}},\qquad
K_\beta(r)=\frac1{2\pi}\int_{-\pi}^{\pi}p_\beta(k)e^{irk}\,dk,\quad r\in\mathbb Z.
$$
先取大周期环、对固定长度的窗口取极限，核的 Riemann 和给出这个积分；第八章的计数生成式则依核的有限子矩阵连续地传下来。同一个窗口若靠另一种固定粒子数的整体条件构造，不能未经校核直接用下式。

记长度为 $\ell$ 的窗口的粒子数为 $N_\ell$，并写
$$
\rho_\beta=K_\beta(0),\qquad
\chi_\beta=\frac1{2\pi}\int_{-\pi}^{\pi}p_\beta(k)(1-p_\beta(k))\,dk .
$$
沿用 (9.5)，有 $\mathbb E N_\ell=\ell\rho_\beta$，且
$$
V_\beta(\ell):=\operatorname{Var}(N_\ell)
=\ell\chi_\beta+
2\sum_{r\ge1}\min(r,\ell)|K_\beta(r)|^2 .
\tag{12.1}
$$
第一项来自未完全占据的动量模式；第二项可计为窗口内外的跨界格点对。由于 $0<p_\beta(k)<1$，$\chi_\beta>0$。还可在积分中对 $\mu$ 求导，$\partial_\mu p_\beta=\beta p_\beta(1-p_\beta)$，所以
$$
\partial_\mu\rho_\beta=\beta\chi_\beta .
\tag{12.2}
$$
这个响应是在同一正温度改变化学势，不是固定全链粒子数下的响应。

## 12.2 一个复条带给出指数余量

记 $a_\beta=\operatorname{arsinh}(\pi/(4\beta))>0$。

**定理 12.1（热核的衰减和常数边界修正）。** 对所有整数 $r$，
$$
|K_\beta(r)|\le e^{-a_\beta |r|}.
$$
因此 $b_\beta=2\sum_{r\ge1}r|K_\beta(r)|^2$ 有限，且
$$
0\le \ell\chi_\beta+b_\beta-V_\beta(\ell)
\le 2e^{-2a_\beta\ell}
   \frac{e^{-2a_\beta}}{(1-e^{-2a_\beta})^2}.
\tag{12.3}
$$

**证明。** 将 $k$ 延成 $k+iy$，能量的虚部为 $2\sin k\,\sinh y$，故在 $|y|\le a_\beta$ 时，有 $|\operatorname{Im}(\beta(\varepsilon(k+iy)-\mu))|\le\pi/2$。于是分母 $1+\exp(\beta(\varepsilon-\mu))$ 的实部至少一，既不为零，倒数的模又至多一。紧带上分母不为零，也就在其邻域全纯。若 $r\ge0$，把 Fourier 积分路径移到 $k+ia_\beta$，竖边因 $2\pi$ 周期性抵消；因子 $e^{ir(k+ia_\beta)}$ 便贡献 $e^{-ra_\beta}$。负指标用共轭对称也得相同界。最后从 (12.1) 与 $b_\beta$ 的定义相减，差恰是 $2\sum_{r>\ell}(r-\ell)|K_\beta(r)|^2$。用衰减界，将 $r=\ell+j$ 代入并求 $\sum_{j\ge1} j e^{-2a_\beta j}$，即得到 (12.3)。

因此固定温度时，$V_\beta(\ell)$ 的斜率趋于 $\chi_\beta$，直线截距为 $b_\beta$，靠近这条线是从下方靠近。不要把 $b_\beta$ 随温度的变化藏在「常数」里：当温度趋零时，$a_\beta$ 缩小，截距可以越来越大。下一章将算出其增长速度。

## 12.3 高温时，第一个边界修正来自最近邻

**命题 12.2（高温首项）。** 固定 $\mu$，当 $\beta\downarrow0$ 时，
$$
\rho_\beta=\tfrac12+\tfrac{\mu}{4}\beta+O(\beta^3),\qquad
\chi_\beta=\tfrac14-\tfrac{2+\mu^2}{16}\beta^2+O(\beta^4),
\qquad b_\beta=\tfrac18\beta^2+O(\beta^4).
\tag{12.4}
$$

**证明。** 写 $f(u)=(1+e^u)^{-1}$，则 $f(0)=1/2,f'(0)=-1/4,f''(0)=0$。因为 $\varepsilon-\mu$ 有界且具连续导数，Taylor 展开同时给函数和一阶导数的统一界：
$$
p_\beta(k)=\tfrac12+\tfrac{\beta}{4}(\mu+2\cos k)+O_{C^1}(\beta^3).
$$
取均值得 $\rho_\beta$。又 $p_\beta(1-p_\beta)=1/4-(p_\beta-1/2)^2$，对平方取平均，用 $\cos k$ 的均值零、$\cos^2 k$ 的均值 $1/2$，得 $\chi_\beta$ 展开。对边界项，$r=1$ 的傅里叶系数为 $\beta/4+O(\beta^3)$，而 $r\ge2$ 只能来自 $C^1$ 误差。由导数的 Parseval 恒等式，$\sum_{r\ge2}r^2|K_\beta(r)|^2=O(\beta^6)$，故这段对 $b_\beta$ 只贡献更高阶；最近邻的平方项乘二便给 $\beta^2/8+O(\beta^4)$。

## 习题

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 在 $\beta=0$ 的模型极限取 $p_0(k)=1/2$。求窗口计数分布、其方差和边界项，指出为什么此处各位置可以独立。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 取 $\mu=0$、$\beta>0$。证明 $p_\beta(k+\pi)=1-p_\beta(k)$，求 $\rho_\beta$，并判断哪些非零偶数指标的热核必为零。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 继续取 $\mu=0$。证明 $K_\beta(1)>0$，写出两格计数方差，并给出高温下到 $\beta^2$ 阶的变化。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 用 (12.1) 证明固定温度时区间每多一格的方差增量单调不增，并求其极限。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 取 $\mu=1$，从高温展开求每格大区间方差与边界截距的前两阶。再解释最近邻以外的协方差之和为何不会贡献 $\beta^2$ 阶的边界项。

</div>

[本章习题解答](SOLUTIONS.md#第十二章)
