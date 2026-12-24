# 第三十四章　丝带的链接整数，怎样拆成边线扭转与中心线盘绕

沿一条空间曲线推开半指宽，再比较两条边线，可以得到一个整数链接数。现在把这条缝挤到零：远离两探针重合的地方，积分只看中心线本身；贴近重合的窄带，残留的却是法向如何沿线扭转。两个量各自不必是整数，合在一起才给回那一个自链接数。

**先修。** [Gauss 链接积分](33_gauss_linking_integral_and_direction_map_degree.md)与[法管和框架](14_framing_twists_self_linking_and_preferred_longitude.md)。

## 34.1　两个实数测的不是同一件事

设 $\gamma:\mathbb R/L\mathbb Z\to\mathbb R^3$ 为光滑、按弧长参数的嵌入闭曲线，$T=\gamma'$。取光滑单位法向 $U$，$U\perp T$。对足够小的 $\varepsilon>0$，曲线 $\gamma_\varepsilon=\gamma+\varepsilon U$ 是法管内的推离线；所有这类小正 $\varepsilon$ 都给同一个自链接数，记为 $\operatorname{Lk}(\gamma,U)$。

定义扭转（twist）为

$$
\operatorname{Tw}(\gamma,U)=\frac1{2\pi}\int_0^L(T\times U)\cdot U'\,ds.
$$

它累计的是 $U$ 绕切向为轴的转速，不包括 $U'$ 沿切向的那部分。中心线的盘绕（writhe）定义为

$$
\operatorname{Wr}(\gamma)=\frac1{4\pi}\int_{s\ne t}
\frac{(\gamma(s)-\gamma(t))\cdot(T(s)\times T(t))}
{|\gamma(s)-\gamma(t)|^3}\,ds\,dt. \tag{34.1}
$$

此处不能直接把两条相同曲线送进链接数定义；(34.1) 只是去掉对角线后的实积分。它确实可积：令 $t=s+h$，分母在小 $h$ 时为 $|h|^3$ 的常倍，分子至少为 $O(|h|^3)$，因为位移的首项 $-hT(s)$ 与叉积垂直，位移剩余 $O(h^2)$，叉积为 $O(h)$。界在紧的参数圆上一致。故对角线附近的被积函数有界，其余位置光滑。

## 34.2　薄缝的 Gauss 积分极限

**定理 34.1（丝带的链接分解）。**

$$
\operatorname{Lk}(\gamma,U)=\operatorname{Wr}(\gamma)+\operatorname{Tw}(\gamma,U). \tag{34.2}
$$

**证明。** 在 Gauss 积分中取两条曲线 $\gamma,\gamma_\varepsilon$。先固定一条窄带 $|h|<\delta<L/2$。带外与对角线保持距离，$\varepsilon\downarrow0$ 时被积函数一致趋于 (34.1) 对应的函数。带内将 $\varepsilon$ 与 $h$ 同时视为小量，并记 $T,U$ 及其导数都在 $s$ 取值。Gauss 核的位移与第二根切向分别是

$$
\gamma(s)-\gamma_\varepsilon(s+h)=-hT-\varepsilon U+O(h^2+\varepsilon|h|),
\quad
\gamma_\varepsilon'(s+h)=T+hT'+\varepsilon U'+O(h^2+\varepsilon|h|).
$$

前一式中的 $-hT$ 与整个叉积 $T(s)\times\gamma_\varepsilon'(s+h)$ 垂直。用 $T\perp U$ 和 $\|T\|=\|U\|=1$，分母还原为 $(h^2+\varepsilon^2)^{3/2}(1+O(|h|))$，小带内的一致相对误差来自位移余项 $O(|h|(|h|+\varepsilon))$。于是完整核等于

$$
\frac{\varepsilon^2(T\times U)\cdot U'-\varepsilon h\,U\cdot(T\times T')}
{(h^2+\varepsilon^2)^{3/2}}
+O\!\left(\frac{|h|^3+\varepsilon h^2+\varepsilon^2|h|}
{(h^2+\varepsilon^2)^{3/2}}\right).
$$

所有误差界都对 $s$ 一致。混合项关于 $h$ 是奇的，在对称窄带上积分为零。误差项的三个分式都一致有界（例如 $\varepsilon|h|$ 可由 $(h^2+\varepsilon^2)/2$ 控制），所以误差积分为 $O(\delta)$。最后偶项的横向核满足

$$
\int_{-\delta}^{\delta}\frac{\varepsilon^2\,dh}{(h^2+\varepsilon^2)^{3/2}}
=\frac{2\delta}{\sqrt{\delta^2+\varepsilon^2}}\longrightarrow 2 .
$$

乘上 $1/(4\pi)$，正得到 $\operatorname{Tw}$。先令 $\varepsilon\downarrow0$，再令 $\delta\downarrow0$，带外积分趋于全部 $\operatorname{Wr}$，而带内剩余误差消失。左边一直是同一个整数，自链接分解成立。$\square$

## 34.3　怎样和已有的框架整数对上

若 $U_\beta=\cos\beta\,U+\sin\beta\,(T\times U)$，沿一周角度提升的增量为 $2\pi k$，则直接求导得

$$
(T\times U_\beta)\cdot U_\beta'=(T\times U)\cdot U'+\beta'.
$$

所以替换框架使 $\operatorname{Tw}$ 加 $k$，$\operatorname{Wr}$ 完全不变，恰和第十四章的自链接整数变化一致。反过来，固定零自链接的 Seifert 框架时，(34.2) 只断言 $\operatorname{Tw}=-\operatorname{Wr}$，并不要求两项各自为零。

## 习题

[查看本章题解](SOLUTIONS.md#第三十四章)

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 对单位平面圆，取向内法向 $U$。分别算 $\operatorname{Wr}$、$\operatorname{Tw}$ 和 $\operatorname{Lk}$；将法向沿一周相对该框架转 $k$ 圈后，哪些值改变？

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 在推导 (34.2) 的窄带积分中，为什么 $\varepsilon h$ 项可以精确抵消？对 $\varepsilon^2$ 核直接求一个原函数。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 保持嵌入曲线和法向图形不变，同时沿相反方向读 $\gamma$ 和 $U$。$\operatorname{Tw}$、$\operatorname{Wr}$、$\operatorname{Lk}$ 是否改变？

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 对任意给定的框架 $U$，取光滑周期函数 $\beta(s)$（实值，不含整圈增量）。说明 $U_\beta$ 的局部扭转速度可以不同，但三项积分都不变。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 若某个框架的 $\operatorname{Tw}=3/4$、$\operatorname{Lk}=2$，求中心线的 $\operatorname{Wr}$；若在该框架上补转 $-2$ 圈，检查新框架的链接整数与公式是否相符。

</div>
