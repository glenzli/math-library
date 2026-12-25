# 第一百一十六章 幂色散的双线性速度差与全频加权恒等式

前几章建立幂色散的单函数 Strichartz 估计。两个波包的相互作用还取决于群速度差：速度分离越明显，时空中叠加的传播部分越容易积分。这里统一处理任意 $\beta>1$ 的奇、偶幂相位，证明精确的速度差加权双线性估计，并指出偶相位共频与奇相位反射频率的不同退化方式。

## 116.1 双频到时空频率的映射

沿用酉 Fourier 变换，设

$$
\phi(\xi)=|\xi|^\beta\quad\text{或}\quad
\phi(\xi)=\operatorname{sgn}(\xi)|\xi|^\beta,\qquad\beta>1.
$$

定义 $U(t)f$ 为乘子 $e^{it\phi(\xi)}$ 对应的自由传播。给定频率权 $m(\xi,\eta)$，定义双线性传播

$$
\mathcal B_m(f,g)(t,x)=\frac1{2\pi}\iint
e^{i(x(\xi+\eta)+t(\phi(\xi)+\phi(\eta)))}m(\xi,\eta)\widehat f(\xi)\widehat g(\eta)\,d\xi d\eta .
$$

首先在 Fourier 支撑紧而光滑的测试函数上定义，$m=1$ 时恰为乘积 $U(t)f(x)U(t)g(x)$。

令映射

$$
\mathcal T(\xi,\eta)=(S,\tau)=(\xi+\eta,\phi(\xi)+\phi(\eta)),
\quad J(\xi,\eta)=|\phi'(\xi)-\phi'(\eta)|.
$$

其 Jacobian 行列式绝对值恰为 $J$。固定 $S$ 后，写 $\eta=S-\xi$，第二坐标函数 $G_S(\xi)=\phi(\xi)+\phi(S-\xi)$ 的导数为 $\phi'(\xi)-\phi'(S-\xi)$，它决定了纤维上逆映射的个数和退化。

对于偶相位，$\phi'(\xi)=\beta\operatorname{sgn}(\xi)|\xi|^{\beta-1}$ 严格增，所以 $G_S'$ 在 $\xi<S/2$ 上负、$\xi>S/2$ 上正。对于奇相位，$\phi'(\xi)=\beta|\xi|^{\beta-1}$，其差的符号取决于

$$
|\xi|^2-|S-\xi|^2=S(2\xi-S).
$$

只要 $S\ne0$，它也在两半区上具有确定非零符号。奇相位在 $S=0$ 的整个纤维退化（$\eta=-\xi$），但该纤维在二维频率空间中为零测集。因此在去掉 $J=0$ 的区域（偶相位仅 $\xi=\eta$，奇相位为 $\xi=\eta$ 或 $\xi=-\eta$），映射在两块 $\xi<\eta$、$\xi>\eta$ 上分别单射，且总重数至多二。

## 116.2 精确单分支与全频加权双线性界

**定理。** 若 $\widehat f(\xi)\widehat g(\eta)$ 的支撑除零测集外位于单个分支（$\xi<\eta$ 或 $\xi>\eta$，奇相位去掉反射线），则

$$
\|\mathcal B_m(f,g)\|_{L^2_{t,x}}^2
=\iint\frac{|m(\xi,\eta)|^2}{J(\xi,\eta)}
|\widehat f(\xi)|^2|\widehat g(\eta)|^2d\xi d\eta ,
$$

其中两侧允许同为无穷；对于无界权需先在截断支撑上定义。特别选 $m=J^{1/2}$ 时，单分支上右侧恰等于 $\|f\|_2^2\|g\|_2^2$。对任意 $f,g\in L^2$，全频加权双线性传播延拓为

$$
\|\mathcal B_{J^{1/2}}(f,g)\|_{L^2_{t,x}}
\le\sqrt2\,\|f\|_2\|g\|_2.
$$

**证明。** 首先将支撑限制在远离 $J=0$ 的紧集上。单分支的变换公式给时空 Fourier 变换的密度为 $m\widehat f\widehat g/J$，在相应映射像上，外部为零。由于时空二维采用酉规范，双积分前的 $1/(2\pi)$ 恰为逆变换常数，没有额外 $2\pi$ 因子。由 Plancherel 和换元即得等式。

对一般紧支撑测试函数及在其支撑上有界的权，分布 Fourier 变换是双频密度的推出测度。因为 $J=0$ 的原空间集合为零测集，逐分支换元给上述几乎处处密度；由 Plancherel，该分布属于 $L^2$ 当且仅当密度平方可积。这证明单分支的扩展式。对于 $m=J^{1/2}$，将整个频域分为两个分支，密度是两支密度之和；由 $|a+b|^2\le2|a|^2+2|b|^2$，

$$
\|\mathcal B_{J^{1/2}}(f,g)\|_2^2
\le2\iint |\widehat f(\xi)|^2|\widehat g(\eta)|^2d\xi d\eta.
$$

稠密性及双线性范数估计给全部 $L^2$ 上的唯一延拓。若 $f=g$ 且非零光滑紧频支撑，交换 $\xi,\eta$ 使两支密度相同，因为 $J$ 对称；两支贡献再次相加，产生等号 $\|\mathcal B_{J^{1/2}}(f,f)\|_2^2=2\|f\|_2^4$。故全频因子 $\sqrt2$ 是锐的。

## 116.3 高低频与窄区间分离

设 $N\ge8M>0$，$\widehat f$ 支撑于正频率 $[N,2N]$，$\widehat g$ 支撑于 $[M,2M]$，两者位于单个顺序分支。此时无论奇、偶相位均在正半轴同为 $\xi^\beta$，有

$$
c_\beta N^{\beta-1}\le J(\xi,\eta)\le C_\beta N^{\beta-1}.
$$

因此精确恒等式给出两侧同阶估计

$$
\|U(t)f\,U(t)g\|_{L^2_{t,x}}\asymp_\beta
N^{-(\beta-1)/2}\|f\|_2\|g\|_2 .
$$

这里双侧成立是因为乘积变换单射且速度差同时具有上下界；不是一般仅有上界的双线性估计。对于正负高低频带同样可按速度差和单分支判断。

再设两正频区间均位于 $[N,2N]$，且对于任何一对支撑点，频率差满足 $\Delta\le|\xi-\eta|\le C_0\Delta$，区间相互分离。由中值定理，

$$
J=\beta(\beta-1)\theta^{\beta-2}|\xi-\eta|\asymp_{\beta,C_0}N^{\beta-2}\Delta
$$

其中 $\theta$ 位于两频率之间，所有频率与 $N$ 同阶。故

$$
\|U(t)f\,U(t)g\|_{L^2_{t,x}}
\asymp_{\beta,C_0}N^{(2-\beta)/2}\Delta^{-1/2}\|f\|_2\|g\|_2.
$$

频率差相同但位于不同高频尺度时，曲率 $N^{\beta-2}$ 的变化会改变双线性增益。

## 116.4 退化和对数发散

不能把前节的无权估计推广到相交速度区间。对于偶相位，取同一个非负光滑 Fourier 截断 $\widehat f=\widehat g$，在正频率某一固定小区间内有严格正下界，且该区间远离零。$J$ 在其中与 $|\xi-\eta|$ 同阶。双分支密度为非负，因第2节的密度公式，在任一分支上便有平方积分下界 $c\iint |\xi-\eta|^{-1}d\xi d\eta=+\infty$（在一个具有正面积的区间对上积分）。故无权波乘积不属于全时空 $L^2$。

对奇相位，取 $\widehat f$ 支撑正频小区间、$\widehat g$ 支撑其关于原点的反射区间，且在某对反射小区间均严格为正。整个支撑处满足 $\xi>\eta$，但速度差

$$
J=\beta\big||\xi|^{\beta-1}-|\eta|^{\beta-1}\big|\asymp_\beta|\xi+\eta|
$$

（这里尺度固定且远离零）。相应双积分 $\iint|\xi+\eta|^{-1}d\xi d\eta$ 发散，故反射频率的共速度是独立退化，即使两个频率区间完全不相交也仍没有无权全时空 $L^2$ 估计。加权 $J^{1/2}$ 将这些奇性在 Plancherel 恒等式中精确消去。

## 习题

<div data-mb-exercise="ch116-ex01">

分别求奇、偶幂相位的退化集合，证明去掉退化线后时空频率映射的每个顺序分支单射。

</div>

<div data-mb-exercise="ch116-ex02">

在高低正频支撑分离情形，详细求出速度差的上下界，并解释为何得到双侧估计而非单纯上界。

</div>

<div data-mb-exercise="ch116-ex03">

设 $\beta=3/2$，两个正频窄区间位于 $[N,2N]$，频差与 $\Delta$ 同阶。写出双线性传播的精确阶，说明高频曲率减弱对界的影响。

</div>

<div data-mb-exercise="ch116-ex04">

对奇相位反射频带，借助区间平均及 Fubini 明确证明 $\iint|\xi+\eta|^{-1}d\xi d\eta$ 发散，并解释正负频率间隔大为何没有帮助。

</div>

<div data-mb-exercise="ch116-ex05">

证明全频加权双线性估计在 $f=g$ 时达到因子 $\sqrt2$，包括两支 Fourier 密度相等的理由。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十六章)
