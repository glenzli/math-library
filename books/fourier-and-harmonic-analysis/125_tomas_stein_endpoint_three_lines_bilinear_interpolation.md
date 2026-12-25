# 第一百二十五章 Tomas–Stein 端点限制：从两条竖线到双线性三线插值

第124章已构造解析乘子分布族 $M_z$，并在 $\operatorname{Re}z=-(d+1)/2$ 上得到 Fourier 核的一致有界性。本章补上另一条竖线的平方可积算子界，再用标量 Hadamard 三线定理证明球面的完整 Tomas–Stein 端点。与第122章的二进证明不同，这里并不要求端点处分块范数可绝对求和。

## 125.1 两条竖线的算子界

沿用非单位 Fourier 归一化

$$
\widehat f(\xi)=\int e^{-ix\cdot\xi}f(x)dx,\qquad
K_z(x)=\langle M_z,e^{ix\cdot\xi}\rangle .
$$

对紧支撑可积函数定义 $T_z f=K_z*f$。因为 $K_z$ 的每个固定紧集内都光滑有界，卷积在每点有限。第124章给左竖线

$$
\|T_{-(d+1)/2+i\tau}\|_{L^1\to L^\infty}\le C_d e^{C_d(1+|\tau|)}
$$

成立，事实上利用核的全空间上确界可延拓到所有 $L^1$ 输入。

在另一条竖线 $z=i\tau$，分布 $M_z$ 由普通球内函数表示

$$
M_{i\tau}(\xi)=\frac{\mathbf1_{|\xi|<1}(1-|\xi|^2)^{i\tau}}{\Gamma(1+i\tau)}
$$

（球面零 Lebesgue 测度，不必定义其点值）。它支撑紧且有界，故 $K_z$ 是对该函数的正号 Fourier 积分。对于 Schwartz 输入，由 Fourier 卷积和反演的常数，$T_z$ 的 Fourier 乘子为 $(2\pi)^d M_z$。Plancherel 给

$$
\|T_{i\tau}\|_{L^2\to L^2}\le(2\pi)^d|\Gamma(1+i\tau)|^{-1}
\le C_d e^{C_d(1+|\tau|)}.
$$

在紧支撑的 $L^1\cap L^2$ 输入上，此延拓与核的普通卷积一致：可以用其 Fourier 变换乘紧支撑有界乘子后的可积 Fourier 反演（Cauchy–Schwarz 或 $L^1$ 输入的 Fourier 有界性），并用 Fubini 交换球内积分与紧支撑输入积分。

## 125.2 解析插值的双线性测试

置 $B=(d+1)/2>1$，令参数 $\zeta$ 遍历闭带 $0\le\operatorname{Re}\zeta\le1$，设置 $z=-B\zeta$。欲达到 $z=-1$，应取

$$
\theta=B^{-1}=\frac2{d+1},\qquad
\frac1p=\frac{1-\theta}2+\theta=\frac{d+3}{2(d+1)},\qquad
p=\frac{2(d+1)}{d+3}.
$$

取非零紧支撑简单函数 $f,g$（复杂值允许），并归一化 $\|f\|_p=\|g\|_p=1$。在非零值上定义

$$
f_\zeta=\operatorname{sgn}(f)|f|^{p(1+\zeta)/2},\qquad
g_\zeta=\operatorname{sgn}(g)|g|^{p(1+\zeta)/2},
$$

其中 $\operatorname{sgn}(f)=f/|f|$；零集合上的值指定为零，非零幂采用实数 $\log|f|$ 定义。简单函数的每个非零系数依赖 $\zeta$ 全纯，且 $f_\theta=f,g_\theta=g$。在 $\operatorname{Re}\zeta=0$ 时，$\|f_\zeta\|_2=\|g_\zeta\|_2=1$；在 $\operatorname{Re}\zeta=1$ 时，$\|f_\zeta\|_1=\|g_\zeta\|_1=1$。这由模长只取决于 $\operatorname{Re}\zeta$ 和 $p$ 次积分归一化得到。

考虑不取共轭的双线性配对

$$
H(\zeta)=\iint K_{-B\zeta}(x-y)f_\zeta(y)g_\zeta(x)\,dy\,dx.
$$

刻意使用双线性而非半双线性形式，是为了避免 $g_\zeta$ 的共轭破坏复参数全纯性。最终的范数对偶性仍可用任意复 $g$ 的双线性积分上确界表示。

由于两个测试的支撑紧，$x-y$ 落在固定紧集。第124章的分布表示采用足够多次 $D_z=\partial^k D_{z+k}$，在此参数带内可取固定 $k>B$。对紧集中的 $x-y$，配对积分的各空间导数有统一界，参数局部紧集内又有可积支配。因此 $H$ 在开带解析、在闭带连续。更具体地，固定有限个非零简单函数系数，可将积分展开成有限项，每项对紧支撑域积分一个局部统一解析的核，从而由积分形式的全纯性判据直接得到结论。

## 125.3 虚参数增长与三线定理

为了适用有界形式的 Hadamard 三线定理，需要排除带内部的无控增长。本章使用标准 Gamma 的竖线 Stirling 估计作为已有输入：当 $\operatorname{Re}w$ 在固定正的紧区间内，$|\Gamma(w)|^{-1}$ 至多 $C e^{C|\operatorname{Im}w|}(1+|\operatorname{Im}w|)^C$。这只是通常复 Gamma 渐近公式在竖线上的特例。

第124章构造 $M_z$ 时，在边界附近用固定 $k$ 将分布 $D_z$ 写成 $\partial^k D_{z+k}$。选 $k>B$（可再加一），$z+k+1$ 留在实部为正的有界区间，积分里 $u^{\operatorname{Re}(z+k)}$ 在零端一致可积，虚幂模长一。在 $x-y$ 紧集上，测试振幅的固定 $k$ 阶导数一致有界。故这部分 $K_z$ 在整条带内的增长由上述 Gamma 估计控制为 $C_{f,g}e^{C(1+|\operatorname{Im}z|)}$。球内远边界部分同样，因为 $(1-|\xi|^2)$ 留有正下界，且可对 $1/\Gamma(z+1)$ 使用 Gamma 递推移到正实部区间，只额外产生固定次数的多项式因子。于是 $H$ 在带内也有这种指数增长（简单函数的系数模长在带内一致有界）。

在 $\zeta=i\tau$ 线上，由第1节 $L^2$ 界和归一化，

$$
|H(i\tau)|\le C_d e^{C_d(1+|\tau|)}.
$$

在 $\zeta=1+i\tau$ 线上，由 $L^1\to L^\infty$ 界及另一归一化，同样 $|H(1+i\tau)|\le C_d e^{C_d(1+|\tau|)}$。其中 $z$ 的虚部是 $-B\tau$，常数吸收 $B$。

现在令 $\widetilde H(\zeta)=e^{\zeta^2}H(\zeta)$。由于 $|e^{\zeta^2}|=e^{(\operatorname{Re}\zeta)^2-(\operatorname{Im}\zeta)^2}$，负二次项控制任何上述线性指数增长，所以 $\widetilde H$ 在闭带有界。更重要的是两条边界上的上界只依赖 $d$，不依赖测试函数：增长常数来自两条算子界，范数已归一化。

**解析输入。** Hadamard 三线定理指出，若一个有界全纯带函数在两边界的模最大值分别不超过 $A_0,A_1$，则实内点 $\theta$ 的模至多 $A_0^{1-\theta}A_1^\theta$。应用得

$$
|H(\theta)|=e^{-\theta^2}|\widetilde H(\theta)|\le C_d.
$$

解除 $f,g$ 的归一化，利用 $-B\theta=-1$，便证明

$$
\boxed{
\left|\iint K_{-1}(x-y)f(y)g(x)\,dy\,dx\right|
\le C_d\|f\|_{p}\|g\|_{p},
\qquad p=\frac{2(d+1)}{d+3}.
}
$$

这就是端点处所需的双线性卷积界。整个插值只用了标准标量三线定理及已证明的两条竖线界，并未把 $T_z$ 靠定义本身就宣称具有端点算子有界性。

## 125.4 得到球面限制与延拓的端点

由第124章 $M_{-1}=\sigma/2$，所以 $2K_{-1}$ 正是第122章中 $K(x)=\int e^{ix\cdot\omega}d\sigma(\omega)$。当 $f,g$ 均为紧支撑简单函数，上一节给 $K$ 的对应双线性界。要对 Schwartz 函数 $f$ 使用二次型，先用紧支撑简单函数在 $L^p$ 及 $L^1$ 中同时逼近 $f$；这可由空间截断、值截断与简单函数逼近取得。由于 $K$ 全空间有界，双线性积分在 $L^1$ 逼近下连续；右侧范数也收敛。因此取 $g=\overline f$ 传递得到

$$
\left|\int_{\mathbb R^d}(K*f)\overline f\,dx\right|
\le C_d\|f\|_p^2.
$$

由第122章的限制二次型，左侧等于 $\|\widehat f|_{S^{d-1}}\|_{L^2(\sigma)}^2$。取平方根，

$$
\boxed{\|\widehat f\|_{L^2(S^{d-1})}\le C_d\|f\|_{L^{2(d+1)/(d+3)}(\mathbb R^d)}.}
$$

对偶性给

$$
\boxed{\left\|\int_{S^{d-1}}e^{ix\cdot\omega}g(\omega)d\sigma(\omega)\right\|_{L^{2(d+1)/(d-1)}(\mathbb R^d)}
\le C_d\|g\|_{L^2(S^{d-1})}.}
$$

限制算子可由稠密性延拓到整个相应 $L^p$；对偶延拓与原球面积分一致（$g\in L^2(\sigma)\subset L^1(\sigma)$，可对 Schwartz 测试使用 Fubini 识别）。对于更大的输出指数 $q$，可用上述端点和有限球面测度直接给的 $L^\infty$ 界插值：

$$
\|Eg\|_q\le \|Eg\|_{q_0}^{q_0/q}\|Eg\|_\infty^{1-q_0/q},
\qquad q_0=\frac{2(d+1)}{d-1},\quad q\ge q_0.
$$

由第122章的 Knapp 相干球冠，任何统一 $L^2(\sigma)\to L^q$ 延拓界都必须有 $q\ge q_0$（有限 $q$ 情形），故本章证明的范围在这个输入指数下完整，包含了恰好临界的端点。这里确定的是指数而非最佳数值常数。

## 125.5 两种证明所利用的信息

二进空间分块证明中，核振荡衰减与局部乘子范数之间的插值在端点恰无负幂可求和；本章则把球面测度作为某个解析族的特殊参数，另外两条竖线分别有无条件的普通乘子界与全频核界。插值在整体算子上完成，不对端点处分块误差作绝对求和。因采用解析族的显式横截面，这个证明特别适合球面；对于一般曲面，需要另外建立对应族的核界，不能自动套用球面端点。

## 习题

<div data-mb-exercise="ch125-ex01">

证明 $z=i\tau$ 线上 $L^2$ 算子范数界，并核对非单位 Fourier 变换产生的常数。

</div>

<div data-mb-exercise="ch125-ex02">

计算插值参数 $\theta$、临界输入指数 $p$，证明解析测试 $f_\zeta,g_\zeta$ 在两条带边界的归一化性质。

</div>

<div data-mb-exercise="ch125-ex03">

验证 $H(\zeta)$ 的解析性和带内增长控制，用指数阻尼和三线定理取得双线性端点界，解释为什么必须正确处理共轭。

</div>

<div data-mb-exercise="ch125-ex04">

从双线性卷积界推导端点球面限制与延拓，说明怎样传递到一般输入。

</div>

<div data-mb-exercise="ch125-ex05">

对 $d=2,3,4$ 写出端点输出指数，并由端点及 $L^\infty$ 界推出所有较高指数，同时说明小球冠为何排除更低指数。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十五章)
