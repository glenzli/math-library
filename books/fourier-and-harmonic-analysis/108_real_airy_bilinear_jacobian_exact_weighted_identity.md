# 第一百零八章 实线 Airy 双线性频率映射与精确加权恒等式

自由 Airy 方程的一阶平滑及 Strichartz 估计控制单个波的时空大小。两个不同频率的波相乘时，还可利用它们传播速度的差得到更好的积分界。由于三次色散的群速度依赖频率平方，它不同于 Schrödinger 的一次速度差：频率远隔并不总意味着传播方向有效分离。本章通过二维频率映射严格计算双线性能量。

## 108.1 三次频率映射的两处分歧

沿用第104–107章实线酉 Fourier 规范，令
$$
U(t)f(x)=(2\pi)^{-1/2}\int e^{i(x\xi+t\xi^3)}\widehat f(\xi)d\xi.
$$
乘积由两频率 $(\xi,\eta)$ 决定，时空输出频率为
$$
\Phi(\xi,\eta)=(\zeta,\tau)=(\xi+\eta,\xi^3+\eta^3).
$$
Jacobian 的绝对值
$$
J(\xi,\eta)=|\det D\Phi|=3|\eta^2-\xi^2|
=3|\eta-\xi|\,|\xi+\eta|.
$$
因此 $\eta=\xi$（同频）和 $\eta=-\xi$（反射频率）均使速度差为零。若 $\zeta\ne0$，则恒等式
$$
\tau=\zeta^3-3\zeta\xi\eta,\qquad
\xi\eta=\frac{\zeta^3-\tau}{3\zeta}
$$
说明 $\xi,\eta$ 是给定和与积的二次方程的两根。换句话说，在
$$
\Omega_0=\{(\xi,\eta):\xi<\eta,\ \xi+\eta\ne0\}
$$
上 $\Phi$ 为一一映射，且处处非奇异。其逆由二次公式的判别式 $D=\zeta^2-4(\zeta^3-\tau)/(3\zeta)>0$ 给出一小一大的根，故在像的开区域内光滑。除去两条退化直线（二维零测集），任何实原像恰由有序点及其交换构成，这使换元后的相干叠加能够精确写出。

## 108.2 双线性导数权的无损恒等式

为消掉换元 Jacobian，定义双线性时空波
$$
\mathcal B(f,g)(t,x)=\frac1{2\pi}\iint e^{i(x(\xi+\eta)+t(\xi^3+\eta^3))}
J(\xi,\eta)^{1/2}\widehat f(\xi)\widehat g(\eta)d\xi d\eta
$$
先对光滑紧支撑的 Fourier 初值考虑。令 $F(\xi,\eta)=\widehat f(\xi)\widehat g(\eta)$。按 $\xi<\eta$、$\xi>\eta$ 把积分分为两份，交换后一份的坐标，得到对 $\Omega_0$ 的单重有序积分，其中因子为 $F(\xi,\eta)+F(\eta,\xi)$。再按 $\Phi$ 换元，注意二维酉逆 Fourier 变换常数恰为 $(2\pi)^{-1}$，因此 $\mathcal B$ 的时空 Fourier 密度在 $\Phi(\Omega_0)$ 内为
$$
J(\xi,\eta)^{-1/2}\big(F(\xi,\eta)+F(\eta,\xi)\big),
\qquad(\xi,\eta)=\Phi^{-1}(\zeta,\tau).
$$
在像外为零。为避免退化点处的除零顾虑，可先按 $J>\epsilon$ 截断，得到该密度，令 $\epsilon\downarrow0$ 后其平方积分由下式的有限积分控制，原振荡积分则由紧支撑上的支配收敛趋于未截断表达。因此 Plancherel 与换元合法给
$$
\begin{aligned}
\|\mathcal B(f,g)\|_{L^2_{t,x}}^2
&=\iint_{\Omega_0}|F(\xi,\eta)+F(\eta,\xi)|^2d\xi d\eta\\
&=\|f\|_2^2\|g\|_2^2+|\langle f,g\rangle|^2 .
\end{aligned}
$$
最后一式：被积函数在交换下对称，故有序域积分为全平面积分的一半；两个平方项合计 $2\|\widehat f\|_2^2\|\widehat g\|_2^2$，两个共轭交叉项合计 $2|\int\widehat f\overline{\widehat g}|^2$。由初值空间 Plancherel 得到原式。

于是
$$
\boxed{\|\mathcal B(f,g)\|_2^2=\|f\|_2^2\|g\|_2^2+|\langle f,g\rangle|^2\le2\|f\|_2^2\|g\|_2^2.}
$$
对 $L^2$ 初值这一定义可由稠密 Fourier 紧支撑初值及双线性有界性唯一延拓到 $L^2_{t,x}$，恒等式也由连续性保留。对于 $f=g\ne0$，不等式取等；当两初值 Fourier 支撑不交时，交叉项为零，常数降为一。由于我们把完整 $J=3|\xi^2-\eta^2|$ 的平方根内置于 $\mathcal B$，常数中没有多余的因子三；若改用 $|\xi^2-\eta^2|^{1/2}$，则范数平方的右端须除以三。

## 108.3 无权乘积和频率分离的确切条件

设 $E,F$ 是两个不交的频率支撑（忽略零测集），且在 $E\times F$ 上几乎处处 $J>0$。对普通无权乘积 $U(t)f\,U(t)g$（$\operatorname{supp}\widehat f\subset E,\operatorname{supp}\widehat g\subset F$），有序积分中两项不会在同一点同时非零。若进一步 $J\ge j_0>0$，相同的换元直接给
$$
\boxed{
\|U(t)f\,U(t)g\|_{L^2_{t,x}}^2
=\iint_{E\times F}\frac{|\widehat f(\xi)|^2|\widehat g(\eta)|^2}{J(\xi,\eta)}d\xi d\eta
\le j_0^{-1}\|f\|_2^2\|g\|_2^2 .
}
$$
先对频域有界且紧支撑的可测初值证明（此时频率积分绝对可积，光滑性不是换元所需条件），再用双线性界及初值稠密近似延拓；若初值仅 $L^2$，可通过同一频率支撑上的有界紧支撑逼近，并由时间固定时的 $L^2_x$ 连续性核对所得乘积是局部积分意义的原乘积。这个恒等式说明，速度差而非纯频率距离才是乘积改善的本质。

例如低频 $|\xi|\le N/2$、高频 $|\eta|\ge N$ 时，$J=3|\eta^2-\xi^2|\ge9N^2/4$，故
$$
\|U(t)f_{\rm low}U(t)g_{\rm high}\|_2\le\frac{2}{3N}\|f_{\rm low}\|_2\|g_{\rm high}\|_2 .
$$
如果两频段都是正频并分别落在 $[N,N+h]$、$[N+2h,N+3h]$（$0<h\le N$），则 $\eta-\xi\ge h$、$\eta+\xi\ge2N$，给 $J\ge6Nh$，即增益 $(6Nh)^{-1/2}$。此时同一个矩形上 $J\le3\cdot3h\cdot(2N+4h)\le54Nh$，所以对非零归一化初值，精确积分还给范数下界 $(54Nh)^{-1/2}$，这两个参数的幂次实际达到。

## 108.4 反射频率的退化与不可替代的指标

取 $N>0,0<h<N/4$，将初始频率分别限制为 $E=[N,N+h]$、$F=[-N+2h,-N+3h]$。两个支撑分离很远（$|\xi-\eta|\ge2N-3h$ 仍与 $N$ 同阶），然而 $\xi+\eta\in[2h,4h]$。所以 $J\le3(2N)4h=24Nh$，并且 $J\ge 3(2N-3h)2h>0$。归一化 $\|f\|_2=\|g\|_2=1$ 后，题中精确式给
$$
\|U(t)f\,U(t)g\|_2\ge(24Nh)^{-1/2}.
$$
固定 $N$ 而 $h\downarrow0$，乘积范数任意大。这排除了仅以 $|\xi-\eta|$ 的下界，甚至以“两个高频集合隔得很远”作为统一无权双线性改善的依据。它与物理图像一致：相位 $x\xi+t\xi^3$ 对频率的导数为 $x+3t\xi^2$，因此正负对称频率的群速度相同。恰当的分析应同时计入和频与差频，或者直接使用完整速度差权。

## 习题

<div data-mb-exercise="ch108-ex01">

计算 Airy 双频率映射的 Jacobian，证明去除同频与反射频率后的有序分支可用和积方程光滑逆转。

</div>
<div data-mb-exercise="ch108-ex02">

由有序分支换元证明加权双线性能量恒等式，仔细核对交叉配对及归一化常数。

</div>
<div data-mb-exercise="ch108-ex03">

对不交频段推导无权精确积分式及低高频 $2/(3N)$ 改善，说明两分支为何没有交叉项。

</div>
<div data-mb-exercise="ch108-ex04">

在两个宽度 $h$、相隔 $h$ 的同向高频段上证明乘积范数的双侧 $(Nh)^{-1/2}$ 数量级。

</div>
<div data-mb-exercise="ch108-ex05">

构造反射频率的相隔很远而速度差趋零的矩形，精算最低爆发的数量级，说明仅靠频率差间距的估计不能成立。

</div>

[本章习题解答](SOLUTIONS.md#第一百零八章)
