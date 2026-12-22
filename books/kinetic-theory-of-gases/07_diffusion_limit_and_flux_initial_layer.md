# 第七章　从双速输运到扩散：通量何时跟得上

第六章的粒子每一刻只会沿一条特征线走，短时间内信号能传的距离有限。若把换向加快，同时拉长观察时间，记录下来的密度却会越来越像热方程的解。这里并不把有限速度的粒子改成会瞬移的粒子，而是比较两个尺度上的数学描述。要知道比较误差多大，光说“通量很快平衡”不够：还得检查最初的通量离这个平衡有多远。

## 7.1 改变尺度以后，真正的通量也变了

固定周期线 $\mathbb T_L=\mathbb R/L\mathbb Z$。取 $v,\nu>0$ 固定，$\varepsilon>0$ 表示小尺度比，考虑
$$
\partial_t f_\pm^\varepsilon\pm\frac v\varepsilon\partial_x f_\pm^\varepsilon
=\frac{\nu}{2\varepsilon^2}(f_{\mp}^\varepsilon-f_\pm^\varepsilon). \tag{7.1}
$$
该式可从第六章的方程以速度尺度放大 $\varepsilon^{-1}$、时间尺度放大 $\varepsilon^{-2}$ 得到，练习 7.1 会核对变量换算。我们始终直接在固定的宏观周期线上求解 (7.1)，而不假定一个给定的微观环在缩放后周长不变。对每个固定 $\varepsilon$，第六章的特征积分法给光滑解，并保持非负初值的非负性。

记
$$
\rho^\varepsilon=f_+^\varepsilon+f_-^\varepsilon,\qquad
J^\varepsilon=\frac{v}{\varepsilon}(f_+^\varepsilon-f_-^\varepsilon),\qquad
D=\frac{v^2}{\nu}.
$$
$J^\varepsilon$ 是宏观方程中的质量通量。加、减 (7.1) 得
$$
\partial_t\rho^\varepsilon+\partial_xJ^\varepsilon=0,\qquad
\varepsilon^2\partial_tJ^\varepsilon+\nu J^\varepsilon=-v^2\partial_x\rho^\varepsilon. \tag{7.2}
$$
若暂时省去第二式的 $\varepsilon^2\partial_tJ^\varepsilon$，就会写出 $J^\varepsilon\approx-D\partial_x\rho^\varepsilon$。于是候选极限 $\rho$ 满足 $\partial_t\rho=D\partial_x^2\rho$，相应候选通量为 $J^0=-D\partial_x\rho$。由于第二式的最高时间导数系数趋零，单凭这一步形式代入，还不能保证通量在初始瞬间也接近 $J^0$。关于更一般的速度跳跃输运扩散极限，可参阅 [Othmer 与 Hillen 的论文](https://epubs.siam.org/doi/10.1137/S0036139999358167)；这里完全求解并估计的是这组双速周期方程。

## 7.2 能量估计指出初值要付多少代价

以下所有空间范数均取在 $\mathbb T_L$ 上，时间积分上下限写明。设 $\rho^\varepsilon(0)=\rho_0$ 是固定光滑周期函数，$\rho(0)=\rho_0$。可用 Fourier 级数构造光滑热解：每个模式的系数乘 $e^{-Dk^2t}$，光滑初值的快速衰减保证能逐项验证方程。定义误差
$$
r=\rho^\varepsilon-\rho,\qquad q=J^\varepsilon-J^0,\qquad
\mathcal E(t)=\frac12\left(v^2\|r(t)\|_2^2+\varepsilon^2\|q(t)\|_2^2\right).
$$

**定理 7.1（密度与通量的定量比较）。** 对任意 $T\ge0$，上述光滑解满足
$$
\mathcal E(T)+\frac\nu2\int_0^T\|q(t)\|_2^2\,dt
\le
\frac{\varepsilon^2}{2}\|q(0)\|_2^2
+\frac{\varepsilon^4 D^3}{4\nu}\left(\|\rho_0''\|_2^2-\|\partial_x^2\rho(T)\|_2^2\right). \tag{7.3}
$$
特别地，若初始宏观通量与热方程通量完全匹配，即 $J^\varepsilon(0)=J^0(0)$，密度的 $L^\infty_tL^2_x$ 误差和通量的 $L^2_{t,x}$ 误差都为 $O(\varepsilon^2)$。若初始通量误差仅一致有界，同两种误差仍为 $O(\varepsilon)$。

**证明。** 将热方程和 (7.2) 相减，得
$$
\partial_t r+\partial_x q=0,\qquad
\varepsilon^2\partial_t q+\nu q+v^2\partial_x r=-\varepsilon^2\partial_t J^0.
$$
分别乘 $v^2r$ 和 $q$ 后积分。两个交叉项的和是 $v^2\int\partial_x(rq)=0$，于是
$$
\mathcal E'(t)+\nu\|q(t)\|_2^2
=-\varepsilon^2\int q\,\partial_tJ^0\,dx
\le\frac\nu2\|q(t)\|_2^2+\frac{\varepsilon^4}{2\nu}\|\partial_tJ^0(t)\|_2^2.
$$
初始 $r(0)=0$，所以只需估计强迫项的时间积分。令 $w=\partial_x^2\rho$，则 $w_t=Dw_{xx}$，且 $\partial_tJ^0=-D^2w_x$。乘热方程以 $w$ 并作周期分部积分，给
$$
\int_0^T\|\partial_tJ^0(t)\|_2^2\,dt
=\frac{D^3}{2}\bigl(\|\rho_0''\|_2^2-\|w(T)\|_2^2\bigr).
$$
代回给 (7.3)。对任意时刻取统一上界并开方即可得密度的两种速率；再用左端不含权重的通量时间积分，得到通量的同阶速率。这没有断言任意时刻的通量误差都同样小，因为 $\mathcal E(T)$ 中的瞬时通量带有 $\varepsilon^2$ 权重。证毕。

## 7.3 慢根留下，快根移到初始层

对固定非零波数 $k$，(7.2) 的密度模式满足 $\varepsilon^2 d''+\nu d'+v^2k^2d=0$。当 $\varepsilon$ 充分小时，靠近零的根为
$$
\lambda_{\mathrm{slow}}
=\frac{-2v^2k^2}{\nu+\sqrt{\nu^2-4\varepsilon^2v^2k^2}}
\longrightarrow -D k^2,
$$
另一个根由根和为 $-\nu/\varepsilon^2$ 得到，因而离零越来越远。比如 $v=1,\nu=2,k=1,\varepsilon=1/2$，慢根为 $-4+2\sqrt3$，约 $-0.536$，已接近热方程的 $-1/2$；快根为 $-4-2\sqrt3$。这是固定模式的解释，不把对 $k$ 的定点极限当成所有频率的统一估计；(7.3) 才是给定平滑初值时整条密度曲线的比较。第六章的传播速度在当前宏观坐标中是 $v/\varepsilon$，它本身随尺度变化而趋于无穷，因此有限速微观输运与热方程近似并不矛盾。

如果固定左右群初始的不平衡而不让它随 $\varepsilon$ 缩小，$J^\varepsilon(0)$ 可能有 $1/\varepsilon$ 量级。此时 (7.3) 不再给出趋零的通量误差。练习 7.5 给出一个最简单的初始层，说明即便密度已经与极限完全一致，通量仍可能在靠近初始时刻的一小段时间里保留明显的平方积分。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 在实线上从第六章的函数 $f_\pm(s,X)$ 出发，令 $f_\pm^\varepsilon(t,x)=f_\pm(t/\varepsilon^2,x/\varepsilon)$。推导 (7.1) 和 (7.2)，再消去通量得到缩放电报方程。若原函数以 $L_0$ 为周期，换元后以多长为周期？

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 若 $\rho_0$ 光滑且 $\rho_0\ge m>0$，如何选择 $f^\varepsilon_{\pm,0}$ 使总密度为 $\rho_0$ 且 $J^\varepsilon(0)=-D\rho_0'$？给出保证非负的 $\varepsilon$ 范围，并说明初始梯度恒零时的情况。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 固定 $k\ne0$，若 $0<4\varepsilon^2v^2k^2<\nu^2$，证明
$$
0\le -\lambda_{\mathrm{slow}}-Dk^2
\le \frac{4\varepsilon^2v^4k^4}{\nu^3}.
$$
这是否给任意 $k$ 的统一 $O(\varepsilon^2)$ 常数？

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 令 $\rho_0(x)=\rho_*+A\cos(kx)$，$k=2\pi n/L>0$，并使初始通量匹配。算出 $\int_0^T\|\partial_tJ^0(t)\|_2^2\,dt$，把结果代入能量估计，写出 $\|\rho^\varepsilon(T)-\rho(T)\|_2$ 的上界。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 空间齐次初值取 $f_{+,0}^\varepsilon=(\rho_*+\alpha)/2$、$f_{-,0}^\varepsilon=(\rho_*-\alpha)/2$，其中 $0<|\alpha|\le\rho_*$ 与 $\varepsilon$ 无关。写出密度、热极限及 $J^\varepsilon$。对固定 $T>0$ 求 $\int_0^T\|J^\varepsilon(t)\|_2^2\,dt$ 的极限，并说明任意固定 $t_0>0$ 以后通量的行为。

</div>
