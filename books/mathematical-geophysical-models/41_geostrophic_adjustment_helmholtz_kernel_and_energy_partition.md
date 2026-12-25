# 第四十一章　静止释放的水面隆起，有多少能量留在旋转平衡里

在转动的水槽里放下一个比水槽宽度小得多的水面隆起，水会向两侧流动，同时遭遇旋转造成的侧偏。第 5 章处理了周期平面上一条正弦纹路的平衡投影。现在让水面沿一条无限长直线变化，可以容纳一个孤立的隆起。我们希望求出最终留在平衡部分里的高度形状与能量份额，而不只解释长波与短波的定性区别。

## 41.1　静止释放是一个可精确分解的初值问题

从 (5.1) 取与 $y$ 无关的情形，令 $f>0$、$H,g>0$，记 $c=\sqrt{gH}$ 与 $L_D=c/f$。未知量是沿横坐标 $x\in\mathbb R$ 的两分量速度 $(u,v)$ 和高度扰动 $\eta$：
$$
 u_t-fv=-g\eta_x,\qquad v_t+fu=0,\qquad
 \eta_t+Hu_x=0.
 \tag{41.1}
$$
能量按单位横向长度计算：
$$
 E=\frac12\int_{\mathbb R}\bigl(H(u^2+v^2)+g\eta^2\bigr)\,dx.
$$
先取光滑快速衰减的初值；后面通过 Fourier 变换将解定义扩展至任意实值平方可积初值。这里的 Fourier 约定为 $\widehat h(k)=\int_{\mathbb R}e^{-ikx}h(x)\,dx$，逆变换系数是 $(2\pi)^{-1}$。

设初始速度为零，高度为 $\eta_0=h$。记 $\omega(k)=\sqrt{f^2+c^2k^2}$。代入 (41.1) 并逐个波数求解，便有以下公式。

**命题 41.1（从静止出发的完整演化）。** 对 $h\in L^2(\mathbb R)$，
$$
 \begin{aligned}
 \widehat\eta(k,t)&=\frac{f^2+c^2k^2\cos(\omega t)}{\omega^2}\widehat h(k),\\
 \widehat u(k,t)&=-\frac{igk}{\omega}\sin(\omega t)\widehat h(k),\\
 \widehat v(k,t)&=\frac{ifgk}{\omega^2}(1-\cos(\omega t))\widehat h(k).
 \end{aligned}
 \tag{41.2}
$$
这些式子给出唯一的连续取值于能量空间 $L^2(\mathbb R;\mathbb R^3)$ 的分布解，能量守恒。平衡部分满足 $u_{\mathrm b}=0$、$v_{\mathrm b}=(g/f)\eta_{\mathrm b}'$，其中
$$
 (1-L_D^2\partial_x^2)\eta_{\mathrm b}=h.
 \tag{41.3}
$$

**证明。** 先对快速衰减的初值计算。从 (41.1) 第二、第三式得 $v_x-f\eta/H=-fh/H$，与时间无关。对连续方程再求一次时间导数并使用动量方程，得到
$$
 \eta_{tt}-c^2\eta_{xx}+f^2\eta=f^2h,\qquad
 \eta(0)=h,\quad\eta_t(0)=0.
$$
Fourier 变换把它变成一个受常力的简谐振子，解为 (41.2) 第一式；代入连续方程求 $u$，再积分 $v_t=-fu$ 得另两式。在 $k=0$ 处三式仍连续成立。检查初值后直接代回 (41.1) 即得完整解。平衡时 $u_{\mathrm b}=0$、$fv_{\mathrm b}=g\eta_{\mathrm b}'$；由位涡等式得到 (41.3)。

对一般平方可积初值，把 $(\sqrt H\widehat u,\sqrt H\widehat v,\sqrt g\widehat\eta)$ 视为向量，其 Fourier 常系数生成矩阵是斜 Hermite 矩阵
$$
 \begin{pmatrix}0&f&-ick\\-f&0&0\\-ick&0&0\end{pmatrix}.
$$
矩阵指数在每个 $k$ 都是酉矩阵，因而通过 Plancherel 定理给出强连续酉群，并把光滑解延拓到整个能量空间。唯一性也可在 Fourier 空间证明：先乘任意紧支撑光滑波数截断，此时生成矩阵有界，分布方程化为有界算子的常微分方程；再令截断趋于恒等。故任意连续能量空间解必等于上述酉群演化。证毕。

## 41.2　一个指数核为什么留下局部平衡

**定理 41.2（Helmholtz 核与能量份额）。** 令
$$
 K_D(x)=\frac{1}{2L_D}e^{-|x|/L_D}.
$$
平衡高度与速度为 $\eta_{\mathrm b}=K_D*h$、$v_{\mathrm b}=(g/f)(K_D*h)'$。若 $h\neq0$，平衡能量占初始总能量的比例为
$$
 R[h]=\frac{\int_{\mathbb R}h(K_D*h)\,dx}{\int_{\mathbb R}h^2\,dx}
 =\frac{\int_{\mathbb R}(1+L_D^2k^2)^{-1}|\widehat h(k)|^2\,dk}
 {\int_{\mathbb R}|\widehat h(k)|^2\,dk}.
 \tag{41.4}
$$
它严格介于 $0$ 与 $1$。其余能量 $E_{\mathrm w}=(1-R[h])E$ 留在非静止的波部分，并不会凭空消失。

**证明。** $K_D$ 在原点两侧满足齐次方程 $K_D-L_D^2K_D''=0$，且 $K_D'(0+)-K_D'(0-)=-1/L_D^2$。因此 $(1-L_D^2\partial_x^2)K_D=\delta_0$ 在分布意义下成立。另一方面 $\widehat K_D=(1+L_D^2k^2)^{-1}$，故卷积是 (41.3) 的唯一平方可积解，且 $\eta_{\mathrm b}\in H^2(\mathbb R)$。

以 $\eta_{\mathrm b}$ 乘 (41.3) 并积分，由弱导数分部积分得到
$$
 \int h\eta_{\mathrm b}=\int(\eta_{\mathrm b}^2+L_D^2|\eta_{\mathrm b}'|^2)=\frac{2}{g}E_{\mathrm b}.
$$
任意时刻的波部分等于总解减去平衡解，其位涡为零，即 $v_{\mathrm w}'=f\eta_{\mathrm w}/H$。故能量内积的交叉项为
$$
 \int(Hv_{\mathrm b}v_{\mathrm w}+g\eta_{\mathrm b}\eta_{\mathrm w})
 =\int\left(-\frac{Hg}{f}\eta_{\mathrm b}v_{\mathrm w}'
       +g\eta_{\mathrm b}\eta_{\mathrm w}\right)=0.
$$
这一步中 $v_{\mathrm w}\in H^1$ 由零位涡及能量有限得到。于是能量确实分成两部分，除以 $E=g\|h\|_2^2/2$ 并用 Plancherel 即得 (41.4)。对几乎所有波数，乘子严格在 $0$ 与 $1$ 之间；一个非零 $L^2$ 函数的 Fourier 能量不可能集中在单点 $k=0$，故不等式严格。证毕。

如果 $h\ge0$ 且 $h\in L^1$，那么 $\int\eta_{\mathrm b}=\int h$，因为 $\int K_D=1$。高度积分完整保留，却不意味着能量也完整保留：宽度变化和新增的横向速度共同决定能量。这区分了两个常被混用的守恒结论。

## 41.3　方形隆起：边缘平滑了多大范围

**例 41.3（有限宽度的孤立平台）。** 取 $h(x)=A\mathbf 1_{[-a/2,a/2]}(x)$，$a>0,A\neq0$。由指数核直接积分，
$$
 \eta_{\mathrm b}(x)=
 \begin{cases}
 A[1-e^{-a/(2L_D)}\cosh(x/L_D)],&|x|\le a/2,\\
 A\sinh(a/(2L_D))e^{-|x|/L_D},&|x|\ge a/2.
 \end{cases}
 \tag{41.5}
$$
两段高度和一阶导数在边缘接合，所以平衡横向速度也是连续的，尽管原来的高度平台在两端跳跃。原始阶跃初值合法，因为它属于能量空间，而并非要求它本身满足点态二阶方程。

将 (41.5) 在平台内积分，利用 (41.4) 得
$$
 R(a)=1-\frac{L_D}{a}(1-e^{-a/L_D}).
 \tag{41.6}
$$
这条曲线只依赖宽度和变形半径之比。当 $z=a/L_D$ 时，$R'(z)=[1-(1+z)e^{-z}]/z^2>0$，因为 $e^z>1+z$。所以平台越宽，作为平衡留存的比例越大。两端展开为
$$
 R(a)=\frac{a}{2L_D}-\frac{a^2}{6L_D^2}+O((a/L_D)^3)
 \quad(a/L_D\to0),
$$
以及
$$
 R(a)=1-\frac{L_D}{a}+O((L_D/a)e^{-a/L_D})
 \quad(a/L_D\to\infty).
$$
例如 $a=L_D$ 时仅有 $e^{-1}$ 的能量处于平衡。若给定高度幅度而令平台无限宽，总能量会发散；这里比较的是每个有限宽度的能量份额，并不是宣称无限宽的平台是有限能量解。

这是一维初值投影，不要求耗散。下一章将回答另一个问题：既然波在全空间内持有非零能量，为什么一位固定位置的观测者仍可能看见水面渐渐接近平衡？

## 习题

<div data-mb-exercise="ch41-ex01">

**41.1　导数跳跃怎样产生单位点源。** 证明 $(1-L_D^2\partial_x^2)K_D=\delta_0$，并用直接积分求出其 Fourier 变换。指出为什么它既适合解方程，又保持非负初值的高度积分。

</div>

<div data-mb-exercise="ch41-ex02">

**41.2　本身已经是指数形状的隆起。** 取 $h(x)=A e^{-|x|/L_D}$ 且 $A\ne0$，求 $\eta_{\mathrm b}$ 和 $R[h]$。核对 $\eta_{\mathrm b}(0)/h(0)$ 是否等于平衡能量份额。

</div>

<div data-mb-exercise="ch41-ex03">

**41.3　平台留存多少高度。** 对例 41.3，求平台中心的平衡高度与原高度之比，以及平台之外的平衡高度积分；取 $a=L_D$ 比较中心比例与能量比例。说明为何三者各自有不同含义。

</div>

<div data-mb-exercise="ch41-ex04">

**41.4　相反的隆起和凹陷。** 取两个互不重叠、宽均为 $a>0$ 的平台 $h_1=A\mathbf 1_{[0,a]}$、$h_2=A\mathbf 1_{[a+D,2a+D]}$，$D\ge0$，$A>0$。求 $R[h_1+h_2]$ 与 $R[h_1-h_2]$ 的差，解释间隔增大后的极限。

</div>

<div data-mb-exercise="ch41-ex05">

**41.5　非零高度也可以完全没有平衡。** 取任意非零实值光滑紧支撑函数 $w$。构造 $u_0=0,v_0=w$ 的零位涡初值高度，再证明此时全部能量都位于波部分。将其与具有同一高度而初始速度为零的情形比较。

</div>

[查看习题解答](SOLUTIONS.md#第四十一章)
