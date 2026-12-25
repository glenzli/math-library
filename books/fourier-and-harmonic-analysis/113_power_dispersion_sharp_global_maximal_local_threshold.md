# 第一百一十三章 一般幂色散的全时间极大估计及锐局部阈值

前几章对三次 Airy 相位建立了 $1/4$ 阶导数的全时间空间极大估计。这个阶数究竟源于相位三次，还是源于一维高频包的驻相几何？本章将论证推广至任意固定幂次 $\beta>1$ 的一维幂色散，并说明为何纯平移的线性相位是退化例外。改变相位幂次会改变时间尺度，但在非退化高频驻相处，极大函数的空间损失仍须由相应频率包构造检验。

## 113.1 幂色散相位与统一振荡核

固定 $\beta>1$，考虑两类实相位
$$
\phi_\beta(\xi)=|\xi|^\beta\quad\text{或}\quad
\phi_\beta(\xi)=\operatorname{sgn}(\xi)|\xi|^\beta
$$
（在零点取零）。它们分别包含一维二次 Schrödinger 与三次 Airy。定义自由传播
$$
U_\beta(t) f(x)=\frac1{\sqrt{2\pi}}\int e^{i(x\xi+t\phi_\beta(\xi))}\widehat f(\xi)d\xi
$$
先在 Schwartz 初值上。由于 Fourier 乘子模为一，亦定义全 $L^2$ 的强连续酉群。为线性化逐点时间选择，需要对任意实 $a\ne0,b$ 及 $0<\epsilon<M$ 证明
$$
\boxed{\left|\int_{\epsilon<|\xi|<M}
e^{i(a\xi+b\phi_\beta(\xi))}|\xi|^{-1/2}d\xi\right|
\le C_\beta|a|^{-1/2}.}
$$
换元 $\eta=|a|\xi$，因相位的正尺度齐次性，因子变为 $|a|^{-1/2}$，相位为 $\sigma\eta+\gamma\phi_\beta(\eta)$，$\sigma=\operatorname{sgn}a=\pm1,\ \gamma=b/|a|^\beta$。在负轴置 $\eta=-y$，根据相位奇偶性得到相同的正轴问题，只有符号改变。故仅需估计正轴相位 $\Phi(\eta)=\sigma\eta+\gamma\eta^\beta$。小于一的正轴区间由权绝对积分 $\int_0^1\eta^{-1/2}d\eta=2$ 控制。

将其余正轴分解为 $[R,2R]$、$R=2^j,\ j\ge0$，端点截断可以选择这些区间的任意子区间。记 $v=|\gamma|R^{\beta-1}$。导数为
$$
\Phi'=\sigma+\beta\gamma\eta^{\beta-1},\qquad
\Phi''=\beta(\beta-1)\gamma\eta^{\beta-2}.
$$
权 $\eta^{-1/2}$ 的上确界与总变差之和至多 $2 R^{-1/2}$。

若 $v\le v_0=(2\beta 2^{\beta-1})^{-1}$，则 $|\beta\gamma\eta^{\beta-1}|\le1/2$，从而 $|\Phi'|\ge1/2$；若 $v\ge v_1=2/\beta$，则 $|\Phi'|\ge\beta v-1\ge\beta v/2$。导数单调（$\gamma=0$ 时为常数），用第110章的一阶振荡界和带权分部积分，二者均给该区间积分 $\le C_\beta R^{-1/2}$，可直接求几何级数。

在中间区间 $v_0<v<v_1$，每个二进步会把 $v$ 乘 $2^{\beta-1}>1$，所以至多 $1+\lceil\log(v_1/v_0)/((\beta-1)\log2)\rceil$ 个这样的区间。又
$$
|\Phi''(\eta)|\ge\beta(\beta-1)\min(1,2^{\beta-2})\,v_0/R.
$$
二阶振荡界为 $C_\beta R^{1/2}$，乘权后为 $C_\beta$。有限个中间区间的和与低频及几何尾共同证明所需一致核估计。这个证明不要求 $\beta$ 为整数；只在正半轴远离零处用导数，因而零处的高阶非光滑性不是障碍。常数可以依赖 $\beta$，尤其不能从该论证取到对 $\beta\downarrow1$ 一致的常数。

## 113.2 TT* 极大估计及尺度锐性

对任意可测时间选择 $t(x)$，定义截断算子
$$
Th(x)=\frac1{\sqrt{2\pi}}\int_{\epsilon<|\xi|<M}
e^{i(x\xi+t(x)\phi_\beta(\xi))}|\xi|^{-1/4}h(\xi)d\xi.
$$
直接求伴随并合成得 $TT^*$ 核为 $(2\pi)^{-1}$ 乘第1节的积分，其参数 $a=x-y,\ b=t(x)-t(y)$。因此对紧支撑试验函数 $g$，
$$
|TT^*g(x)|\le C_\beta\int |x-y|^{-1/2}|g(y)|dy .
$$
由第110章已经完整证明的分数积分 $L^{4/3}\to L^4$ 界与对偶，
$$
\|T^*g\|_2^2\le C_\beta\|g\|_{4/3}^2,\qquad
\|Th\|_4\le C_\beta\|h\|_2 .
$$
两个常数均不依赖于时间选择与频率截断。令 $h=|\xi|^{1/4}\widehat f(\xi)$，在任意有限时间集合选可测的最大模指标；让截断消失（Schwartz 频谱可积）再逐步遍历所有有理时间，Fatou 和单调收敛给
$$
\boxed{\left\|\sup_{t\in\mathbb R}|U_\beta(t)f|\right\|_{L^4_x}
\le C_\beta\|f\|_{\dot H^{1/4}}.}
$$
时间连续性使有理时间上确界等于所有实时间。齐次放缩 $f_N(x)=N^{1/2}f(Nx)$ 给 $U_\beta(t)f_N(x)=N^{1/2}U_\beta(N^\beta t)f(Nx)$，全时间极大范数乘 $N^{1/4}$，而 $\dot H^s$ 范数乘 $N^s$。若要求全时间全空间统一的齐次界，取固定频谱远离零的非零 $f$，让 $N$ 分别趋于无穷与零，仍推出唯一可能的 $s=1/4$。

## 113.3 固定空间窗口中的驻点波包

取与第111章相同的非负频谱波包
$$
\widehat f_N(\xi)=W^{-1/2}\psi((\xi-N)/W),\quad W=c_\beta\sqrt N,\quad N\ge1,
$$
其中非零 $\psi\in C_c^\infty((0,1))$、$\|\psi\|_2=1$，而 $0<c_\beta\le1$ 稍后固定。支撑位于正轴 $[N,N+W]\subset[N,2N]$，故两类相位在其上均为 $\xi^\beta$，且 $\|f_N\|_2=1,\ \|f_N\|_{H^s}\asymp_s N^s$。

在 $x\in[-2,-1]$ 选择正时间
$$
t_N(x)=-\frac{x}{\beta N^{\beta-1}} .
$$
因为 $\beta>1$，它一致趋零，并且 $x+t_N\phi_\beta'(N)=0$。设 $\xi=N+u$，$0\le u\le W$，Taylor 公式给
$$
x(N+u)+t_N(N+u)^\beta
=xN+t_N N^\beta+t_N\mathcal R_N(u),\qquad
|\mathcal R_N(u)|\le C_\beta N^{\beta-2}u^2 .
$$
后一界来自二阶导数在 $[N,2N]$ 上的最大值。故余相位模至多 $(2C_\beta/\beta)u^2/N\le(2C_\beta/\beta)c_\beta^2$。固定 $c_\beta>0$ 足够小使其 $\le1/4$。将常数相位乘去，非负频谱的一次积分实部至少
$$
|U_\beta(t_N(x))f_N(x)|
\ge\frac{\cos(1/4)}{\sqrt{2\pi}}\int\widehat f_N(\xi)d\xi
=\frac{\cos(1/4)}{\sqrt{2\pi}}\sqrt{c_\beta}N^{1/4}\int_0^1\psi(r)dr .
$$
所以任何固定小正时间窗口内，对所有充分大的 $N$，其极大函数在该单位空间区间都至少为常数乘 $N^{1/4}$。当 $s<1/4$，以 $N^{-s}$ 归一化初值便得 $H^s$ 有界、区间内极大函数一致趋无穷的反例。对 $1\le p\le4$，第2节的强 $L^4$ 界又由有限区间 Hölder 导出相应临界 $L^p$ 上界，故 $s=1/4$ 是这类局部统一极大估计的精确阈值。不同色散幂次的驻点时间为 $N^{1-\beta}$，但驻点二阶余相位均为 $u^2/N$ 量级，所以带宽 $\sqrt N$ 与导数阈值恰保持相同。

## 113.4 逐点临界及线性相位退化

在 $H^{1/4}$ 中取误差可求和的 Schwartz 近似 $f_j$。第2节给 $\sum_j\|\sup_t|U_\beta(t)(f_{j+1}-f_j)|\|_4<\infty$，从而在几乎所有空间点，差分传播函数的全时间上确界之和有限。与第111章一样，传播轨道的 Schwartz 近似对时间一致趋于连续代表；固定时间由 $L^2$ 酉性识别其代表，零时刻是 $f$，所以有几乎处处的初值收敛。

另一方面，对 $0\le s<1/4$，第3节提供了上一章 Baire 机制所需的有界波包；这些波包的 Fourier 频谱紧支撑光滑，使得时间传播连续、有理时间取上确界不减放大量。传播与空间平移交换，故可移到任意长度不超过一的空间区间。每个固定时间 $U_\beta(t):H^s\to L^2$ 连续。因此第112章的闭集、内部为空和有理区间密度论证全部适用：存在 $H^s$ 中稠密剩余的初值，对于几乎所有空间点，其传播沿趋零正有理时间的绝对值上极限为无穷。这严格给出临界阶数的真实几乎处处收敛边界，而不是从极大估计失败直接猜测发散。

若 $\beta=1$，相位 $|\xi|$ 在正频率上为 $\xi$，奇相位在全轴为 $\xi$；无论何者，对仅有正频率支撑的非零 Schwartz 初值有 $U_1(t)f(x)=f(x+t)$。于是 $\sup_{t\in\mathbb R}|U_1(t)f(x)|=\|f\|_\infty>0$ 与 $x$ 无关，其全局 $L_x^4$ 范数无穷。故没有任何有限齐次 Sobolev 右端的同类全时间全空间估计。这不是前述证明中的技术退化，而是纯平移没有驻点曲率引起的真实障碍。本章的全时间结论因此恰恰依赖 $\beta>1$ 的非零幂次曲率。

## 习题

<div data-mb-exercise="ch113-ex01">

证明一般幂色散的统一带权振荡核界，核对三个 dyadic 阈值区域及中间尺度数量依赖。

</div>
<div data-mb-exercise="ch113-ex02">

利用该一致核界和分数积分证明全时间 $L_x^4$ 极大估计，并推导全局齐次导数阶的唯一可能值。

</div>
<div data-mb-exercise="ch113-ex03">

构造一般幂色散的驻点波包，证明带宽、时间范围及局部极大估计的临界阶数。

</div>
<div data-mb-exercise="ch113-ex04">

证明一般幂色散在 $H^{1/4}$ 的几乎处处初值恢复，并核对上一章 Baire 发散机制在较低非负阶时的适用条件。

</div>
<div data-mb-exercise="ch113-ex05">

在线性相位 $\beta=1$ 下，构造正频率支撑的 Schwartz 初值排除所有此类全时间全空间极大估计；说明非零曲率的重要性。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十三章)
