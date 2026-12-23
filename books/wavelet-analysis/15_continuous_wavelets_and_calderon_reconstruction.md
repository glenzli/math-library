# 第十五章　当平移和尺度都连续时，小波怎样把信号合回去

前几章的小波每隔一格才移动，并只用一套二进尺度。一旦把窗口放到任意位置、把尺度也任意放大，同一个细节常被许多窗口同时看见。此时系数不能再按一组正交基直接相加；若某频率被反复计算过多次，合成时就会变得过强。关键是选择尺度的积分权，使每个非零频率从所有尺度收到同一份总量。本章将这个份额直接算出来，并说明复小波为什么可能只看见正频率。

## 15.1 平移参数可以单独作 Fourier 变换

在 $\mathbb R$ 上取 Fourier 约定 $\widehat f(\xi)=\int f(t)e^{-2\pi i t\xi}\,dt$，对一般 $L^2$ 函数用 Plancherel 意义延拓。取非零分析小波 $\psi\in L^1\cap L^2$，可为复值。对 $a>0,b\in\mathbb R$，定义
$$
\psi_{a,b}(t)=a^{-1/2}\psi((t-b)/a),\qquad
W_\psi f(a,b)=\langle f,\psi_{a,b}\rangle
=\int f(t)\overline{\psi_{a,b}(t)}\,dt .
$$
内积在第一项线性。归一化 $a^{-1/2}$ 使所有模板的 $L^2$ 范数等于 $\|\psi\|_2$。参数依赖在 $L^2$ 中连续：先对光滑紧支撑模板验证，再用这些模板的稠密性和变换的等距性逼近，所以系数在参数上可测。

**引理 15.1（固定尺度的频域读数）。** 将 $W_\psi f(a,b)$ 对平移变量 $b$ 作 Fourier 变换，有
$$
\mathcal F_b(W_\psi f(a,\cdot))(\xi)
=\sqrt a\,\widehat f(\xi)\,\overline{\widehat\psi(a\xi)}
\tag{15.1}
$$
作为 $L^2(db)$ 等式。

**证明。** 固定 $a$，令 $\psi_a(t)=a^{-1/2}\psi(t/a)$、$\widetilde\psi_a(t)=\overline{\psi_a(-t)}$，则系数是卷积 $f*\widetilde\psi_a$。若 $f$ 先取光滑紧支撑函数，可用 Fubini 展开 Fourier 卷积公式；再由换元 $\widehat{\psi_a}(\xi)=\sqrt a\,\widehat\psi(a\xi)$，得结论。因为 $\psi_a\in L^1$，卷积对 $L^2$ 有界，乘子同样有界，且逐点的系数误差也不超过 $\|f-f_{\rm approx}\|_2\|\psi\|_2$。用 $L^2$ 逼近便把等式推广到任意 $f\in L^2$。

## 15.2 每个频率恰收到哪一份尺度权重

在位移尺度平面上用 $db\,da/a^2$。定义两个容许常数
$$
C_\pm(\psi)=\int_0^\infty|\widehat\psi(\pm r)|^2\,\frac{dr}{r},
$$
允许取无穷。记 $f_+,f_-$ 是 Fourier 支撑分别投影到 $\xi>0,\xi<0$ 的两部分。$\xi=0$ 的一个点在 $L^2$ 中没有单独的贡献。

**定理 15.2（连续小波能量恒等式）。** 有
$$
\int_0^\infty\int_{\mathbb R}|W_\psi f(a,b)|^2\,db\,\frac{da}{a^2}
=C_+(\psi)\|f_+\|_2^2+C_-(\psi)\|f_-\|_2^2 .
\tag{15.2}
$$
一侧频带为空时，其贡献定义为零，即便相应容许常数为无穷。

**证明。** 由式（15.1）与 Plancherel，先对 $b$ 积分得 $\int a|\widehat f(\xi)|^2|\widehat\psi(a\xi)|^2\,d\xi$。再对 $a$ 以 $da/a^2$ 加权，用 Tonelli 交换非负积分。对每个 $\xi\ne0$，换元 $r=a|\xi|$，$da/a$ 变为 $dr/r$，故留下与频率大小无关、只取决于符号的 $C_\pm$。按正负频带分别积分即得。

若 $\psi$ 实值，$\widehat\psi(-r)=\overline{\widehat\psi(r)}$，两个常数相等，记为 $C_\psi$。当 $0<C_\psi<\infty$ 时，$C_\psi^{-1/2}W_\psi$ 是 $L^2$ 向连续系数空间的等距嵌入。这不意味着所有平方可积的二维系数图都来自某个信号，也不意味着模板之间正交。

**命题 15.3（均值与容许性）。** 任一容许常数若有限，则 $\int\psi=0$。反之，若 $\int\psi=0$ 且 $\int |t\psi(t)|\,dt<\infty$，则两个容许常数都有限。

**证明。** 由 $\psi\in L^1$，$\widehat\psi$ 在零频连续，$\widehat\psi(0)=\int\psi$。若这个值非零，正负两侧的模长都在原点附近有统一正下界，$dr/r$ 积分发散。若均值为零，则
$$
|\widehat\psi(\xi)|
=\left|\int\psi(t)(e^{-2\pi i t\xi}-1)\,dt\right|
\le 2\pi|\xi|\int|t\psi(t)|\,dt .
$$
所以在 $0<r<1$ 的积分可收敛。在 $r\ge1$，$1/r\le1$，由 $\widehat\psi\in L^2$ 就已足够。若 $\psi$ 实且非零，有限的共同容许常数必为正，否则 $\widehat\psi$ 在零点以外几乎处处为零，与 Plancherel 矛盾。

## 15.3 先在尺度带上合成，再放开两端

对 $0<l<u<\infty$，定义尺度带合成算子 $T_{l,u}$，弱意义由下式规定：
$$
\langle T_{l,u}f,h\rangle
=\int_l^u\int_{\mathbb R}
W_\psi f(a,b)\overline{W_\psi h(a,b)}\,db\,\frac{da}{a^2}.
\tag{15.3}
$$
它表示先分析，再将带内所有系数按相同模板叠加，不需先假设每个 $t$ 上的积分逐点绝对收敛。

**定理 15.4（Calderón 重构与半谱缺失）。** 若 $C_\pm$ 都有限，则当 $l\downarrow0,u\uparrow\infty$，有
$$
T_{l,u}f\longrightarrow C_+ f_+ + C_- f_-\qquad\text{在 }L^2\text{ 中}.
\tag{15.4}
$$
实容许小波只需将极限除以 $C_\psi$ 就可重构 $f$；若两个常数不同但均正，则分别在正负谱分量除以各自的常数。若 $C_-=0<C_+$，变换无法看见任意非零的负频信号，但能恢复正频部分；对实信号，仍可由 $f=f_++\overline{f_+}$ 恢复全信号。

**证明。** 由式（15.1）与 Plancherel，式（15.3）对应有界乘子
$$
m_{l,u}(\xi)=\int_l^u|\widehat\psi(a\xi)|^2\,\frac{da}{a}.
$$
有限尺度带上可用 $\|\psi\|_1^2\ln(u/l)$ 一致控制乘子，亦可用 Cauchy–Schwarz 使双线性积分绝对收敛。因此弱定义确实给一个 $L^2$ 算子。对 $\xi\ne0$，换元后 $m_{l,u}(\xi)$ 趋向相应的 $C_\pm$，且一直被 $\max(C_+,C_-)$ 控制。对乘着 $\widehat f$ 的差应用平方可积支配收敛，再用 Plancherel 即得式（15.4）。若 $C_-=0$，由式（15.2），任一负频信号的系数图都为零；正频信号则可由合成极限恢复。若 $f$ 实值，Fourier 的 Hermitian 对称给 $f_-=\overline{f_+}$，故实信号的两半并不是独立未知量。

尺度从小到大铺开后，同一频率的总权重恰好固定；只留有限尺度带时，权重 $m_{l,u}$ 仍依赖频率。这也说明为什么“很多尺度都看了一遍”并不自动等于精确重构。

## 习题

[本章习题解答](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 令 $\psi(t)=\frac{d}{dt}e^{-\pi t^2}$。利用高斯的 Fourier 变换求其容许常数，给出该小波的合成归一化因子。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 令 $\widehat\psi(\xi)=\xi e^{-\pi\xi^2}\mathbf1_{\{\xi>0\}}$。证明其逆变换在 $L^1\cap L^2$，求 $C_+,C_-$，判断能否重构任意复信号和任意实信号。提示：在正半轴作两次分部积分，注意零点的边界项。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 对练习 15.1 的小波，求有限尺度带 $T_{l,u}$ 的显式 Fourier 乘子，并将它解释成两个高斯平滑器之差。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 设 $g(t)=s^{-1/2}f((t-t_0)/s)$，$s>0$。由定义求 $W_\psi g(a,b)$ 与 $W_\psi f$ 的对应关系，核对积分测度 $db\,da/a^2$ 在这次参数换元下不变。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 记练习 15.2 的小波为 $\psi_+$，取 $\psi=\psi_++2\overline{\psi_+}$。求两个容许常数和能量公式。这一变换是否为紧框架？如何从合成极限恢复任意复信号？

</div>
