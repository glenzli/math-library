# 第九十六章 自由 Schrödinger 的 Gaussian 传播核与色散估计

第94章通过抛物面卷积证明一维、二维的两个锐时空不等式。为了系统处理更多维数和不同空间、时间指数，我们先把自由 Schrödinger 演化本身写成显式传播核。该核是 Gaussian 积分在复参数中的边界值，绝对振幅随时间衰减，但其算子又在平方积分空间完全保持能量。把这两个端点放在一起即可得色散估计，并为下一章的算子复合方法准备基本输入。

## 96.1 Fourier 乘子与酉传播

取 $d\ge1$，采用单位化 Fourier 变换
$$
\mathcal F_{\rm un}f(\xi)=(2\pi)^{-d/2}\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx,
$$
并以相反指数定义逆变换。对任意 $t\in\mathbb R$，定义
$$
U(t)f=\mathcal F_{\rm un}^{-1}\big(e^{it|\xi|^2}\mathcal F_{\rm un} f\big).
$$
由乘子模为一和 Plancherel，$U(t)$ 在 $L^2$ 上为等距算子。因为 $e^{it|\xi|^2}e^{is|\xi|^2}=e^{i(t+s)|\xi|^2}$，有 $U(t)U(s)=U(t+s)$，$U(-t)=U(t)^{-1}=U(t)^*$，并且 $U(0)=I$。强连续性可直接通过
$$
\|U(t)f-f\|_2^2
=\int|e^{it|\xi|^2}-1|^2|\mathcal F_{\rm un}f(\xi)|^2d\xi\to0
$$
（支配收敛）证明。对 Schwartz 初值逐项 Fourier 微分，得到 $i\partial_tU(t)f=\Delta U(t)f$；这一时间符号约定与第94章一致。采用 $e^{-it|\xi|^2}$ 的另一约定仅反转时间，不影响后面的范数界。

## 96.2 复 Gaussian 公式与正则化

对 $\operatorname{Re}a>0$，定义
$$
K_a(x)=(2\pi)^{-d}\int_{\mathbb R^d}e^{-a|\xi|^2+ix\cdot\xi}\,d\xi .
$$
由实正参数 Gaussian 积分的 Fourier 公式（第6、7章）及参数的全纯延拓，
$$
K_a(x)=(4\pi a)^{-d/2}\exp\left(-\frac{|x|^2}{4a}\right)
$$
其中幂使用右半平面上的对数分支，在 $a>0$ 为正实值。严格地，两边都是右半平面全纯函数：左侧在参数紧集上由 $e^{-c|\xi|^2}$ 及其乘幂支配，可微分穿过积分；右侧由对数分支全纯。实正轴的公式因此由恒等定理推广。此外这是普通 Lebesgue 积分，而在 $a$ 纯虚时不能直接使用相同的绝对收敛论证。

对 $\epsilon>0$ 令 $a=\epsilon-it$，并定义
$$
U_\epsilon(t)f=\mathcal F_{\rm un}^{-1}\big(e^{-(\epsilon-it)|\xi|^2}\mathcal F_{\rm un}f\big).
$$
对于 Schwartz $f$，Gaussian 乘子可积，Fubini 给出 $U_\epsilon(t)f=K_{\epsilon-it}*f$。这里 $(2\pi)^{-d}$ 的核归一化已包含两次单位化 Fourier 系数，所以卷积外不再乘额外常量。

## 96.3 色散核的真实边界值

固定 $t\ne0$、令 $\epsilon\downarrow0$。对 Schwartz $f$，其 Fourier 变换可积，乘子绝对值不超过一，故 $U_\epsilon(t)f(x)\to U(t)f(x)$ 对每个 $x$ 成立。另一方面
$$
|K_{\epsilon-it}(x)|=(4\pi|\epsilon-it|)^{-d/2}
\exp\left(-\frac{\epsilon |x|^2}{4(\epsilon^2+t^2)}\right)
\le (4\pi|t|)^{-d/2}.
$$
因此与 $f\in L^1$ 作卷积后，也可用支配收敛取极限。复幂取上述分支，得
$$
\boxed{
U(t)f(x)=K_t*f(x),\qquad K_t(x)=(4\pi(-it))^{-d/2}e^{-i|x|^2/(4t)}
}
$$
及
$$
\|U(t)f\|_\infty\le(4\pi|t|)^{-d/2}\|f\|_1.
$$
这是 $L^1\to L^\infty$ 色散界。核不是绝对可积函数，但对于 $L^1$ 输入，卷积积分绝对收敛（核有界），因此该界定义了 $U(t)$ 在 $L^1$ 上的有界延拓。对 $f\in L^1\cap L^2$，Schwartz 函数可同时在 $L^1,L^2$ 中逼近（先截断再平滑）；卷积的 $L^\infty$ 收敛与原酉传播的 $L^2$ 收敛给出同一个几乎处处函数，故两个端点算子相容。

这个 $L^1\to L^\infty$ 的算子范数恰等于右侧系数。事实上设 $\psi_\delta$ 是支撑在半径 $\delta$ 内、非负且积分为 $1$ 的光滑函数，取 $f_\delta(y)=e^{i|y|^2/(4t)}\psi_\delta(y)$。则 $\|f_\delta\|_1=1$，并且在 $x=0$ 时卷积的相位相消，$U(t)f_\delta(0)=(4\pi(-it))^{-d/2}$。卷积连续（由核连续、支配收敛），故相应本质上确界至少达到该模。这说明不依赖输入额外信息时，$t$ 的衰减幂和常数均无法改进。

## 96.4 中间指数的色散估计

由 $L^1\to L^\infty$ 色散及 $L^2\to L^2$ 酉估计，对固定 $t\ne0$ 使用 Riesz–Thorin 裂带插值（第16章所用的同一复插值定理）。设 $2\le r\le\infty$、$r'$ 为共轭指数，即 $1/r+1/r'=1$，则
$$
\frac1r=\frac\vartheta2,\qquad
\frac1{r'}=1-\frac\vartheta2,\qquad \vartheta=\frac2r ,
$$
从而两端算子范数的几何平均给出
$$
\boxed{
\|U(t)f\|_r\le (4\pi |t|)^{-d(1/2-1/r)}\|f\|_{r'}.
}
$$
也可直接验证本情形的裂带论证。对有限测度支撑的简单测试函数 $f,g$，归一化 $\|f\|_{r'}=\|g\|_{r'}=1$，令 $f_z=\operatorname{sgn}(f)|f|^{r'(1-z/2)}$、$g_z$ 同样构造（零点为零，并用双线性配对）。由于简单函数只含有限个非零取值，$\int U(t)f_z\,g_z$ 是闭带内有界、内部全纯的函数。两侧边界分别由 $L^1$ 与 $L^2$ 归一化和已知算子界控制为 $M_0,M_1$；当 $z=\vartheta$ 时指数正好为 $1$。第16章三线引理于是给配对界 $M_0^{1-\vartheta}M_1^\vartheta$，取 $g$ 对偶上确界即得所述插值。

本节只声称这个插值得到的常数；除端点 $r=2,\infty$ 外，没有证明实际锐算子范数等于该常数。对中间 $r$，可先对 Schwartz 输入插值，再由稠密性定义 $L^{r'}$ 到 $L^r$ 的有界延拓；在与 $L^2$ 交集的定义仍相容。若时间 $t=0$，除了 $r=2$ 的酉估计，不应把式子当成有限色散界。

此估计看起来只依赖 $t$ 而没有频带约束；这是粒子随时间相位振荡导致空间分散的现象。对固定非零 $t$，酉性又说明平方能量没有消失，因而 $L^\infty$ 变小与 $L^2$ 保持不变可同时成立。

## 96.5 尺度必要性与空间色散的区别

取初值 $f_\lambda(x)=\lambda^{d/2}f(\lambda x)$，$\lambda>0$。Fourier 换元得到 $\mathcal F_{\rm un}f_\lambda(\xi)=\lambda^{-d/2}\mathcal F_{\rm un}f(\xi/\lambda)$，所以
$$
U(t)f_\lambda(x)=\lambda^{d/2}(U(\lambda^2t)f)(\lambda x).
$$
对混合时空范数（先空间 $L^r$，再时间 $L^q$），
$$
\|U(\cdot)f_\lambda\|_{L^q_tL^r_x}
=\lambda^{d/2-d/r-2/q}\|U(\cdot)f\|_{L^q_tL^r_x}.
$$
若希望全时间、全空间的混合范数由初值的 $L^2$ 范数统一控制，非零指数会与 $\|f_\lambda\|_2=\|f\|_2$ 矛盾；必要条件是
$$
\frac2q+\frac dr=\frac d2.
$$
当 $r=2$，这迫使 $q=\infty$，正是已知酉估计。若 $q=r=2(d+2)/d$，得到第94章的对角时空指数。需要强调，必要尺度关系并不自动给出充分的时空界：单独的色散估计只控制每个非零时间的 $L^{r'}$ 输入，不能直接用于只有 $L^2$ 控制的初值。下一章将通过 $TT^*$ 将色散估计变成真正的混合时空估计。

## 习题

<div data-mb-exercise="ch96-ex01">

由 Fourier 乘子证明酉群性质、强连续性及 Schwartz 初值的自由 Schrödinger 方程。

</div>
<div data-mb-exercise="ch96-ex02">

证明复参数 Gaussian 公式的解析推广，严格核对卷积核的 Fourier 归一化。

</div>
<div data-mb-exercise="ch96-ex03">

用 $\epsilon\downarrow0$ 正则化得到真实色散核与 $L^1\to L^\infty$ 上界，并构造取等输入说明算子范数常数最佳。

</div>
<div data-mb-exercise="ch96-ex04">

写出 Riesz–Thorin 的端点指数和插值参数，推导一般 $L^{r'}\to L^r$ 色散界。

</div>
<div data-mb-exercise="ch96-ex05">

由初值尺度换元推导混合时空估计的必要指数条件，并解释它为何不能独立证明时空有界性。

</div>

[本章习题解答](SOLUTIONS.md#第九十六章)
