# 第一百零五章　反射热核的镜像法、余弦谱与 Markov 半群

前两章已经从 JKO 最小化得到区间扩散的弱积分方程，并在抽象的演化变分不等式类别中建立唯一性。现在将势能取为零，可以通过显式热核深入理解这一运动：区间两端的反射由周期镜像而非简单的截断高斯实现，概率质量不流出边界。本章构造严格正的反射热核，推导其余弦谱、半群关系和初始测度连续性，也说明为什么这给出了任意概率初值下弱方程的完整解。

## 105.1 周期 Gaussian 及其镜像

本章固定 $I=[0,1]$，势能 $V=0$，参考概率为 Lebesgue 测度 $dx$。令实轴热核
$$
G_t(z)=\frac1{\sqrt{4\pi t}}e^{-z^2/(4t)},\qquad t>0.
$$
它非负、积分一并满足 $\partial_tG_t=\partial_{zz}G_t$。将它按周期二求和：
$$
p_t(z)=\sum_{k\in\mathbb Z}G_t(z+2k).
$$
对 $t$ 在任意正下界和有限上界之间、$z$ 在紧区间中，该级数以及对 $z,t$ 有限阶的任意导数均一致绝对收敛：求导产生多项式因子及有限次 $t^{-1}$，尾部由常数乘 $|k|^M e^{-c k^2}$ 控制。故 $p_t$ 光滑、偶、二周期，满足热方程，并在任一长度二的完整周期积分一（逐项非负换元可还原实轴积分）。

区间的反射热核定义为
$$
\boxed{K_t(x,y)=p_t(x-y)+p_t(x+y),\qquad x,y\in[0,1].}
$$
镜像的第二项来自将初值关于零点作偶延伸、再以二为周期复制。由于 $p_t$ 偶，$K_t(x,y)=K_t(y,x)$。对 $x$ 的导数为 $p_t'(x-y)+p_t'(x+y)$，在 $x=0$ 因奇性相消；在 $x=1$ 因二周期与奇性有 $p_t'(1+y)=p_t'(y-1)=-p_t'(1-y)$，也相消。因此
$$
\partial_xK_t(0,y)=\partial_xK_t(1,y)=0,\qquad
\partial_t K_t=\partial_{xx}K_t .
$$
同理由对称性，$y$ 的两端导数也为零。核严格正，甚至对固定正 $t$，$K_t(x,y)\ge G_t(x-y)\ge e^{-1/(4t)}/\sqrt{4\pi t}>0$。

质量保持可直接计算：
$$
\int_0^1 K_t(x,y)dx=\int_{-y}^{1-y}p_t(z)dz+\int_y^{1+y}p_t(z)dz .
$$
第一段用偶性反射成 $[y-1,y]$，与第二段合成 $[y-1,y+1]$ 的完整周期，故积分一。对称性也给对每个 $x$ 的 $y$ 积分一。这样核的行列都保持常数，反射不产生或消耗质量。

## 105.2 余弦 Fourier 展开与半群

周期二 Fourier 系数的规范为 $\widehat p_t(n)=\tfrac12\int_{-1}^1 p_t(z)e^{-in\pi z}dz$。逐项换元并用 Gaussian Fourier 积分，
$$
\widehat p_t(n)=\frac12\int_{\mathbb R}G_t(z)e^{-in\pi z}dz
=\frac12e^{-n^2\pi^2t}.
$$
这些系数绝对可和，Fourier 级数一致收敛，其和与光滑 $p_t$ 具有同一 Fourier 系数，故相等。由三角恒等式，镜像核写成
$$
\boxed{K_t(x,y)=1+2\sum_{n=1}^\infty e^{-n^2\pi^2t}
\cos(n\pi x)\cos(n\pi y).}
$$
在 $t$ 有正下界时该级数及任意有限阶时间、空间导数也一致绝对收敛。这是同一个核的两种互补表示：镜像级数直接显示正性，而谱级数使长期衰减和半群乘法透明。

记 $e_0(x)=1,\ e_n(x)=\sqrt2\cos(n\pi x)$（$n\ge1$），它们为 $L^2(0,1)$ 的正交归一基：正交性直接积分；完备性可由二周期偶延伸后 Fourier 基完备性得到。于是 $K_t=\sum_{n\ge0}e^{-n^2\pi^2t}e_n(x)e_n(y)$。两核绝对一致收敛允许逐项积分，并借正交性得到
$$
\int_0^1 K_t(x,z)K_s(z,y)dz=K_{t+s}(x,y),\qquad s,t>0.
$$
所以 $P_t$ 作用于有界测试 $\psi$ 的公式 $P_t\psi(y)=\int_0^1K_t(x,y)\psi(x)dx$ 定义正、保常数的 Markov 半群；同样可以对概率测度作用，令 $\mu_t(dx)=\rho_t(x)dx$，
$$
\rho_t(x)=\int_{[0,1]}K_t(x,y)d\mu_0(y).
$$
核的严格正性、守恒性保证 $\rho_t>0,\int\rho_t=1$，且对所有 $t>0$ 光滑并满足 $\partial_t\rho_t=\partial_{xx}\rho_t$ 和两端 Neumann 条件。初值 $\mu_0$ 完全可以含原子，并不必须先具有密度。

## 105.3 初始测度的连续性

若 $\psi\in C([0,1])$，将它偶延伸为 $\psi_e$ 于 $[-1,1]$，之后按周期二延拓。所得函数在实轴连续且一致连续，两端拼接的值相同。由镜像核定义，
$$
P_t\psi(y)=\int_{-1}^1 p_t(y-z)\psi_e(z)dz
=\int_{\mathbb R}G_t(w)\psi_e(y-w)dw.
$$
后一式来自周期求和的逐段换元。对于任意 $\epsilon>0$，由 $\psi_e$ 一致连续选 $\delta>0$ 使 $|w|<\delta$ 时 $|\psi_e(y-w)-\psi_e(y)|<\epsilon$ 对所有 $y$ 成立。所以
$$
\|P_t\psi-\psi\|_\infty
\le\epsilon+2\|\psi\|_\infty\int_{|w|\ge\delta}G_t(w)dw .
$$
末项在 $t\downarrow0$ 时趋零（取 $w=\sqrt t\,v$ 后观察 Gaussian 尾部）。于是 $P_t\psi\to\psi$ 一致。对任意初始概率由 Fubini 得 $\int\psi\,d\mu_t=\int P_t\psi\,d\mu_0\to\int\psi\,d\mu_0$，即弱收敛；区间紧，等价于 $W_2$ 收敛。结合正时刻的核连续性可知这定义的概率曲线在所有非负时刻均 $W_2$ 连续。

## 105.4 弱式唯一性及与 JKO 的一致性

对 $\psi\in C^2([0,1])$、$\psi'(0)=\psi'(1)=0$，在正时刻分部积分，并利用 $\partial_x\rho_t$ 及 $\psi'$ 两端都为零，得到
$$
\frac{d}{dt}\int\psi\rho_t dx
=\int\psi\,\partial_{xx}\rho_t dx=\int\psi''\rho_t dx.
$$
积分于 $[s,t]$（$s>0$）；当 $s=0$ 时，由弱初值收敛及 $\psi''$ 有界，可令 $s\downarrow0$ 传到端点。因此所得曲线满足第104章在 $V=0$ 时的弱积分方程。反过来，任意概率曲线满足此式与同一初始测度时，取 $\psi(x)=\cos(n\pi x)$ 得
$$
a_n(t)=\int\cos(n\pi x)d\mu_t(x)
=e^{-n^2\pi^2t}a_n(0) .
$$
因为弱式令 $a_n$ 绝对连续且导数为 $-n^2\pi^2 a_n$，线性方程解唯一。这些余弦矩决定任意 $[0,1]$ 概率：$x\mapsto\cos(\pi x)$ 是区间同胚，所有 $\cos(n\pi x)$ 是该变量的 Chebyshev 多项式 $T_n$，后者依次数构成多项式基；Weierstrass 逼近定理说明同一多项式矩决定所有连续函数积分并最终决定测度。

因此反射热核给出任意概率初值的唯一弱解，在有限熵初值的情况下，前两章构造的 JKO 极限满足相同弱式，故必等于热核曲线。此辨识还说明 JKO 方法在 $V=0$ 时的正时间密度具有上述光滑性与严格正性，而不是在变分最小化步骤预先假定这些性质。

## 习题

<div data-mb-exercise="ch105-ex01">

证明周期 Gaussian 的光滑性、正性及质量，并核对镜像核满足反射边界和两向质量一。

</div>
<div data-mb-exercise="ch105-ex02">

计算镜像核的余弦谱展开，以正交性证明半群关系。

</div>
<div data-mb-exercise="ch105-ex03">

对连续测试证明反射热半群在零时间的一致连续性，继而证明任意概率初值下的 $W_2$ 连续性。

</div>
<div data-mb-exercise="ch105-ex04">

证明热核曲线为反射弱热方程的唯一概率解，并说明与有限熵 JKO 曲线为何一致。

</div>
<div data-mb-exercise="ch105-ex05">

若初始概率为左端点原子 $\delta_0$，写出正时刻的显式镜像式及余弦级数，并求其余弦矩。

</div>

[本章习题解答](SOLUTIONS.md#第一百零五章)
