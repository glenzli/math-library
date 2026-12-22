# 第七章　哪些拉伸功存得住，哪些只能变成热

把一块黏弹试片匀速拉长，再用同样的速度缩回原长。开头和结尾的长度相同，试片却未必回到同一个内部状态。此时从拉力与伸长的曲线围出的面积，能不能全部算成已经变成热的能量？仅看一条应力–应变曲线回答不了，必须把隐藏在支路中的弹簧能量也算进去。我们先在时间轴上对每一支路记账，再证明频率实验里的损耗读数，怎样决定任意一段平滑加载的净功。

## 7.1 一支 Maxwell 支路的功率账本

仍使用第三章的一维并联 Maxwell 模型，平衡弹簧模量为 $G_\infty\ge0$，第 $j$ 支路的弹簧模量为 $g_j>0$，速率为 $a_j>0$，黏度为 $\eta_j=g_j/a_j$。在有限时间区间上取绝对连续应变 $\varepsilon$。把第 $j$ 支路的应力记为 $\sigma_j$，它由一阶方程
$$
\dot\sigma_j+a_j\sigma_j=g_j\dot\varepsilon
$$
以及初值确定，等式几乎处处成立。由积分因子可得到绝对连续的 $\sigma_j$；并联的总应力为 $\sigma=G_\infty\varepsilon+\sum_j\sigma_j$。初始应力可以非零，以便区分初始材料储能与外界新做的功。这里暂不处理应变跳跃；在跳跃处直接把普通导数代入功率，会漏掉那一瞬间的储能增量。

**命题 7.1（储能与耗散）。** 定义每单位体积的存储能量和耗散功率为
$$
\Psi(t)=\frac12G_\infty\varepsilon(t)^2+\sum_j\frac{\sigma_j(t)^2}{2g_j},
\qquad \mathcal D(t)=\sum_j\frac{a_j}{g_j}\sigma_j(t)^2 .
$$
那么对任意 $t_0\le t_1$（都在给定时间区间内），
$$
W[t_0,t_1]:=\int_{t_0}^{t_1}\sigma(t)\dot\varepsilon(t)\,dt
=\Psi(t_1)-\Psi(t_0)+\int_{t_0}^{t_1}\mathcal D(t)\,dt .
\tag{7.1}
$$

**证明。** 每支路是串联的弹簧与黏壶，弹簧应变为 $\sigma_j/g_j$，故弹簧能量为 $\sigma_j^2/(2g_j)$。用 $\sigma_j/g_j$ 乘支路方程，得到
$$
\sigma_j\dot\varepsilon
=\frac{d}{dt}\frac{\sigma_j^2}{2g_j}+\frac{a_j}{g_j}\sigma_j^2
\quad\text{几乎处处}.
$$
平衡弹簧的功率是 $(G_\infty\varepsilon^2/2)'$，把各项相加、积分得到式（7.1）。绝对连续函数在有限区间有界，因此这些乘积和积分都存在。由于 $a_j/g_j=1/\eta_j>0$，耗散项非负，储能项本身也非负。

从零应变、零支路应力开始时，任何时段的总功都非负。但若起初有储能，装置可以返还它的一部分，外界在一段时间上做负功并不矛盾。若只让 $\varepsilon(t_1)=\varepsilon(t_0)$，还不能去掉储能变化；要让各 $\sigma_j$ 也恢复初值才行。另一种办法是在循环后保持应变足够久，残余支路应力指数趋零，额外做功为零，残余支路储能最终也全部耗散。

**例题 7.2（缩回原长，却没回到原状态）。** 取 $G_\infty=3$、单支路 $g=2,a=1$，从零状态开始，前 $L=\log 2$ 时间令 $\dot\varepsilon=1$，再用同样时间令 $\dot\varepsilon=-1$。求总功和结束时还剩的储能。

**解。** 前半段应力为 $\sigma_1(t)=2(1-e^{-t})$，于是 $\sigma_1(L)=1$。后半段以 $u=t-L$ 计，$\sigma_1(L+u)=-2+3e^{-u}$，故 $\sigma_1(2L)=-1/2$。平衡弹簧净功为零，因为两端应变均为零。支路前半段净功为 $2L-1$，后半段为 $2L-3/2$，因此 $W=4L-5/2$。残余储能是 $(1/2)^2/(2\cdot2)=1/16$，所以截至 $2L$ 已耗散的只是 $4L-41/16$。保持试片在原长，剩下的 $1/16$ 还会继续转成热。

## 7.2 周期加载中，每个频率各算各的

对完全进入稳态的实周期应变，设其周期为 $P=2\pi/\omega_0$，且它是有限谐波和：
$$
\varepsilon(t)=\varepsilon_{\mathrm{dc}}+
\sum_{\ell=1}^m\bigl(A_\ell\cos(\ell\omega_0t)+B_\ell\sin(\ell\omega_0t)\bigr),
\qquad \omega_0>0.
$$
第三章已算过复模量
$$
M(i\omega)=G_\infty+\sum_j g_j\frac{i\omega}{a_j+i\omega},
\qquad E''(\omega)=\operatorname{Im}M(i\omega)=
\sum_j g_j\frac{a_j\omega}{a_j^2+\omega^2}.
$$
这里约定应变是复指数 $e^{i\omega t}$ 的实部；按这一约定正损耗模量对应正平均耗散。储能模量只贡献同相应力，不直接贡献某一谐波的周期净功。[Roylance 的 MIT 讲义](https://ocw.mit.edu/courses/3-11-mechanics-of-materials-fall-1999/d173f95347f59d59dd9b7387ab4303e7_MIT3_11F99_visco.pdf#page=7) 给出相位与损耗模量的实验解释。

**命题 7.3（多谐波的每周期功）。** 在稳态下，
$$
W[0,P]=\frac P2\sum_{\ell=1}^m(\ell\omega_0)
E''(\ell\omega_0)(A_\ell^2+B_\ell^2).
$$

**证明。** 对第 $\ell$ 个频率 $\omega=\ell\omega_0$，应变写为 $\operatorname{Re}[(A_\ell-i B_\ell)e^{i\omega t}]$，应力的复振幅是乘上 $M(i\omega)$ 后的值，导数的复振幅则乘 $i\omega$。不同正整数频率对应的实正弦和余弦在一个周期上两两正交，常数应力与应变导数的积分也为零。频率相同的两项乘积积分给 $P/2$ 乘以一方复振幅与另一方共轭的乘积的实部；因此每频率只余 $\omega E''(\omega)(A_\ell^2+B_\ell^2)$。周期解也使所有支路的储能恢复，所以该功正是由式（7.1）计算的总耗散。若是在周期加载刚开启的前几轮，支路还有瞬态指数项，不能直接套这个稳态公式。

## 7.3 频域判据不只限于周期

为分清楚正元件假设和功率检验，暂允许有限谱的系数 $g_j$ 为任意实数（$a_j$ 仍为正，$G_\infty$ 为实常数）。这种符号有正有负的表达式首先只是一个线性响应模型；不能往式（7.1）里硬套正弹簧储能的解释。

**定理 7.4（紧支撑历史的功率判据）。** 对任意实值光滑紧支撑应变 $\varepsilon$（在 $\mathbb R$ 上定义，远过去为零），令各支路也从零历史响应。在 Fourier 约定 $\widehat f(\omega)=\int_{\mathbb R}e^{-i\omega t}f(t)\,dt$ 下，总功为
$$
W=\int_{\mathbb R}\sigma(t)\dot\varepsilon(t)\,dt
=\frac1{2\pi}\int_{\mathbb R} m(\omega)|\widehat\varepsilon(\omega)|^2\,d\omega,
\qquad m(\omega)=\omega E''(\omega).
\tag{7.2}
$$
因此所有这类历史的总功非负，当且仅当 $E''(\omega)\ge0$ 对每个 $\omega>0$ 成立。

**证明。** 支路的零历史解是 $\sigma_j=g_j(\mathbf 1_{t\ge0}e^{-a_jt})*\dot\varepsilon$，此处卷积在整个实轴取积分。核在 $L^1$，应变及其导数皆在 $L^1\cap L^2$，因而各应力项也在 $L^1\cap L^2$。卷积变换与 $\widehat{\dot\varepsilon}=i\omega\widehat\varepsilon$ 给出 $\widehat\sigma=M(i\omega)\widehat\varepsilon$。由 Plancherel 公式，配对 $\widehat\sigma$ 与 $\widehat{\dot\varepsilon}$ 的共轭，再取实部，便得到式（7.2）。$m$ 是偶函数、连续且有界，因为它是有限个 $g_j a_j\omega^2/(a_j^2+\omega^2)$ 的和；若每个正频率的损耗非负，式（7.2）立刻给出所需符号。

反过来，若有 $\omega_*>0$ 使 $m(\omega_*)<0$，取非零实值光滑紧支撑函数 $\chi$，令
$$
\varepsilon_L(t)=L^{-1/2}\chi(t/L)\cos(\omega_*t),\qquad L>0 .
$$
它的变换是 $\sqrt L/2$ 乘以 $\widehat\chi(L(\omega-\omega_*))+\widehat\chi(L(\omega+\omega_*))$。代入式（7.2）。两个平方项分别换元 $u=L(\omega\mp\omega_*)$，由 $m$ 连续有界及 $\widehat\chi\in L^2$，支配收敛使它们各趋于 $m(\omega_*)\|\widehat\chi\|_2^2/(8\pi)$。混合项换元后被常数乘 $|\widehat\chi(u)\widehat\chi(u+2L\omega_*)|$ 的积分控制；这个积分趋零，因为 $\widehat\chi$ 有快速衰减，第一因子可积、第二因子有界且逐点趋零。于是由 Plancherel，$W\to \tfrac12m(\omega_*)\|\chi\|_2^2<0$。取足够大的 $L$ 即有一个满足要求的实输入使总功为负。

这一定理用全段零历史输入检验净功，既不保证任意时刻的输入功率都非负，也不保证所给有限谱能够由正 Maxwell 元件搭成。后者还对时间域的曲线形状施加约束。

## 7.4 损耗谱面积记录了哪些信息

**命题 7.5（对数频率的面积）。** 在上述有限谱情形，不要求各系数为正，均有
$$
\int_0^\infty E''(\omega)\,\frac{d\omega}{\omega}
=\frac\pi2\sum_j g_j=\frac\pi2\bigl(G(0)-G_\infty\bigr).
$$

**证明。** 将求和逐项积分。每一项为 $g_j\int_0^\infty a_j/(a_j^2+\omega^2)\,d\omega=(\pi/2)g_j$，在两端均绝对可积。总和有限，故等式成立。

横轴若用 $\log\omega$，单支路的损耗峰随 $a_j$ 改变而平移，峰下面的面积不变。总面积能检验瞬时与长期模量之差，但不确定各支路的速度，更不能代替逐频率的非负性检验。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　单支路 $g,a>0$，从零状态出发，以速率 $v>0$ 拉伸 $T>0$，再以速率 $-v$ 卸载同样久。与例题 7.2 一样先解出应力，求整个循环做功和结束时的支路储能。平衡弹簧的模量为何不影响这两项？

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　取 $G_\infty=0$、$g=a=1$ 的单支路，起点 $\varepsilon(0)=0$，但已预置支路应力 $\sigma_1(0)=-1$。在长度 $T=\log(4/3)$ 的区间给定 $\dot\varepsilon=1$。求外界所做的功，解释它的正负是否违反命题 7.1。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　给定 $G_\infty=3,g_1=2,a_1=1,g_2=4,a_2=2$。稳态应变 $\varepsilon(t)=\cos t+\tfrac12\sin(2t)$。计算一个周期的净功，并说明把 $G_\infty$ 加倍后哪项计算不变。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　取符号有限谱 $G(t)=1+\beta e^{-t}-e^{-2t}$，其中 $\beta\ge0$。证明对定理 7.4 的所有历史总功非负当且仅当 $\beta\ge 2$。在 $\beta=2$ 时，用二阶导数证明它不可能等于任何有限正 Maxwell 谱。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　对单个正支路 $g,a>0$，求频带 $[\omega_1,\omega_2]$ 在对数频率轴上的损耗面积。若频带取 $[a/\kappa,a\kappa]$、$\kappa\ge1$，要求恰占全谱面积的一半，求 $\kappa$。

</div>
