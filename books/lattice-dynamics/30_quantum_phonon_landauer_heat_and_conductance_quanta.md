# 第三十章　弹道声子热导：慢声子为什么也能给出同一个量子

上一章从同一条声学支数出储存在链中的热量。这一章把两端接到不同温度的理想声子库，问同一支每秒能搬运多少能量。低频色散一变，群速度和每单位频率容纳的模态数都会变；关键是这个新问题的被积量恰好含它们的乘积。我们先把声子方向和热浴角色分清，再得到一个材料参数不出现的首项。如果界面不完全透明，或者整支从正频率才开始，则不能套用同一个数。尤其要分清这里的热导 $dJ/d\Delta T$ 和上一章按每个格点计算的热容：二者量纲不同，来自不同的可观测量。

## 1　把一支行波按方向数一次

理想左库温度 $T_{\rm L}$，向右的入射模态各自按玻色占据分布；右库温度 $T_{\rm R}$，向左的模态同理。库之间有一个线性、静止的弹性散射区，不改声子频率。只讨论一条左右各一个传播方向、色散对称且等频只有这对模态的支，开放频率区间 $I=(\Omega,\omega_+)$，允许 $\omega_+=\infty$。令 $\mathcal T(\omega)\in[0,1]$ 为两方向共同的**通量**透射率，带外扩张为零。没有体散射或声子间能量交换，不假定链中处处等温。记
$$
 n_B(\omega,T)=\frac{1}{e^{\hbar\omega/(k_BT)}-1}.
$$

**命题 30.1（单传播通道的能流）。** 规定从左到右为正，净能流为
$$
 J=\frac{1}{2\pi}\int_0^\infty
 \hbar\omega\,\mathcal T(\omega)
 \bigl[n_B(\omega,T_{\rm L})-n_B(\omega,T_{\rm R})\bigr]\,d\omega .
 \tag{30.1}
$$

**证明。** 用长为 $\ell$ 的周期盒来数一侧引线中的行波，物理波数间距为 $2\pi/\ell$。每个被占据的右行模有能量 $\hbar\omega$，除以 $\ell$ 得线能量密度，再乘正群速度 $v_g$ 得能流。于是传到另一侧的部分为
$$
 \int_{\{v_g>0\}}\hbar\omega(k)v_g(k)\,
                \mathcal T(\omega(k))n_B(\omega(k),T_{\rm L})\,
                \frac{dk}{2\pi}.
$$
在单调的正速度支上，$v_g\,dk=d\omega$。即使群速度在带边趋零，先在内点截断再取极限就仍然成立：端点本身不贡献独立通道。右库给出同定向计数、反号的项。计数时每个库只数它供给的**一个**入射方向，另一个方向已属于另一项。即使把 $\hbar\omega/2$ 的零点项写在每向的能量里，两方向的透射率相同，净值相减仍为零。$\square$

例如，把完美链的弹簧加硬会让低频群速度升高，却同时让每个频宽内的波数间隔对应更少状态，乘积不变。它会挪动**带上限**，所以不能断言任意温度下都不受材料影响。对于独立的多支，逐支加 (30.1)；若有模式转换，须按单位入射通量先统计各输出的总透射，再相加，不能用未经归一化的位移振幅计数。

## 2　线性热导与低频矩

令 $T_{\rm L}=T+\Delta T/2,\ T_{\rm R}=T-\Delta T/2$，$T>0$，以 $\kappa(T)$ 表示在 $\Delta T=0$ 的导数。设
$$
 \omega_T=\frac{k_BT}{\hbar},\qquad
 W(x)=x^2\frac{e^x}{(e^x-1)^2},\qquad W(0)=1.
$$

**定理 30.2（低频透射率决定首项）。** 有
$$
 \kappa(T)=\frac{k_B\omega_T}{2\pi}
    \int_0^\infty W(x)\mathcal T(\omega_Tx)\,dx,\qquad
 \kappa_Q(T)=\frac{\pi k_B^2T}{6\hbar}=\frac{\pi^2k_B^2T}{3h}.
 \tag{30.2}
$$
若 $\mathcal T(\omega)\to\tau_0$ 当 $\omega\downarrow0$，则 $\kappa/\kappa_Q\to\tau_0$。进一步，若 $\mathcal T(\omega)=\tau_0+c\omega^\alpha+o(\omega^\alpha)$，$\alpha>0$，则
$$
 \frac{\kappa(T)}{\kappa_Q(T)}
 =
 \tau_0+
 \frac{3c}{\pi^2}\Gamma(\alpha+3)\zeta(\alpha+2)\omega_T^\alpha
 +o(\omega_T^\alpha).
 \tag{30.3}
$$

**证明。** 在 $T$ 的任一紧正邻域中，$\hbar\omega\,\partial_Tn_B=k_B W(\hbar\omega/(k_BT))$，对 $\omega$ 有界且在高频被固定指数尾控制，故对温差作积分下求导。再用 $\omega=\omega_Tx$ 就得到第一个式子。对 $\beta>-1$，
$$
 \int_0^\infty x^\beta W(x)\,dx
 =
 \sum_{j\ge1}j\int_0^\infty x^{\beta+2}e^{-jx}\,dx
 =\Gamma(\beta+3)\zeta(\beta+2).
 \tag{30.4}
$$
因为 $e^x/(e^x-1)^2=\sum_{j\ge1}je^{-jx}$ 且各项非负，交换合法。特别地，$\beta=0$ 时积分为 $\pi^2/3$，且 $h=2\pi\hbar$，故得到 $\kappa_Q$。用 $0\le\mathcal T\le1$ 对首项支配收敛。要验证修正，将 $x$ 分成 $\omega_T x<\delta$ 与余部；前段误差除以 $\omega_T^\alpha$ 后可压在 $\varepsilon x^\alpha W(x)$ 下，后段不管有没有带边，$W(x)(1+x^\alpha)$ 的指数尾除以该温度幂仍趋零。再令 $\varepsilon\downarrow0$。$\square$

全通无上限的理想通道恰好等于 $\kappa_Q$；有限声学带的全通是低温充分逼近。部分透射通道只能给出相应比例。如果 $\tau_0=0$，定理只说比值趋零，是否还有新的幂律由低频首个非零项决定。绝对热导不会因为写成「量子」而在温度趋零时留下非零常数。

## 3　正频率带边：同一个热核给出激活

**定理 30.3（带边开通的激活律）。** 假定 $\Omega>0$ 为透射起点，$\mathcal T(\omega)=0$ 当 $0<\omega<\Omega$，且在带内 $\mathcal T(\Omega+s)=A s^r+o(s^r)$，$A>0,\ r\ge0$。则
$$
 \kappa(T)\sim
 \frac{A k_B\Omega^2}{2\pi}\Gamma(r+1)\,
 \omega_T^{r-1}e^{-\Omega/\omega_T}\qquad(T\downarrow0).
 \tag{30.5}
$$

**证明。** 在 (30.2) 的频率变量中直接写 $\kappa=k_B(2\pi)^{-1}\int W(\omega/\omega_T)\mathcal T(\omega)d\omega$，改成 $s=\omega-\Omega$。在 $s\ge0$ 上，$e^{(\Omega+s)/\omega_T}/(e^{(\Omega+s)/\omega_T}-1)^2$ 与 $e^{-(\Omega+s)/\omega_T}$ 比值一致趋一。令 $s=\omega_T y$，带边近区的 $A s^r$ 留下 $\omega_T^r A y^r$；$\omega^2/\omega_T^2$ 给出 $\Omega^2/\omega_T^2$，$d\omega$ 给出 $\omega_Tdy$。在 $s\le\delta$ 上，剩余量被 $C y^r e^{-y}$ 支配。远区有额外指数 $e^{-\delta/\omega_T}$，乘任何固定温度幂仍忽略。主常数即 $\int_0^\infty y^r e^{-y}dy=\Gamma(r+1)$。$\square$

一条**整个支被抬高**的引线不能以任意低频搬运能量，才用 (30.5)。如果只是中间一个有回弹力的散射点，远处声学波仍存在，透射可能按 $\omega^2$ 小而并非硬截止，下一章会得到立方热导。理论量子热导可参看 [Rego 与 Kirczenow 的原始论文](https://doi.org/10.1103/PhysRevLett.81.232)；这里的逐通道推导也将用于直接可解的离散链。

## 4　习题

<div data-mb-exercise="ch30-ex01">

**30.1　色散弯曲是否改变单位通道权重。** 在右行支 $0<k<k_*$ 取 $\omega(k)=a k^s$，$a,s>0$，求态密度（每单位长度、每单位频宽）与群速度的乘积，并说明 $s>1$ 时 $k=0$ 的零速度会不会漏掉一项热流。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　无截止全通道的有限温差精确计算。** 取 $\mathcal T(\omega)=1$ 对所有 $\omega>0$，求精确的 $J(T_{\rm L},T_{\rm R})$，并由温差导数复核热导量子。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　只有带上限的量子化误差。** 若仅在 $(0,\omega_+)$ 全通，证明 $\kappa/\kappa_Q\le1$，并求 $b=\omega_+/\omega_T\to\infty$ 时的归一化缺额首个指数项，保留其完整二次多项式。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　带边立即全通的精确表达式。** 若只在 $(\Omega,\infty)$ 全通，用正级数表示 $\kappa/(k_B\omega_T/(2\pi))$，并读出 $\Omega/\omega_T\to\infty$ 的首项，核对定理 30.3 在 $r=0$ 的常数。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　两种材料接合的低频诊断。** 三条独立支中，第一条 $\mathcal T_1(\omega)\to1$，第二条 $\mathcal T_2(\omega)=1-b\omega+o(\omega)$，第三条有固定正频隙。从这些信息能否推出总归一化热导的一阶 $\omega_T$ 系数？再加上哪一条小频率条件就能推出？求此时系数。

</div>
