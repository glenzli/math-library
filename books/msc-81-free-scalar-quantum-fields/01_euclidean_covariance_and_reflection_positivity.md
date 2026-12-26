# 第一章　什么样的高斯场能跨过时间反射面

一个高斯场的任意线性观测都有非负方差。但要从欧氏时间的场构造量子态，还会遇到另一种平方长度。先把观测从正时间反射到负时间，再与原观测相乘并取期望。这个数可能为负。对自由标量场的有限模态模型，指数衰减的协方差会让正负两边通过零时刻相接，从而把这项期望变成条件平均的平方。这一性质决定了下一步可以用哪些观测构造量子态。

## 1.1　从一个模态的时间核开始

取 $d\ge1$ 个实空间模态，空间坐标为 $V=\mathbb R^d$，在 $V$ 上固定一个实对称正定矩阵 $A$。它将是平方频率矩阵。记 $\Omega=A^{1/2}$，在正交本征基中其本征值为 $\omega_j>0$，$1\le j\le d$。约定模态质量归一为 $1$、$\hbar=1$，时间 $t$ 和频率 $\omega_j$ 的乘积无量纲。这里的 $t\in\mathbb R$ 是欧氏时间。

一个模态的欧氏二次算子是 $-\mathrm d^2/\mathrm dt^2+\omega^2$。它在整条时间轴上的衰减核为

$$
k_\omega(t,s)=\frac{e^{-\omega|t-s|}}{2\omega}\qquad(\omega>0).
\tag{1.1}
$$

固定 $s$，在 $t\ne s$ 时该核满足齐次方程，并且在 $s$ 连续。右、左导数之差为 $-1/2-1/2=-1$。将 $k_\omega(t,s)(-\psi''(t)+\omega^2\psi(t))$ 分别在 $s$ 两侧积分，对任意光滑紧支撑函数 $\psi$ 做两次分部积分，体积分为零；连续性抵消含 $\psi'$ 的边界项，导数跳量给出 $\psi(s)$。这就是这里所用的 Green 核关系。

对任意两个欧氏时刻，定义矩阵核

$$
C(t,s)=C_0 e^{-|t-s|\Omega},\qquad C_0=(2\Omega)^{-1}.
\tag{1.2}
$$

正频率假设保证 $C_0$ 有限且正定。将某个 $\omega$ 直接降为零时，(1.1) 的等时方差 $1/(2\omega)$ 发散；因此这个有平稳等时分布的模型限定在严格正的模态。

**命题 1.1（普通协方差的半正定性）。** 对任意有限个实时间 $t_i$ 和复向量 $f_i\in\mathbb C^d$，有

$$
\sum_{i,j}\overline{f_i}^{\,\mathsf T} C(t_i,t_j) f_j\ge0 .
\tag{1.3}
$$

**证明。** 对一个频率 $\omega$ 定义实函数 $g_t(u)=\mathbf 1_{\{u\le t\}}e^{-\omega(t-u)}$，它属于 $L^2(\mathbb R,\mathrm du)$。若 $t\ge s$，

$$
\int_{\mathbb R}g_t(u)g_s(u)\,\mathrm du
=e^{-\omega(t-s)}\int_{-\infty}^{s}e^{-2\omega(s-u)}\,\mathrm du
=k_\omega(t,s).
$$

若 $s>t$，交换 $s,t$ 得到同一公式。于是单模态的协方差二次型等于 $\int|\sum_i z_i g_{t_i}(u)|^2\,\mathrm du$。把每个 $f_i$ 写到 $\Omega$ 的正交本征基中，再对 $d$ 个单模态结果相加，便得 (1.3)。$\square$

现在用 $C$ 确定一族中心高斯向量。任取有限时间列表，将 $C(t_i,t_j)$ 组成块协方差矩阵 $K$，以 $K^{1/2}$ 作用于同维标准正态向量，就得到联合分布。其特征函数为 $\exp(-u^{\mathsf T} K u/2)$，可见增添、交换或重复时刻都给出相容的边缘分布。记取值向量为 $\phi_t$，实向量 $f$ 的观测写作 $\phi_t(f)=f^{\mathsf T}\phi_t$，这一表达式对复 $f$ 作复线性延拓。以下只取有限时间观测的期望，因此可以直接使用这些联合分布。由 (1.2)，时间平移和整体时间反射都保持这些分布。

## 1.2　反射一个时刻后，二次型发生了什么

令 $\mathcal P_+$ 为由有限个 $t\ge0$ 处的 $\phi_t$ 生成的复多项式观测空间，包含常数。对 $F\in\mathcal P_+$，令 $\Theta F$ 把观测中的每个 $t$ 换成 $-t$。**欧氏时间反射正性**是条件

$$
\langle F,G\rangle_{\mathrm{ref}}
=\mathbb E\big[\overline{\Theta F}\,G\big],\qquad
\langle F,F\rangle_{\mathrm{ref}}\ge0 .
\tag{1.4}
$$

这儿的括号对第二个变量线性。期望以合并后的有限时间列表求值。反射会让线性观测的核变成 $C(-t,s)=C_0e^{-(t+s)\Omega}$，其中 $t,s\ge0$。这与 (1.3) 中的 $|t-s|$ 有本质差别。在线性观测上，新核已能分解成两个因子，

$$
C(-t,s)=\big(C_0^{1/2}e^{-t\Omega}\big)^{\mathsf T}
\big(C_0^{1/2}e^{-s\Omega}\big).
\tag{1.5}
$$

要把这种性质推广到多项式，需要找出两侧高斯观测怎样共享同一个边界值。

**定理 1.2（经零时间条件平均的分解）。** 对任意 $F,G\in\mathcal P_+$，令 $J F(q)=\mathbb E[F\mid \phi_0=q]$，并令 $\nu=N(0,C_0)$。可以取 $JF$ 为关于 $q$ 的多项式，且

$$
\mathbb E[\overline{\Theta F}\,G]
=\int_{\mathbb R^d}\overline{JF(q)}\,JG(q)\,\mathrm d\nu(q).
\tag{1.6}
$$

特别地，(1.2) 的高斯场在整个 $\mathcal P_+$ 上满足反射正性。

**证明。** 记 $E_t=e^{-t\Omega}$（$t\ge0$）、$q=\phi_0$。对正负两侧构造残差

$$
\zeta_t^+=\phi_t-E_tq,\qquad \zeta_t^-=\phi_{-t}-E_tq .
$$

两个残差族与 $q$ 的协方差均为零。再计算两侧间的协方差，

$$
\mathbb E[\zeta_t^-(\zeta_s^+)^{\mathsf T}]
=C(-t,s)-E_tC_0E_s=0 .
$$

对任意有限组时刻，$q,(\zeta_t^-),(\zeta_s^+)$ 合在一起是一个中心高斯向量。因这些组之间的协方差为零，联合特征函数分解为各组的特征函数乘积，所以各组独立。$t=0$ 的残差恒为零，也符合这个分解。又因整体时间反射保持协方差，给定相同时间列表时，正负两侧残差同分布。

于是给定 $q$ 后，$F$ 的反射版本与 $G$ 使用独立的残差，而反射版本的条件期望与原 $F$ 的条件期望相同。计算 $JF$ 时，把观测写成 $E_tq+\zeta_t^+$，展开多项式并对残差取高斯矩，所以它是关于 $q$ 的多项式。先积分两侧残差，再积分 $q$ 得到 (1.6)。各项积分绝对可积，因为有限维高斯向量有所有多项式矩。$\square$

单模态取频率 $\omega=2$，则 $C_0=1/4$，正时间观测的条件平均为 $J\phi_t(q)=e^{-2t}q$。因此

$$
F=\phi_t-e^{-2t}\phi_0
$$

有反射平方长度零，而它的普通方差是 $(1-e^{-4t})/4$，在 $t>0$ 为正。这里两条正性条件甚至会对同一个观测给出不同的零空间。[第二章](02_reconstruction_and_euclidean_time_translations.md) 将沿着 (1.6) 使用这个零空间构造量子态的内积。

## 1.3　一个有方差却没有反射正性的场

令 $X,Y$ 是独立的标准实正态变量，令 $Z_t=X\cos t+Y\sin t$。对任意有限时间列表，这是一个实高斯向量，其协方差为 $\cos(t-s)$，所以 (1.3) 对这个核成立。它平稳且时间反射不改变分布。取 $F=Z_{\pi/2}=Y$，有 $\Theta F=Z_{-\pi/2}=-Y$，因此

$$
\mathbb E[\overline{\Theta F}F]=-\mathbb E[Y^2]=-1 .
$$

普通协方差的半正定性是成为高斯场的条件，反射正性还要求跨时间反射面所得的二次型为正。这里的有限模态证明使用了特定的指数核。连续时空的 Osterwalder–Schrader 重建还需要控制相关函数的正则性与时空对称性，见[原文第二篇，第 IV 节](https://doi.org/10.1007/BF01608978)。

## 习题

<div data-mb-exercise="stationary-mode-increment">

**1.1　同一模态在两个时刻的差。** 对单模态 $\omega>0$，求 $\phi_t-\phi_s$ 的普通方差。它在什么条件下为零？当 $|t-s|\downarrow0$ 时，求方差的首项。

</div>

<div data-mb-exercise="two-site-reflection-covariance">

**1.2　两个位置的相同与相反振动。** 取 $A=m^2 I+\kappa\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$，其中 $m>0$、$\kappa>0$。令 $e_1,e_2$ 为两个位置的坐标向量，求 $t,s\ge0$ 时 $\mathbb E[\phi_{-t}(e_1)\phi_s(e_2)]$。在 $t+s\to\infty$ 时，哪一个频率支配这个量？

</div>

<div data-mb-exercise="conditioned-mode-residual-covariance">

**1.3　同侧剩余的相关性。** 对单模态，求 $t,s\ge0$ 时两个同侧残差 $\zeta_t^+,\zeta_s^+$ 的协方差，再求它们在 $t=s$ 时的方差。解释条件正负独立为何允许同一侧仍有相关性。

</div>

<div data-mb-exercise="oscillatory-perturbation-breaks-reflection">

**1.4　混入一点平稳振荡。** 对 $0<a<1$，令 $K_a(t,s)=(1-a)k_\omega(t,s)+a\cos(t-s)$。证明 $K_a$ 是普通正协方差核。找出使 $K_a(-t,t)<0$ 的正时间序列，并据此判定反射正性。

</div>

<div data-mb-exercise="time-reflected-square-norm">

**1.5　平方观测的反射长度。** 对单模态设 $c=1/(2\omega)$、$F=\phi_t^2-c$，其中 $t>0$。求 $JF(q)$ 以及 $\langle F,F\rangle_{\mathrm{ref}}$。可以从一维高斯的矩母函数推出四阶矩。

</div>

[查看习题解答](SOLUTIONS.md#第一章)
