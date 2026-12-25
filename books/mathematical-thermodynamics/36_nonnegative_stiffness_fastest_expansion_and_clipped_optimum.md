# 第三十六章　陷阱不许反转时，怎样尽快放宽一团热涨落

上一章的最佳等温过程，只要让高斯分布的标准差匀速改变就够了。可是一块只能把粒子往中心拉的装置，不能在尾段故意把粒子向外推；把刚度调到零就是它所能给的最大扩散速度。目标从一个窄分布变成较宽分布时，于是有两个截然不同的时间：长到可以全程保持标准差匀速的时间，以及无论怎样操作也不能再缩短的时间。在这两者之间，最佳操作不是把所有时间都用来等待自然扩散，而是先匀速增加宽度，直到继续匀速需要反转陷阱，再让自由扩散接手。

## 36.1　非负刚度给出一个可达性下界

仍以热浴温度和摩擦恒定的 (35.1) 为模型。现在只加 $\kappa(t)\ge0$ 的约束，不设正刚度上限；$b$ 仍然可以独立选取。由 (35.4)，这恰好等价于
$$
 \dot\sigma\le\frac D\sigma,\qquad
 \frac{d}{dt}\sigma^2\le 2D .
 \tag{36.1}
$$
若中心保持不动可直接取 $m=b=0$。若中心也要移动，独立的恒定力可按 (35.7) 选择，连在 $\kappa=0$ 的区段也能实现匀速移动；于是最小中心耗散仍独立地加上 $\zeta(m_1-m_0)^2/\tau$。以下只写方差相关的部分。

设 $0<\sigma_0<\sigma_1$，记
$$
 \tau_{\min}=\frac{\sigma_1^2-\sigma_0^2}{2D},\qquad
 \tau_*=\frac{\sigma_1(\sigma_1-\sigma_0)}{D}.
 \tag{36.2}
$$
由 (36.1) 的第二式积分，$\tau<\tau_{\min}$ 时目标不可达。恰在 $\tau=\tau_{\min}$ 时，不等式必须几乎处处取等：唯一的宽度轨迹是
$\sigma(t)=\sqrt{\sigma_0^2+2Dt}$，对应全程 $\kappa=0$，允许两端切换回平衡势。另一方面，若匀速插值，速度 $(\sigma_1-\sigma_0)/\tau$ 只能在 $\tau\ge\tau_*$ 时满足 (36.1)，约束最紧的是末端大宽度处。$\tau_*-\tau_{\min}=(\sigma_1-\sigma_0)^2/(2D)>0$，所以确实有一个不能匀速、又不必放弃的时间区间。

## 36.2　先匀速后扩散，且回头也不能省功

**定理 36.1（压住负刚度后的最优扩张）。** 在 $\tau_{\min}<\tau<\tau_*$ 时，令
$$
 \sigma_c=\sigma_0+\sqrt{2D(\tau-\tau_{\min})},\qquad
 v_c=\frac D{\sigma_c},\qquad t_c=\frac{\sigma_c-\sigma_0}{v_c}.
 \tag{36.3}
$$
最优标准差先按 $\sigma(t)=\sigma_0+v_c t$ 走到 $t_c$，再按
$\sigma(t)=\sqrt{\sigma_c^2+2D(t-t_c)}$ 走到 $\tau$。最小的宽度耗散为
$$
 \mathcal D_\sigma(\tau)=\zeta\left[v_c(\sigma_c-\sigma_0)
                      +D\log\frac{\sigma_1}{\sigma_c}\right].
 \tag{36.4}
$$
$\tau\ge\tau_*$ 时仍由匀速路径取到 $\mathcal D_\sigma=\zeta(\sigma_1-\sigma_0)^2/\tau$；$\tau=\tau_{\min}$ 时 (36.4) 在 $\sigma_c=\sigma_0$ 的极限给出 $\zeta D\log(\sigma_1/\sigma_0)$。

**证明。** 对任意常数 $c_0>0$，定义候选速度
$$
 v_*(s)=\min(c_0,D/s),\qquad s>0 .
$$
连续的正速度唯一决定从 $\sigma_0$ 到 $\sigma_1$ 的单调路径，所需时间为 $\int_{\sigma_0}^{\sigma_1}ds/v_*(s)$。若有切换点 $\sigma_c=D/c_0$ 在两端之间，这个时间是
$$
 \frac{(\sigma_c-\sigma_0)\sigma_c}{D}+\frac{\sigma_1^2-\sigma_c^2}{2D}
 =\tau_{\min}+\frac{(\sigma_c-\sigma_0)^2}{2D}.
$$
所以取 $c_0=v_c$ 恰能匹配规定的时间。长时间时选 $c_0=(\sigma_1-\sigma_0)/\tau$ 即全程匀速，极短可达时间则用 $D/s$ 全程扩散。

以下证实这条候选路径在所有正的可行路径中最优，不先假设其它路径也单调。定义连续函数
$$
 q(s)=
 \begin{cases}
 2c_0,&D/s\ge c_0,\\
 D/s+c_0^2/(D/s),&D/s<c_0 .
 \end{cases}
$$
对任意允许的速度 $w\le D/s$，
$$
 w^2\ge q(s)w-c_0^2,\qquad
 \text{等号当且仅当 }w=v_*(s).
 \tag{36.5}
$$
当 $D/s\ge c_0$ 时这就是 $(w-c_0)^2\ge0$。否则设 $a=D/s<c_0$，凸函数 $w^2-(a+c_0^2/a)w$ 在允许区间的最小值出现在 $w=a$，值为 $-c_0^2$。令 $w=\dot\sigma(t)$ 后积分，$\int q(\sigma)\dot\sigma\,dt$ 是一个原函数的端点差，回头走也不能降低下界。候选路径上处处取等，是唯一最优轨迹；其行动量是 $\int_{\sigma_0}^{\sigma_1}v_*(s)ds$，拆成两段即 (36.4)。$\square$

这给出的 $\kappa$ 在匀速段是 $\zeta(D-v_c\sigma)/\sigma^2$，下降到切换点时等于零；之后就保持零。$\dot\sigma$ 在切换处连续，所以这里不是让分布宽度突然跳一下。仍可在起点、终点切换控制，使端点密度各自对应正刚度平衡态。[Plata、Guéry-Odelin、Trizac 与 Prados（2019）](https://doi.org/10.1103/PhysRevE.99.012140)研究了刚度同时具有上下界的过程；这里单独对 $\kappa\ge0$ 的扩张，用 (36.5) 给出一维全局最优证法。

## 36.3　快、慢与做不到，三者不是同一句话

用最短可达时间扩张，$\kappa$ 在内段为零，末端宽度有限时 (36.4) 给有限耗散：它不说明再短一点就可以付出更多功来补偿，而是根本无可行路径。长时间时刚度约束不再增加最小耗散；中间情形的最优值严格大于未受约束的匀速下界，因为唯一可取到该下界的全程匀速不再可行。若改为压缩 $\sigma_1<\sigma_0$，匀速的 $\dot\sigma<0$ 自动满足 (36.1)，所以只限制下界 $\kappa\ge0$ 不会妨碍原最优解。若再限制最大刚度，则快速压缩也会遇到可达性限速，这已是另一个控制集合。

## 习题

<div data-mb-exercise="ch36-ex01">

**36.1　给一次扩张排出切换时刻。** 取 $D=1,\ \sigma_0=1,\ \sigma_1=2,\ \tau=13/8$。算出两个临界时间、$\sigma_c,t_c$ 和 $\mathcal D_\sigma/\zeta$；同未受约束的下界比较。

</div>

<div data-mb-exercise="ch36-ex02">

**36.2　全程自由扩散为什么仍有不可逆功。** 初末为中心零的平衡态，端点各用势 $U=\kappa_j x^2/2$，在最短可达过程中直接切换到 $U=0$、末端再切换回 $U=\kappa_1x^2/2$。算两次平均功、总功、平衡自由能差以及二者之差。

</div>

<div data-mb-exercise="ch36-ex03">

**36.3　多给一点时间能省多少不可逆功。** 在中间区间对 (36.4) 求 $d\mathcal D_\sigma/d\tau$，并求 $\tau=\tau_{\min}$ 的右导数。核对接到 $\tau_*$ 的长时间公式时，一阶导数是否也接得上。

</div>

<div data-mb-exercise="ch36-ex04">

**36.4　若设备不允许刚度恰恰为零。** 若改为 $\kappa>0$（几乎处处），分别判断 $\tau=\tau_{\min}$、$\tau_{\min}<\tau<\tau_*$ 及 $\tau\ge\tau_*$ 的可达性和最小值是否可取。对中间区间，说明原最优值是否仍可逼近。

</div>

<div data-mb-exercise="ch36-ex05">

**36.5　方差匀速并不等于最省功。** 考虑在 $\tau\ge\tau_{\min}$ 里令 $\sigma^2$ 匀速从 $\sigma_0^2$ 走到 $\sigma_1^2$。验证它可行，求耗散，并说明为什么除最短可达时间之外都不最优。

</div>

[查看习题解答](SOLUTIONS.md#第三十六章)
