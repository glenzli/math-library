# 第二十二章　读数越高越容易回落，值得等到哪一条线

观察一套会自动回到平衡附近的设备，读数越高，继续留在高位就越难。若记录只奖励超过基准的部分，而且等待折扣，应该什么时候截取一次读数？布朗运动里的指数函数在均值回归模型中不再管用。本章从一维积分重新找到首达折扣，把阈值化为一条可求根的方程，然后用全体停时都服从的不等式检验它确实最优。

## 22.1 首达折扣不再只看与门槛相差多少

设 $dX_t=\theta(\mu-X_t)dt+\sigma dB_t$，$\theta,\sigma>0$，$\mu\in\mathbb R$。固定 $\rho>0$、基准 $K\in\mathbb R$，一次停止收益为 $g(x)=(x-K)_+$。允许 $\tau=\infty$，此时收益定义为零。记
$$
\beta=\frac{\sqrt{2\theta}}{\sigma},\qquad
a=\frac{\rho}{\theta},\qquad
\psi_\rho(x)=\int_0^\infty t^{a-1}\exp(\beta(x-\mu)t-t^2/2)\,dt .
\tag{22.1}
$$
积分在零端可积是因为 $a>0$；在无穷端由 $-t^2/2$ 控制。对 $x$ 在紧集内微分时，只再乘 $\beta t$ 或 $\beta^2t^2$，仍可用可积函数控制，因此 $\psi_\rho$ 光滑且 $\psi_\rho,\psi_\rho',\psi_\rho''$ 都严格为正。

**引理 22.1（上边界的首达折扣）。** 令 $\mathcal L=(\sigma^2/2)\partial_x^2+\theta(\mu-x)\partial_x$，则 $(\mathcal L-\rho)\psi_\rho=0$。对 $x<d$，令 $H_d=\inf\{t:X_t\ge d\}$，则
$$
\mathbb E_x[e^{-\rho H_d}\mathbf1\{H_d<\infty\}]
=\psi_\rho(x)/\psi_\rho(d).
\tag{22.2}
$$

**证明。** 用 $z=\beta(x-\mu)$ 写生成元为 $\theta(\partial_z^2-z\partial_z)$。函数 $t^a e^{zt-t^2/2}$ 的边界值均为零，积分其导数得到
$$
\int_0^\infty (t^2-zt)t^{a-1}e^{zt-t^2/2}\,dt
=a\int_0^\infty t^{a-1}e^{zt-t^2/2}\,dt.
$$
从而得到调和方程。Itô 公式表明 $e^{-\rho(t\wedge H_d)}\psi_\rho(X_{t\wedge H_d})$ 是局部鞅；在上边界以下 $\psi_\rho$ 递增且不超过 $\psi_\rho(d)$，所以该非负过程有界，成为鞅。连续性保证达到边界时恰取 $d$。若到 $t$ 仍未触及，上式至多 $\psi_\rho(d)e^{-\rho t}$，因而期望中这部分消失；已触及部分取极限，得到式 (22.2)。无需为 $X_\infty$ 定义读数，也不必先证明首达时间的可积性。$\square$

## 22.2 阈值由收益和调和函数的相对增速平衡

当 $d>K$ 且初始值 $x<d$，等到 $d$ 收益的期望是 $\psi_\rho(x)(d-K)/\psi_\rho(d)$。最优首达线要找比值 $(d-K)/\psi_\rho(d)$ 的最大点。为证明不只是局部极值，记
$$
q_\rho(x)=\frac{\psi_\rho'(x)}{\psi_\rho(x)},\qquad
H(x)=(x-K)\psi_\rho'(x)-\psi_\rho(x).
$$
将式 (22.1) 的积分归一化看成 $t>0$ 上的概率密度，记在这个分布下的期望为 $\mathbb E_{a,z}$。于是
$$
q_\rho(x)=\beta\mathbb E_{a,z}T,\qquad
q_\rho'(x)=\beta^2\operatorname{Var}_{a,z}(T)>0.
\tag{22.3}
$$
第二个等号来自归一化后求导，即用 $\psi_\rho''/\psi_\rho-(\psi_\rho'/\psi_\rho)^2$。因此对 $x>K$，$H'(x)=(x-K)\psi_\rho''(x)>0$，而 $H(K)<0$；对足够大的 $x$，$(x-K)q_\rho(x)\ge(x-K)q_\rho(K)>1$，所以 $H(x)>0$。存在唯一门槛 $d_*>K$ 满足
$$
(d_*-K)\,q_\rho(d_*)=1.
\tag{22.4}
$$
比值的导数为 $-H(x)/\psi_\rho(x)^2$，故它先增再减。还未说明能够从全体停止策略中只找首达时刻：这个结论须另证明。

## 22.3 检查门槛后面的漂移，得出全局最优

**定理 22.2（均值回归的上阈值）。** 值函数与一条最优规则为
$$
V(x)=
\begin{cases}
(d_*-K)\psi_\rho(x)/\psi_\rho(d_*),&x<d_*,\\
x-K,&x\ge d_*,
\end{cases}
\tag{22.5}
$$
低于 $d_*$ 时等首次达到门槛，在门槛或以上时立即停止。停止区恰是 $[d_*,\infty)$。

**证明。** 令 $v$ 为式 (22.5) 右边。$x\le K$ 时 $v>0=g$；$K<x<d_*$ 时最大点的严格性给出 $v(x)>x-K$。门槛以上 $v=g$。式 (22.4) 使两段 $v$ 取值和一阶导数相接。下段满足 $(\mathcal L-\rho)v=0$。上段的剩余量是
$$
R(x)=\theta(\mu-x)-\rho(x-K).
$$
在门槛处把 $(\mathcal L-\rho)\psi_\rho=0$ 除以 $\psi_\rho'(d_*)$，再代入 $\psi_\rho(d_*)/\psi_\rho'(d_*)=d_*-K$，得到
$$
R(d_*)=-\frac{\sigma^2}{2}\frac{\psi_\rho''(d_*)}{\psi_\rho'(d_*)}<0.
$$
$R$ 随 $x$ 严格下降，所以整个停止区都满足需要的漂移不等式，而非只在边界碰巧满足。

下面使微分检查适用于全部停时。$v$ 是 $C^1$ 且分段 $C^2$，$v'$ 局部绝对连续；可对它用一维分段光滑 Itô 公式，一阶导数连续所以没有局部时项。也可在紧区间内将 $v$ 光滑卷积后取极限：$v,v'$ 一致收敛，$v''$ 局部有界且除边界点外逐点收敛；非退化 OU 过程在每个 $t>0$ 有正态密度，故几乎必然在这单点上停留的总 Lebesgue 时间为零。对漂移用有界收敛、对随机积分用局部 $L^2$ 收敛，即得同一公式。于是 $e^{-\rho t}v(X_t)$ 是非负局部上鞅；对任意 $\tau$ 先限制时间和状态、再用 Fatou 去掉限制，得到 $\mathbb E_x[e^{-\rho\tau}g(X_\tau)\mathbf1\{\tau<\infty\}]\le v(x)$。若初值低于门槛，用式 (22.2) 的首达停时刚好得到 $v(x)$；否则立即停止即得。$\square$

## 22.4 折扣升高会压低门槛，但不是直接减一个常数

**命题 22.3（折扣比较与小折扣极限）。** 固定 $\theta,\mu,\sigma,K$。门槛 $d_*(\rho)$ 严格随 $\rho$ 下降，且 $\rho\downarrow0$ 时 $d_*(\rho)\to+\infty$。

**证明。** 对归一化的 $t$ 密度，固定 $z$ 并在 $a>0$ 的紧区间内求导，近零处因 $t^{a-1}|\log t|$ 积分有限，远处仍有高斯控制。于是 $\partial_a\mathbb E_{a,z}T=\operatorname{Cov}_{a,z}(T,\log T)>0$。严格性可用两个独立副本写成 $\tfrac12\mathbb E[(T-T')(\log T-\log T')]>0$。因此在固定 $x>K$，式 (22.4) 的左边随 $\rho$ 严格上升；它对 $x>K$ 连续严格上升，从零到无穷，所以根严格下降。

对固定 $x$，$a\downarrow0$ 时 $\mathbb E_{a,z}T$ 的分子 $\int_0^\infty t^a e^{zt-t^2/2}dt$ 有有限极限，分母在 $t\in(0,1)$ 的积分至少为正的常数乘 $1/a$。故 $q_\rho(x)\to0$。任意固定 $x>K$ 最终满足 $(x-K)q_\rho(x)<1$，所以门槛最终在它右侧。这是正折扣模型的单侧极限，不需要给 $\rho=0$ 直接代入式 (22.1)。$\square$

**例 22.4（一道可独立复算的根）。** 取 $\theta=\rho=1$、$\sigma=\sqrt2$、$\mu=K=0$。此时 $a=\beta=1$。完成平方得到 $\psi_\rho(x)=\sqrt{2\pi}e^{x^2/2}\Phi(x)$，其中 $\Phi,\phi$ 是标准正态的分布函数与密度。故 $q_\rho(x)=x+\phi(x)/\Phi(x)$，门槛满足 $d_*(d_*+\phi(d_*)/\Phi(d_*))=1$，位于 $0.8$ 与 $0.9$ 之间，约为 $0.84$。如果直接照搬同波动强度布朗模型的门槛，会得到 $1$；均值回归使高读数的等待更难弥补折扣。

## 22.5 小结：求根负责挑阈值，验证负责排除其他停法

折扣调和方程先给首达的精确权重。阈值由碰线后的收益比值最大化得到，而全局验证仍需要候选盖住立即收益、边界处不留局部时项、停止区漂移为非正。与[上一章](21_diffusion_harmonic_coordinates_and_concave_majorants.md)不同，这里没有一个必须到边界交卷的有限区间，非负上界和折扣首达公式才允许把人为截断拿掉。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 对例 22.4 的参数，求从 $0$ 等到 $1$ 的期望折扣收益，并严证它小于最优值。给出用查正态表即可完成的数值表达。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 保持 $\theta,\sigma,\mu,\rho$ 不变，将收益基准 $K$ 改动。用隐函数法计算 $d_*'(K)$，证明在本模型中严格介于 $0$、$1$ 之间。解释 $d_*-K$ 因此怎样改变。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 奖励换成低读数 $(K-x)_+$，其他参数不变，用关于均值的反射求阈值和显式值函数。说明停止区在哪一侧。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 固定 $x<d$ 和模型参数，令 $\rho\downarrow0$。利用式 (22.1) 证明 $\psi_\rho(x)/\psi_\rho(d)\to1$，再从式 (22.2) 推出 OU 的上边界几乎必然能到达。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 当 $K<\mu$，验证最优门槛严格在 $(\theta\mu+\rho K)/(\theta+\rho)$ 右侧。若 $K\ge\mu$，这个下界是否提供比 $d_*>K$ 更强的信息？另用式 (22.3) 写一个严格上界。

</div>
