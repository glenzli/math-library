# 第三十一章　大排队系统有了放弃，为什么排队常见却很少退出

当服务窗口很多，人员配置只比平均负荷差一小截时，瞬时队列仍常把最后的窗口占满。但队伍在一个很大的系统里消化得也快：许多人要等一下，并不意味着许多人等到失去耐心。没有放弃的多服务台模型只在配置有余量时有平稳分布；[上一章](30_erlang_a_stationarity_and_tagged_abandonment.md)的耐心时钟使欠配置时也能平稳。本章由精确的平稳权重直接推出两侧密度和放弃比例的缩放规律。

## 31.1 从门口向两端数平稳比值

固定 $\mu,\theta>0$、$\beta\in\mathbb R$，对足够大的整数 $s$ 令
$$
 \lambda_s=\mu(s-\beta\sqrt s),\qquad
 Z_s=(N_s-s)/\sqrt s,\qquad \delta=\theta/\mu .
$$
$N_s$ 指平稳人数，正的 $Z_s$ 表示队伍，负值表示空闲窗口。$\beta$ 正负分别表示余量与欠配，$\delta$ 比较等待者与服务台时钟速率。记 $q_s=1-\beta/\sqrt s$。由相邻平衡，若 $\ell\ge0$，以及 $0\le j\le s$，则
$$
 \frac{\pi_{s+\ell}}{\pi_s}
   =q_s^\ell\prod_{i=1}^{\ell}(1+\delta i/s)^{-1},\qquad
 \frac{\pi_{s-j}}{\pi_s}
   =q_s^{-j}\prod_{i=0}^{j-1}(1-i/s).
\tag{31.1}
$$
第一式的逐步退出增长来自放弃，第二式的增长回到全忙之前的服务完成率。在状态 $s$ 两式都是一，正向和负向没有另外选择两个独立归一常数。

**定理 31.1（平方根尺度的平稳密度）。** $Z_s$ 分布收敛到具有如下密度的 $Z$，且所有固定正阶绝对矩收敛：
$$
 f_\beta(x)=C_\beta
 \begin{cases}
   e^{-\beta x-x^2/2}, & x\le0,\\
   e^{-\beta x-\delta x^2/2}, & x>0,
 \end{cases}
$$
其中 $C_\beta$ 由在全实线上积分为一决定。特别地，极限在零点没有点质量，$\sqrt s\,\pi_s\to C_\beta$。

**证明。** 对固定紧区间，(31.1) 在 $x=\ell/\sqrt s$ 或 $x=-j/\sqrt s$ 处的对数分别一致趋向 $-\beta x-\delta x^2/2$ 与 $-\beta x-x^2/2$。例如在正侧，$\ell\log q_s=-\beta x+O(s^{-1/2})$，$\sum_{i\le\ell}\log(1+\delta i/s)=\delta\ell(\ell+1)/(2s)+O(s^{-1/2})$；负侧用 $-\log q_s$ 和 $\log(1-i/s)=-i/s+O(i^2/s^2)$ 类似得到。

为取归一化与矩，还须管住紧集外的权重。负侧用 $\log(1-y)\le-y$，权重至多 $\exp(D|x|-x^2/2)$，其中 $D$ 可取足够大的固定常数（吸收 $j/(2s)$ 与 $q_s$ 的项）。正侧 $0\le\ell\le s$ 时用 $\log(1+\delta y)\ge y\log(1+\delta)$ 对 $y\in[0,1]$，权重至多 $\exp(D x-\log(1+\delta)x^2/2)$。当 $\ell>s$，相邻权重比 $\le q_s/(1+\delta)$，最终被某个固定 $q<1$ 控制；在 $\ell=s$ 处已有 $e^{D\sqrt s-cs}$ 的上界，所以再乘任意固定的 $|x|^p$ 并求尾段和，仍趋零。前两个包络乘任意固定幂在半轴上可积，且远尾最终单调下降，用积分上界可使格距 $1/\sqrt s$ 的尾段 Riemann 和统一小。由此乘格距、归一化、再取极限，同时得到弱极限和绝对矩极限；归一关系给出 $\sqrt s\,\pi_s$ 的极限。正侧的二次衰减允许任意固定 $\beta$，包括 $\beta\le0$。

## 31.2 局部随机动向与同一条零通量曲线

取试验函数 $\varphi$ 为有三阶连续导数且紧支撑的函数。把生灭跃迁的尺寸改写为 $s^{-1/2}$，其生成元在固定紧集的格点上一致趋于
$$
 \mathcal L\varphi(x)
 =\mu\varphi''(x)
   +[-\mu\beta-\mu(x\wedge0)-\theta x^+]\varphi'(x).
$$
这是因为格点 $x$ 对应的总死亡率恰为 $\mu s+\sqrt s[\mu(x\wedge0)+\theta x^+]$，上线率是 $\lambda_s$；差除以 $\sqrt s$ 给漂移，和除以 $2s$ 给 $\mu$，三阶余项为 $O(s^{-1/2})$。极限漂移的负半边斜率为 $-\mu$，正半边为 $-\theta$。上面的 $f_\beta$ 满足零通量关系 $\mu f_\beta'= [-\mu\beta-\mu(x\wedge0)-\theta x^+]f_\beta$，可直接核对，并在零处连续。这里用平稳比值证明的是平稳缩放极限，局部生成元只解释其形状，没有单凭生成元就断言整条轨迹收敛。没有放弃的对照在[第二十九章](29_halfin_whitt_diffusion_and_invariant_law.md)。

## 31.3 正在等的比例不等于等到放弃的比例

**推论 31.2（延迟、等待、放弃的三个尺度）。** 令 $p_{{\rm del},s}$ 为典型到达者遇到至少 $s$ 人的概率，$p_{{\rm ab},s}$ 为放弃概率，$W_{q,s}$ 为所有到达者的等待时间，则
$$
 p_{{\rm del},s}\longrightarrow\Pr(Z>0),\qquad
 \sqrt s\,p_{{\rm ab},s}\longrightarrow\delta E Z^+,\qquad
 \sqrt s\,E W_{q,s}\longrightarrow E Z^+/\mu .
$$
延迟概率趋于正数，但放弃比例与平均等待同为 $s^{-1/2}$ 量级（等待用时间单位、放弃是无量纲量）。

**证明。** Poisson 到达观察给 $p_{{\rm del},s}=\Pr(Z_s\ge0)$；极限在零无原子，得首式。由上一章守恒，
$$
 \sqrt s\,p_{{\rm ab},s}
  =\frac{\theta s}{\lambda_s}E Z_s^+,\qquad
 \sqrt s\,E W_{q,s}=\frac{s}{\lambda_s}E Z_s^+ .
$$
定理 31.1 的尾段估计给正部期望收敛，且 $\lambda_s/s\to\mu$，便得两式。两侧密度处处为正，故延迟概率、正部期望都不是零；系统人数可能常到门口，排队者仍只等待很短时间。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1（两边曲率合在一起）。** 取 $\theta=\mu$。由有限系统的平稳分布独立推出 $Z_s\Rightarrow N(-\beta,1)$，并核对定理 31.1 给出的密度和延迟概率。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2（满负荷，不等于一半概率等待）。** 设 $\beta=0$、$\delta=4$。求归一常数、极限延迟概率、$E Z^+$ 以及 $\sqrt s\,p_{{\rm ab},s}$ 的极限值。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3（欠配时，最可能的规模在队列一侧）。** 设 $\beta<0$。求极限密度的唯一众数，解释为何它不是零；再对 $\beta\ge0$ 找到众数。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4（让耐心时钟慢下来）。** 保持 $\beta$ 固定，令极限密度中的 $\delta\downarrow0$。对 $\beta>0$ 求归一化后的极限密度；对 $\beta\le0$ 说明为何这一族概率不再紧。这里先取服务台数极限，再令 $\delta$ 变化。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5（不显式积分一阶矩，也能算放弃）。** 对右半轴的密度做一次分部积分，证明
$\delta E Z^+=C_\beta-\beta\Pr(Z>0)$。在 $\beta=0$ 时核对练习 31.2 的值，并说明 $\beta<0$ 时右式为何仍为正。

</div>
