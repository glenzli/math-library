# 第四十八章　目标分布仍然准确，权重噪声却会让链停住多久

上一章说明伪边际算法能把正确的参数分布当作平稳边际。可是一次偶然的大权重会成为以后许多步的共同分母，即使参数本来易于采样，链也可能长时间留在原地。平均接受率只看一次提议，不能单独说明这种停顿多久。本章先量化普通独立伪边际的接受流量，再用平方差能量给谱隙界，最后用相关高斯种子说明「两次噪声之差」与「一次估计的噪声」为什么不同。

## 一步的流量与两种噪声分布

记精确参数 Metropolis 比为 $r(x,y)=f(y)q(y,x)/[f(x)q(x,y)]$，提议密度为零的方向无需计算，逆提议为零则令比为零。记 $Q_x$ 为在 $x$ 的原模拟权重分布；其均值为一。独立伪边际中，平稳旧权重的条件律是 $\overline Q_x(dw)=w Q_x(dw)$，候选权重按 $Q_y$ 独立产生。

**引理 48.1（接受流量的权重形式）。** 给定有正提议概率的 $x,y$，平稳旧权重与候选权重平均后，接受概率为
$$
\int\!\!\int\min(w,r(x,y)v)Q_x(dw)Q_y(dv)\le1\wedge r(x,y).
$$
若 $w,v$ 都不超过 $M$，逐点还满足
$$
\min(w,rv)\ge \frac{wv}{M}(1\wedge r).
$$

**证明。** 用旧权重的大小加权律乘接受概率，将 $w(1\wedge rv/w)$ 写成 $\min(w,rv)$，$w=0$ 对旧权重无贡献。取小值既不超过 $w$ 又不超过 $rv$，两者积分给上界。下界用 $w\ge wv/M$ 及 $rv\ge r wv/M$ 再取小值。这里的上界不是对任何给定旧权重的逐点接受概率，而是对正确的平稳权重条件律取平均。

## 有界权重控制停顿，大权重可消灭谱隙

对平稳可逆 Markov 核 $P$ 及其目标 $\nu$，记能量
$$
\mathcal E_P(H,H)=\frac12\int\nu(dz)P(z,dz')\,[H(z')-H(z)]^2.
$$
右谱隙指 $\inf \mathcal E_P(H,H)/\operatorname{Var}_\nu H$，取遍非恒定平方可积 $H$。它度量最慢方向上的能量，不要求链的特征值全非负，也不等同绝对谱隙。

**定理 48.2（有界权重的右谱隙比较）。** 精确参数核的右谱隙为 $\gamma>0$。记精确提议的总接受概率（包括同一点提议若存在）为
$$
a(x)=\int q(x,y)(1\wedge r(x,y))\,dy,\qquad a_*=\operatorname*{ess\,inf}_{x\sim\pi}a(x)>0.
$$
若独立伪边际的权重在 $\pi$ 几乎处处的参数上满足 $W\le M$，则扩展核右谱隙至少为 $\min(\gamma,a_*)/M$。

**证明。** 取扩展测试函数 $H(x,w)$，令 $\bar H(x)=\int H(x,w)\overline Q_x(dw)$、$v_H(x)=\operatorname{Var}_{\overline Q_x}H(x,W)$。记精确接受流量为 $J(dx,dy)=\pi(dx)q(x,y)(1\wedge r(x,y))\,dy$，这是对称测度。利用引理下界，扩展能量至少为下式的 $1/M$ 倍：
$$
\frac12\int J(dx,dy)
 \int\overline Q_x(dw)\,\overline Q_y(dv)\,[H(y,v)-H(x,w)]^2
   =\mathcal E_P(\bar H,\bar H)+\mathbb E_\pi[a(X)v_H(X)].
$$
等号因为两个权重按比较测度独立，积分内展开等于均值差平方加两侧方差；两侧方差在对称流量下贡献相等。参数核拒绝部分不影响均值差平方。再以 $\gamma$ 和 $a_*$ 分别界两项下方。由全方差公式，$\operatorname{Var}_{\widetilde\pi}H=\operatorname{Var}_\pi\bar H+\mathbb E_\pi v_H$，得到所述比值。

**命题 48.3（独立候选且无界权重的一种反面）。** 假定在提议支持上 $r(x,y)\le R_0<\infty$，且平稳权重 $\widetilde\pi(W>L)>0$ 对任意有限 $L$ 成立。则独立伪边际扩展核没有正的右谱隙。

**证明。** 给定 $w>L$，总接受率至多为 $R_0/w$：对候选 $v$ 用 $1\wedge rv/w\le R_0v/w$，每个候选参数下 $\mathbb E_{Q_y}v=1$。令 $A_L=\{(x,w):w>L\}$。离开该集合必须接受，故指标 $\mathbf 1_{A_L}$ 的能量由平稳流出率给出，不超过 $\widetilde\pi(A_L)R_0/L$。其方差为 $\widetilde\pi(A_L)(1-\widetilde\pi(A_L))$。比值随 $L\to\infty$ 趋零，因为权重有限几乎必然，尾概率趋零。右谱隙的下确界必为零。

这两条比较只适用于这里指定的提议和假设。无正谱隙不等于没有正确平稳分布，也不直接裁定某个具体函数的样本均值是否有中心极限定理。更广的比较可参阅 [Andrieu 与 Vihola](https://research-information.bris.ac.uk/en/publications/convergence-properties-of-pseudo-marginal-markov-chain-monte-carl/)。

## 相关高斯噪声：两次对数误差之差

**例 48.1（精确的平稳接受率）。** 在一个简化模型中，原始的对数权重 $Z=\log W$ 在各个参数下都服从 $N(-\sigma^2/2,\sigma^2)$，由共同种子产生。平稳旧权重在原分布上乘 $e^Z$，配平方可知 $Z$ 在链状态中服从 $N(+\sigma^2/2,\sigma^2)$。用第四十七章的可逆种子转移，在对数坐标上可写为
$$
Z'=m+\kappa(Z-m)+\sigma\sqrt{1-\kappa^2}\,\xi,\qquad
m=-\sigma^2/2,\quad \xi\sim N(0,1)\text{ 独立}.
$$
这里 $\kappa=0$ 是独立候选，$-1<\kappa<1$。给定参数提议精确比 $r>0$，两次对数误差之差 $Z'-Z$ 的平稳条件律为 $N(-t,2t)$，$t=(1-\kappa)\sigma^2$；由上式直接算均值与方差。若 $t>0$，令 $\ell=\log r$，则平均接受概率为
$$
\Phi\!\left(\frac{\ell-t}{\sqrt{2t}}\right)
+r\,\Phi\!\left(\frac{-\ell-t}{\sqrt{2t}}\right).
$$
其中 $\Phi$ 是标准正态分布函数。确实，将期望 $\mathbb E[1\wedge r e^{Z'-Z}]$ 按 $Z'-Z\ge-\ell$ 分成两段，第一段贡献第一个正态尾，第二段密度乘指数后变为均值 $+t$、方差 $2t$ 的正态密度，故得到第二项。$r=1$ 时简化为 $2\Phi(-\sqrt{t/2})$；$t=0$ 时直接取 $1\wedge r$。

正相关可以缩小新旧的差，却不保证扩展链比所有其他做法都快。极端地，种子完全不变时某些比值可精确抵消，但联合状态会被冻结在某一条种子截面。还要看计算代价、权重尾与所关心的查询，不能单靠接受率调参。

## 习题

<div data-mb-exercise="ch48-ex01">

在 $r=1$ 的某一提议边上，$Q_x=Q_y$ 都等概率取 $1/2,3/2$。计算平稳平均接受率，并解释为什么不该把普通旧权重分布直接与候选分布配对后平均比值。

</div>

<div data-mb-exercise="ch48-ex02">

两个参数目标等重，精确提议以 $3/4$ 保持参数，以 $1/4$ 切换，所有精确提议均接受，包含同一点提议。若独立伪边际权重上界 $M=3$，求定理 48.2 给出的谱隙下界。

</div>

<div data-mb-exercise="ch48-ex03">

参数固定为唯一一点，种子独立提议对数权重 $N(-1/2,1)$，接受仍按权重比。证明扩展权重链的右谱隙为零，尽管参数边际始终准确。

</div>

<div data-mb-exercise="ch48-ex04">

取例 48.1 中 $r=1,\sigma^2=2$。求独立提议和 $\kappa=3/4$ 时平均接受概率。再用一般 $r$ 的式子核对 $\alpha(r)=r\,\alpha(1/r)$。

</div>

<div data-mb-exercise="ch48-ex05">

两个等重参数总提议翻转，使用同一个非退化但有界的正权重函数 $w(u)$，并让种子核恒等，即永不改变 $u$。求参数提议接受率，证明扩展链的右谱隙为零。这是否违反定理 48.2？

</div>
