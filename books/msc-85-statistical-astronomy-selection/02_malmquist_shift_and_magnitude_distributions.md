# 第二章　同一总体的星等均值，为什么在目录中偏亮

一个空间均匀的总体可以在每个位置有完全相同的绝对星等分布。做视星等限制时，亮天体却能从更大的空间范围进入目录，即使距离和星等都测得准确，目录中的均值也会改变。如果原来的绝对星等是正态分布，体积带来的指数权重恰好只平移均值。这给出一种可以逐步算清的 Malmquist 偏移。

## 2.1　目标分布与入选分布

沿用[第一章](01_flux_limits_visible_volume_and_counts.md)的静态欧氏模型、固定天区、无消光和无测量误差。先设径向范围无外边界，目录采用 $m\le m_{\mathrm{lim}}$ 的完全入选规则。令 $p(M)$ 为总体的绝对星等概率密度，空间各处相同，$n_0>0$ 为总数密度。因此 $n_0p(M)\,\mathrm dM$ 是每单位体积内星等落在 $\mathrm dM$ 的天体数期望。

定义入选分布为入选天体在各星等区间的期望计数测度，除以整个目录的期望计数。如果该分母有限且正，第一章的可见体积公式给

$$
p_{\mathrm{obs}}(M)
=\frac{p(M)V_{\max}(M)}
{\int_{\mathbb R}p(s)V_{\max}(s)\,\mathrm ds}.
\tag{2.1}
$$

这一定义比较的是总体的单位体积分布和目录中各星等的相对计数。若对一个给定的有限观测窗采用第三章的 Poisson 模型，(2.1) 也是给定非零目录个数时任取一个入选天体的星等分布。

记 $a=\tfrac35\ln 10>0$，星等以 mag 表示。由 (1.4)，$V_{\max}(M)=V_0e^{-aM}$，共同的比例 $V_0$ 在分子分母中消去。因此有

$$
p_{\mathrm{obs}}(M)=
\frac{e^{-aM}p(M)}{\int_{\mathbb R}e^{-as}p(s)\,\mathrm ds}.
\tag{2.2}
$$

这称为用 $e^{-aM}$ 对分布做**指数倾斜**。只要几何和空间总体满足本节假设，$m_{\mathrm{lim}}$ 改变的是整体计数尺度 $V_0$，而归一化后的权重 (2.2) 保持原形。

## 2.2　正态分布只平移均值

**定理 2.1（均匀无外界模型的 Malmquist 偏移）。** 若总体绝对星等 $M\sim N(M_0,\sigma^2)$，其中 $M_0\in\mathbb R$、$\sigma>0$，则 (2.2) 的归一化常数有限且正，入选分布为

$$
M_{\mathrm{obs}}\sim N(M_0-a\sigma^2,\sigma^2),\qquad
\mathbb E_{\mathrm{obs}}M-\mathbb E_{\mathrm{target}}M
=-\frac35(\ln10)\sigma^2 .
\tag{2.3}
$$

**证明。** 将正态密度和权重的指数合并，并配方，

$$
-\frac{(M-M_0)^2}{2\sigma^2}-aM
=-\frac{(M-(M_0-a\sigma^2))^2}{2\sigma^2}
 -aM_0+\frac{a^2\sigma^2}{2}.
$$

所以 $\int e^{-aM}p(M)\,\mathrm dM=e^{-aM_0+a^2\sigma^2/2}$。除以这个常数后只剩方差 $\sigma^2$ 的正态密度，均值为 $M_0-a\sigma^2$。$\square$

例如在合成模型中取 $M_0=5$、$\sigma=0.5$。均值偏移为 $-(3/20)\ln 10\approx-0.3454$ mag，故入选均值约为 $4.6546$。绝对星等数值较小表示光度较大，所以目录均值偏向较亮的一侧。若总体方差变小，偏移随方差缩小。关于古典偏移及其与定距离条件偏移的区别，可参见 [Butkevich、Berdyugin 与 Teerikorpi，2005，§§2–3](https://academic.oup.com/mnras/article/362/1/321/1343705)。

## 2.3　固定距离和限制空间范围会改变权重

先固定一个距离 $r>0$。此时视星等阈值等价于

$$
M\le c(r)=m_{\mathrm{lim}}-5\log_{10}(r/r_0).
$$

所以这里的入选分布是正态分布按 $c(r)$ 作单侧截断。令 $\phi_{\rm N}$、$\Phi_{\rm N}$ 分别为标准正态的密度和分布函数，设 $\zeta=(c(r)-M_0)/\sigma$。标准化后求一阶截断矩，有

$$
\int_{-\infty}^{\zeta}u\,\phi_{\rm N}(u)\,\mathrm du
=-\phi_{\rm N}(\zeta),
$$

因为 $\phi_{\rm N}'(u)=-u\phi_{\rm N}(u)$ 且密度在左无穷远趋于零。因此在这个距离且已入选的条件下，绝对星等均值变为

$$
M_0-\sigma\frac{\phi_{\rm N}(\zeta)}{\Phi_{\rm N}(\zeta)} .
\tag{2.4}
$$

对有限的 $\zeta$，分母严格为正。公式 (2.4) 显示偏移随距离的截断位置而变化；公式 (2.3) 则把所有距离按可见体积加总。

再考虑整个目录仍用星等上限，但另有空间外边界 $R<\infty$。定义 $M_c=m_{\mathrm{lim}}-5\log_{10}(R/r_0)$。把整个天区到 $R$ 的体积作为单位，则入选体积权重为

$$
w_R(M)=
\begin{cases}
1,& M\le M_c,\\
e^{-a(M-M_c)},& M>M_c.
\end{cases}
\tag{2.5}
$$

亮于 $M_c$ 的天体都能在整块空间内被看到。因此它们的入选密度与目标密度的比在亮端是常数，但在暗端继续按指数下降。对正态 $p$，这条分段权重的右、左导数在 $M_c$ 不相同，而 $p(M_c)>0$，归一后的密度在该点也有导数跳变。所以这个有限体积的入选分布已不再是 (2.3) 的单一正态。

入选分布描述目录中各种绝对星等各占多少。若要从目录反求总体中每种天体的空间数密度，还需要使用计数本身及每个对象对应的体积。[第三章](03_poisson_catalogs_and_inverse_visible_volume.md) 将给出一种在均匀模型下可精确核对的校正。

## 习题

<div data-mb-exercise="recover-target-normal-mean">

**2.1　从入选均值反推总体均值。** 在定理 2.1 的条件下，取 $\sigma=1$ mag，已知入选分布的均值为 $-18.4$ mag。求目标分布的均值，并说明视星等上限在这个计算中起什么作用。

</div>

<div data-mb-exercise="normal-mixture-volume-reweighting">

**2.2　两个正态群的相对权重。** 两类天体在目标总体的比例各为 $1/2$，绝对星等分别服从 $N(0,0.2^2)$ 与 $N(1,0.8^2)$。在定理 2.1 的几何与选择条件下，求入选总体中两类的比例之比，以及各自在入选后的均值。

</div>

<div data-mb-exercise="normal-half-truncation-at-fixed-distance">

**2.3　截在总体的均值处。** 固定距离，使 $c(r)=M_0$，即 (2.4) 中的 $\zeta=0$。求入选后的绝对星等均值与方差。

</div>

<div data-mb-exercise="finite-volume-bright-fraction">

**2.4　带外边界时的亮端比例。** 在 (2.5) 的模型中取总体 $N(M_0,\sigma^2)$。用标准正态分布函数写出入选目录中的 $M\le M_c$ 的比例。将积分在 $M_c$ 处分开，再处理暗端的指数权重。

</div>

<div data-mb-exercise="volume-tilt-luminosity-mean-ratio">

**2.5　按光度而不是星等报告均值。** 在定理 2.1 的条件下，给定参考光度 $L_{\mathrm{ref}}>0$ 和对应绝对星等 $M_{\mathrm{ref}}$，由定义有 $\ln(L/L_{\mathrm{ref}})=-(2/5)(\ln 10)(M-M_{\mathrm{ref}})$。求入选分布和目标分布的平均光度之比。

</div>

[查看习题解答](SOLUTIONS.md#第二章)
