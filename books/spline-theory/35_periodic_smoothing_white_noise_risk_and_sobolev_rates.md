# 第三十五章　降噪究竟该选多宽的平滑核，怎样由函数光滑性决定误差速度

上章得到了连续周期平滑核。第三十三章已经指出，有效自由度随物理带宽而非格点数变化；在非参数估计中，还需要把噪声保留量与平滑损失的原信号能量放在一起。带宽越大，估计方差越小，但对高频的系统性偏差越大。本章在精确定义的周期 Gaussian 白噪声序列模型中证明这项偏差–方差取舍，并以一个独立的有限块试验给出估计风险的同阶下界。

## 35.1　白噪声是坐标模型，不是平方可积的随机数据

固定周期 $L$。取 $L^2(\mathbb T_L)$ 的实标准正交基
$$
 \phi_0=L^{-1/2},\quad
 \phi_{k,c}=(2/L)^{1/2}\cos(\omega_k x),\quad
 \phi_{k,s}=(2/L)^{1/2}\sin(\omega_k x),\qquad k\ge1 .
$$
记未知实 $f$ 的基系数为 $\theta_j$，下标 $j=0$ 或 $(k,c),(k,s)$，记相应频率的绝对值为 $\nu_j$（常数取零）。定义观测为
$$
 Y_j=\theta_j+\varepsilon Z_j,\qquad
 Z_j\ \overset{\mathrm{iid}}{\sim}\ N(0,1),
 \qquad 0<\varepsilon<1 .
 \tag{35.1}
$$
这是一族独立坐标；无限白噪声几乎必然不是 $L^2$ 函数，不能将它直接代入 (34.1) 的平方损失。可通过逐坐标应用上章乘子定义估计者 $\widehat f_b$：
$$
 \widehat\theta_{b,j}=(1+(b\nu_j)^{2q})^{-1}Y_j
                      =g_b(\nu_j)Y_j .
 \tag{35.2}
$$

**定理 35.1（精确积分平方风险）。** 对任意确定的 $f\in L^2(\mathbb T_L)$，估计者 (35.2) 定义几乎必然具有有限 $L^2$ 范数的随机函数，且
$$
 \mathbb E_f\|\widehat f_b-f\|_2^2
  =\sum_j(1-g_b(\nu_j))^2\theta_j^2
                  +\varepsilon^2\sum_{k\in\mathbb Z}g_b(\omega_k)^2 .
 \tag{35.3}
$$
第一项为平方偏差，第二项为积分方差。对固定 $q,L$，当 $b\downarrow0$，
$$
 b\sum_{k\in\mathbb Z}g_b(\omega_k)^2
       \longrightarrow \frac L{2\pi}C_{q,2},
 \qquad C_{q,2}=\int_{\mathbb R}(1+u^{2q})^{-2}\,du .
 \tag{35.4}
$$

**证明。** 先对有限个正交坐标展开 $(g_bY_j-\theta_j)^2$ 取期望，线性项因噪声零均值而消失，噪声平方的期望为一。两个序列的系数和均有限：平方偏差由 $\sum_j\theta_j^2<\infty$ 控制，而 $\sum_jg_b(\nu_j)^2$ 的尾项为 $O(k^{-4q})$。用单调收敛定理取极限，得到 (35.3)；有限期望的非负平方和几乎必然有限，故系数定义 $L^2$ 函数。频率正负的两个复基坐标对应实基的两个方向，因而方差谱和等于 (35.3) 中对整数 $k$ 的和。

令 $\Delta=2\pi b/L$。$u\mapsto (1+u^{2q})^{-2}$ 连续、偶且在正半轴递减、可积。区间有限部分的 $\Delta$ 倍谱和趋向其积分，尾部用正半轴递减函数的积分界统一控制；遂得到全实线 Riemann 和极限 (35.4)。$\square$

若记 $C_{q,1}=\int_{\mathbb R}(1+u^{2q})^{-1}du$，二者有简单的精确关系
$$
 C_{q,2}=\left(1-\frac1{2q}\right)C_{q,1}.
 \tag{35.5}
$$
因为对正半轴，$[u/(1+u^{2q})]'=(1+u^{2q})^{-1}-2qu^{2q}(1+u^{2q})^{-2}$。其积分为零（原点和无穷远端值均零）；并且 $u^{2q}/(1+u^{2q})^2=(1+u^{2q})^{-1}-(1+u^{2q})^{-2}$。移项，再由偶性扩展到整线得到 (35.5)。这是连续模型中方差与有效自由度的比例，而不是有限样本误差的精确替代。

## 35.2　带宽随先验光滑阶数而选择

给 $s>0,R>0$，定义周期 Sobolev 球（只约束非恒定部分）
$$
 \mathcal H_s(R)=\left\{f\in L^2:
         \sum_{j\ne0}\nu_j^{2s}\theta_j^2\le R^2\right\}.
 \tag{35.6}
$$
平均值可以任意；平滑保持平均，故平方偏差对此无影响。这里 $s$ 不必为整数，定义使用频率权。

**定理 35.2（带宽平衡）。** 若 $0<s\le 2q$，则所有 $f\in\mathcal H_s(R)$ 都满足
$$
 \mathbb E_f\|\widehat f_b-f\|_2^2
    \le R^2 b^{2s}+\varepsilon^2(1+C/b),\qquad
 C=L C_{q,2}/(2\pi).
 \tag{35.7}
$$
因此取 $b=\varepsilon^{2/(2s+1)}$（$q,L,R,s$ 固定），有
$$
 \sup_{f\in\mathcal H_s(R)}\mathbb E_f\|\widehat f_b-f\|_2^2
 \le C'\varepsilon^{4s/(2s+1)}
 \tag{35.8}
$$
其中常数不依赖 $\varepsilon$。

**证明。** 对 $t=b\nu>0$，
$$
 \frac{(1-(1+t^{2q})^{-1})^2}{t^{2s}}
       =\frac{t^{4q-2s}}{(1+t^{2q})^2}\le1 .
$$
当 $0<t\le1$，用 $4q-2s\ge0$；当 $t\ge1$，分母至少 $t^{4q}$，得上界 $t^{-2s}\le1$。常数模态的平方偏差为零，于是 (35.3) 的第一项至多 $b^{2s}R^2$。对第二项，正半轴函数的递减性给
$$
 \sum_{k\in\mathbb Z}g_b(\omega_k)^2
 \le 1+2\int_0^\infty(1+(2\pi b x/L)^{2q})^{-2}dx
 =1+C/b.
$$
代入所取带宽，前两项带宽幂次分别为 $\varepsilon^{4s/(2s+1)}$ 与 $\varepsilon^{2-2/(2s+1)}$，相等。额外的常数模态方差 $\varepsilon^2$ 也不超过该阶（$\varepsilon<1$）。$\square$

如果 $s>2q$，不能仍以 $b^{2s}$ 约束整个平方偏差。取一个固定非零频率的单模态 $f$，其非零系数为 $\theta$，那么当 $b\downarrow0$ 时，
$$
 (1-g_b(\nu))^2\theta^2 \sim b^{4q}\nu^{4q}\theta^2.
$$
此项不可能由 $C b^{2s}$ 在所有小 $b$ 下控制。更光滑的函数并不自动带来任意高阶的平滑偏差衰减；这里的乘子本身存在阶数饱和。

## 35.3　同阶下界不是从平滑公式自身推出的

现在比较所有可能的估计方法，不仅是 (35.2)。估计者只能使用观测坐标 (35.1)，以平方 $L^2$ 风险度量。我们的目标是证明 (35.8) 的幂次无法通过换用其它方法改进（固定的光滑性类别下）。

**定理 35.3（有限频率块的估计下界）。** 固定 $s>0,R,L>0$，存在 $c>0,\varepsilon_0>0$，使得对 $0<\varepsilon\le\varepsilon_0$，
$$
 \inf_{\widetilde f}\ \sup_{f\in\mathcal H_s(R)}
   \mathbb E_f\|\widetilde f-f\|_2^2
 \ge c\,\varepsilon^{4s/(2s+1)} .
 \tag{35.9}
$$
因此对 $0<s\le2q$，定理35.2的平滑估计者达到该风险的最优量级。

**证明。** 取一个整数 $m=\lfloor\varepsilon^{-2/(2s+1)}\rfloor$，小 $\varepsilon$ 时 $m\ge1$ 且 $m$ 与 $\varepsilon^{-2/(2s+1)}$ 相差至多常数倍。只使用余弦模态 $k=m,m+1,\ldots,2m-1$，给每个系数独立选择符号 $\eta_k=\pm1$ 并置
$$
 \theta_{k,c}=\eta_k d_m,\qquad d_m=\kappa m^{-s-1/2}.
$$
其它系数全为零。每个符号向量均给一个球内函数，只要 $\kappa>0$ 足够小，因为
$$
 \sum_{k=m}^{2m-1}\omega_k^{2s}d_m^2
 \le (4\pi m/L)^{2s}\,m\,\kappa^2 m^{-2s-1}
 =\kappa^2(4\pi/L)^{2s}\le R^2 .
$$

令这 $m$ 个符号独立等概率作为一个有限先验。对应每个坐标的观测为 $Y_{k,c}=\eta_k d_m+\varepsilon Z_{k,c}$。因为先验与噪声均独立，其余坐标与这一符号及其自身观测独立。故对任意使用全部观测的符号判别，均不能比比较 $Y_{k,c}$ 与零的二元等先验检验有更低误判率：两种正态密度的似然比为 $\exp(2d_mY_{k,c}/\varepsilon^2)$，逐观测点选较大后验概率即最小化误判。最优错误概率为 $\Phi(-d_m/\varepsilon)$，其中 $\Phi$ 为标准正态分布函数。

任意估计者 $\widetilde f$ 的该方向投影 $\widetilde\theta_{k,c}$ 给一个符号判别（零时任取固定符号）；若符号判断错误，则对应平方系数误差至少 $d_m^2$。由 Parseval 不等式和对有限先验平均，平方风险不小于
$$
 m d_m^2\Phi(-d_m/\varepsilon).
$$
对于充分小 $\varepsilon$，$m\ge \varepsilon^{-2/(2s+1)}/2$，故 $d_m/\varepsilon\le\kappa 2^{s+1/2}$，于是正态尾概率有与 $\varepsilon$ 无关的严格正下界。而 $m d_m^2=\kappa^2m^{-2s}\ge\kappa^2\varepsilon^{4s/(2s+1)}$。球内最大风险至少等于这个有限先验的平均风险，对任意估计者皆如此，取下确界得到 (35.9)。$\square$

这个下界刻画特定白噪声坐标模型和 Sobolev 类的最坏积分误差，不涉及数据点恰好布在某个网格的离散实验。若要把它用于原先的 P 样条有限采样问题，还必须说明离散噪声方差、网格权以及连续噪声强度 $\varepsilon$ 的具体对应，以及平滑带宽是否被网格充分分辨。

## 习题

<div data-mb-exercise="ch35-ex01">

**35.1　逐项计算一个基本风险。** 设 $q=1,L=2\pi,b=1$，真实 $f$ 只有 $\theta_0=2,\theta_{1,c}=3$ 两个非零系数。写出 (35.3) 的平方偏差和方差，保留后者的收敛级数。

</div>

<div data-mb-exercise="ch35-ex02">

**35.2　一阶平滑的方差常数。** 计算 $C_{1,1},C_{1,2}$，给出 $b\downarrow0$ 时白噪声积分方差的主项。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3　显式平衡常数。** 最小化 $A b^{2s}+\varepsilon^2C/b$（$A,C,s>0$），求唯一最优 $b$，写出最优值，并与 (35.8) 的幂次比较。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4　平滑偏差的饱和条件。** 取 $f=\theta\phi_{1,c}$，其中 $\theta\ne0$。证明对于 $q=1$、$s>2$，不存在与 $b$ 无关的有限 $A$ 使其平方偏差在所有 $0<b<1$ 上不超过 $A b^{2s}$。

</div>

<div data-mb-exercise="ch35-ex05">

**35.5　单模态先验的风险界。** 设未知实系数取 $\pm d$ 各半，观测 $Y=\theta+\varepsilon Z$。证明误判风险的最优阈值为零，且任意实估计值的先验平均平方风险至少 $d^2\Phi(-d/\varepsilon)$。指出该下界为什么不必是最优的平方损失精确值。

</div>

[查看本章题解](SOLUTIONS.md#第三十五章)
