# 第一百三十一章 幂速率 Bernoulli 能量的倾斜波动、中心极限定理与大偏差

第130章用指数倾斜把加权 Bernoulli 热迹与谱计数连接起来，已经说明短时间下倾斜能量相对其均值集中。本章进一步求出波动方差的精确首项，并证明中心极限定理。对于超过中心波动尺度的偏差，利用同一族倾斜概率还可以直接得到明确的大偏差速率函数。

## 131.1 独立坐标与统一矩估计

固定 $\gamma>0$、$\kappa=1/\gamma$，记 $a_i=i^\gamma$。沿用第130章有限子集的倾斜分布

$$
\mathbb P_t(S)=\frac{e^{-t\sum_{i\in S}a_i}}{Z(t)},\qquad
Z(t)=\prod_{i\ge1}(1+e^{-ta_i}).
$$

相应的指示变量 $\xi_i=1_{\{i\in S\}}$ 独立 Bernoulli，参数 $p_i=(1+e^{ta_i})^{-1}$。记

$$
X_t=\sum_i a_i\xi_i,\qquad m_t=\mathbb E_t X_t,\qquad
V_t=\operatorname{Var}_t X_t.
$$

当 $t>0$，每个固定阶矩的相关级数均有限，由 $p_i\le e^{-ta_i}$ 及 $a_i$ 的幂增长可知。第130章已严格证明均值及方差的求和公式。下面用统一的 Riemann 和方法计算波动规模。令 $h=t^\kappa$，则 $ta_i=(hi)^\gamma$。对固定整数 $r\ge1$，有

$$
\sum_i a_i^r p_i=t^{-r}\sum_i
\frac{(hi)^{r\gamma}}{1+e^{(hi)^\gamma}}
=O(t^{-r-\kappa}).
$$

这是因为乘以网格长度 $h$ 后得到连续可积函数的 Riemann 和，尾部由最终单调递减且可积的 $(hi)^{r\gamma}e^{-(hi)^\gamma}$ 控制；先截断有限区间再让区间增大即可证明。类似地，对参数 $p_i(1-p_i)$ 的和也可作该估计。

尤其中三阶绝对中心矩满足

$$
\mathbb E_t|a_i(\xi_i-p_i)|^3
=a_i^3 p_i(1-p_i)\big((1-p_i)^2+p_i^2\big)
\le a_i^3p_i .
$$

故其总和 $B_t=\sum_i\mathbb E_t|a_i(\xi_i-p_i)|^3=O(t^{-\kappa-3})$。

## 131.2 方差首项与热迹导数

记

$$
C=C_\gamma=\int_0^\infty F(x)\,dx,\qquad
F(x)=\log(1+e^{-x^\gamma}).
$$

第130章证明 $\log Z(t)\sim Ct^{-\kappa}$ 与 $m_t\sim\kappa C t^{-\kappa-1}$。对于方差，Riemann 和得到

$$
t^{\kappa+2}V_t\longrightarrow
\int_0^\infty x^{2\gamma}\frac{e^{x^\gamma}}{(1+e^{x^\gamma})^2}dx .
$$

令 $P(x)=(1+e^{x^\gamma})^{-1}$。由于 $P'(x)=-\gamma x^{\gamma-1}P(x)(1-P(x))$，上式积分等于

$$
-\kappa\int_0^\infty x^{\gamma+1}P'(x)dx
=\kappa(\gamma+1)\int_0^\infty x^\gamma P(x)dx
=\kappa(\kappa+1)C.
$$

最后一步用 $\int x^\gamma P(x)dx=\kappa C$（第130章）；分部积分的边界项 $x^{\gamma+1}P(x)$ 在两端均趋零。故

$$
\boxed{V_t\sim\kappa(\kappa+1)C\,t^{-\kappa-2}.}
$$

这也验证了热迹的统计力学导数公式

$$
m_t=-(\log Z)'(t),\qquad V_t=(\log Z)''(t).
$$

导数可逐项进行：任何远离零的紧时间区间上，相关导数由 $a_i^r e^{-t_0a_i}$ 型可求和序列控制。这里方差渐近是由实际级数的换元计算证明的，而非直接把 $\log Z(t)\sim Ct^{-\kappa}$ 对 $t$ 微分两次；一般渐近关系并不保证其导数有相应渐近。

## 131.3 中心波动的 Gaussian 极限

定义归一化中心变量

$$
Y_t=\frac{X_t-m_t}{\sqrt{V_t}},\qquad
Y_{i,t}=\frac{a_i(\xi_i-p_i)}{\sqrt{V_t}}.
$$

固定 $t$，中心级数在 $L^2$ 收敛：独立中心变量的部分尾平方范数等于尾方差和，而总方差有限；能量和本身几乎处处只有有限个非零指标，故该中心级数的极限确为 $Y_t$。现有

$$
\sum_i \mathbb E_t Y_{i,t}^2=1,\qquad
\sum_i\mathbb E_t|Y_{i,t}|^3
=\frac{B_t}{V_t^{3/2}}=O(t^{\kappa/2})\longrightarrow0 .
$$

为明确处理无穷独立三角阵列，给出直接特征函数证明。固定实 $u$，利用 $|e^{iz}-1-iz+z^2/2|\le |z|^3/6$ 对实 $z$ 成立（积分型 Taylor 余项），有

$$
\mathbb E_t e^{iuY_{i,t}}=1+d_{i,t},\quad
d_{i,t}=-\frac{u^2}{2}\mathbb E_tY_{i,t}^2+R_{i,t},
\quad |R_{i,t}|\le\frac{|u|^3}{6}\mathbb E_t|Y_{i,t}|^3.
$$

因此 $\sum_i d_{i,t}\to-u^2/2$，且 $\sum_i|d_{i,t}|$ 对充分小 $t$ 一致有界。并且由 Hölder，最大单项方差不超过最大单项三阶绝对矩的 $2/3$ 次幂，故 $\sup_i|d_{i,t}|\to0$。当这些模长均小于 $1/2$，可选择 $1+d$ 附近的对数展开，误差满足 $|\log(1+d)-d|\le C|d|^2$。求和的总误差

$$
\sum_i|d_{i,t}|^2
\le \sup_i|d_{i,t}|\sum_i|d_{i,t}|\longrightarrow0.
$$

由独立性，归一化部分和的特征函数为有限乘积；取无穷极限合法，因为部分和在 $L^2$ 收敛，特征函数也收敛。于是

$$
\mathbb E_t e^{iuY_t}
=\exp\left(\sum_i\log(1+d_{i,t})\right)
\longrightarrow e^{-u^2/2}.
$$

使用标准的 Lévy 特征函数连续性定理（极限是标准正态的特征函数，并在零处连续），得到

$$
\boxed{\frac{X_t-m_t}{\sqrt{\kappa(\kappa+1)C\,t^{-\kappa-2}}}
\ \Longrightarrow\ N(0,1)\qquad(t\downarrow0).}
$$

分母替换由方差渐近和 Slutsky 定理成立。这里没有把弱收敛误读为某个格点恰好出现的概率的渐近；要得到后者还需局部极限定理。

## 131.4 更大偏差的对数生成函数

设缩放能量 $W_t=t^{\kappa+1}X_t$，其中心趋于 $\kappa C$。用速度 $v_t=t^{-\kappa}$ 研究其大偏差。由指数倾斜的概率定义，对于任意实 $u<1$，

$$
\mathbb E_t e^{v_t uW_t}=\mathbb E_t e^{utX_t}
=\frac{Z((1-u)t)}{Z(t)} .
$$

所以由热迹对数渐近，

$$
\lim_{t\downarrow0}v_t^{-1}\log\mathbb E_t e^{v_t uW_t}
=\Lambda(u)=C((1-u)^{-\kappa}-1).
$$

当 $u\ge1$ 时原期望无穷：在有限子集上求和的权重变成 $e^{(u-1)tX}$，即使仅取单点集合已发散。对 $w>0$，求 $\sup_{u<1}(uw-\Lambda(u))$。导数条件 $w=\kappa C(1-u)^{-\kappa-1}$ 唯一确定 $1-u=(\kappa C/w)^{1/(\kappa+1)}$；由于 $\Lambda$ 严格凸，此处为最大值。化简得到

$$
I(w)=w+C-(\kappa+1)C^{1/(\kappa+1)}
\kappa^{-\kappa/(\kappa+1)}w^{\kappa/(\kappa+1)} .
$$

当 $w=0$，令 $u\to-\infty$ 得 $I(0)=C$，与上述公式从右连续的极限相同；当 $w<0$，同样令 $u\to-\infty$ 得 $I(w)=+\infty$。这个函数非负，在 $w=\kappa C$ 处恰为零，并在正无穷趋向无穷。下一节将不依赖一般大偏差定理，直接证明它确实是速率函数。

## 131.5 直接的开闭集大偏差证明

目标是：对实开集 $O$、实闭集 $F_0$，

$$
\begin{aligned}
\liminf_{t\downarrow0}v_t^{-1}\log\mathbb P_t(W_t\in O)
&\ge-\inf_{w\in O}I(w),\\
\limsup_{t\downarrow0}v_t^{-1}\log\mathbb P_t(W_t\in F_0)
&\le-\inf_{w\in F_0}I(w).
\end{aligned}
$$

约定空集下确界为正无穷，零概率的对数为负无穷。

先证明上界。固定 $w\ge0$ 和半径 $\delta>0$，对于任意 $u<1$，若 $|W_t-w|<\delta$，则 $uW_t\ge uw-|u|\delta$。故指数 Markov 给

$$
\limsup v_t^{-1}\log\mathbb P_t(|W_t-w|<\delta)
\le -uw+|u|\delta+\Lambda(u).
$$

给定误差 $\varepsilon>0$，从上节 Legendre 公式选择 $u$ 使 $uw-\Lambda(u)\ge I(w)-\varepsilon$，再取 $\delta$ 足够小使 $|u|\delta\le\varepsilon$（若 $u=0$ 不需此限制）。因此每个 $w$ 有邻域的指数上界不超过 $-I(w)+2\varepsilon$。对闭集截断 $F_0\cap[0,R]$，这是紧集，可取有限个以其中点为中心的这类邻域覆盖；有限概率和的归一化对数上极限不超过各上极限的最大值，得到该紧集上所需上界（加 $2\varepsilon$）。如果截断为空，其事件为零即可。尾部则取 $u=1/2$ 得

$$
\limsup v_t^{-1}\log\mathbb P_t(W_t\ge R)
\le -R/2+\Lambda(1/2),
$$

随 $R\to\infty$ 趋负无穷，故结合紧集估计且令 $\varepsilon\downarrow0$ 得完整闭集上界。实轴负半部无需控制，因为 $W_t\ge0$。

下界取任意 $w>0$，设 $r=(\kappa C/w)^{1/(\kappa+1)}$。考虑另一倾斜概率 $\mathbb P_{rt}$；注意缩放变量仍是 $W_t=t^{\kappa+1}X$，其中 $X$ 是同一有限子集能量函数。在 $\mathbb P_{rt}$ 下，均值趋于 $\kappa C r^{-\kappa-1}=w$，方差为 $t^{2\kappa+2}V_{rt}=O(t^\kappa)\to0$，故 $W_t$ 依概率趋于 $w$。两概率的密度之比为

$$
\frac{d\mathbb P_t}{d\mathbb P_{rt}}
=\frac{Z(rt)}{Z(t)}e^{(r-1)tX}.
$$

在 $|W_t-w|<\delta$ 中指数项至少为 $\exp(v_t[(r-1)w-|r-1|\delta])$，故

$$
\liminf v_t^{-1}\log\mathbb P_t(|W_t-w|<\delta)
\ge C(r^{-\kappa}-1)+(r-1)w-|r-1|\delta
=-I(w)-|r-1|\delta .
$$

若 $w\in O$，取充分小的 $\delta$ 使邻域包含在 $O$，再 $\delta\downarrow0$，得开集下界在该点的值 $-I(w)$。若 $0\in O$，还可从空集状态获得 $\mathbb P_t(W_t=0)=1/Z(t)$，其指数率为 $-C=-I(0)$。对所有 $w\in O$ 取上确界，得到下界；若 $O$ 只在负半轴，右侧为负无穷而下界平凡。

因此所列 $I$ 是这个倾斜能量族的完整大偏差速率函数。特别 $\gamma=1$（$\kappa=1,C=\pi^2/12$）时 $I(w)=(\sqrt w-\sqrt C)^2$ 对 $w\ge0$。其中心附近二次曲率为 $I''(\kappa C)=1/[\kappa(\kappa+1)C]$，与第2、3节方差相符，但中心极限定理和大偏差定理仍是两个不同尺度的结论。

## 习题

<div data-mb-exercise="ch131-ex01">

证明能量方差的精确首项及三阶绝对中心矩和的阶数，计算方差积分与热迹常数的关系。

</div>

<div data-mb-exercise="ch131-ex02">

用中心独立变量的特征函数直接证明 Gaussian 中心极限，说明怎样处理无穷乘积以及对数余项。

</div>

<div data-mb-exercise="ch131-ex03">

计算缩放能量的对数生成函数极限及其 Legendre 变换，核对负能量、零能量和均值处的速率。

</div>

<div data-mb-exercise="ch131-ex04">

用指数 Markov、第二次指数倾斜及尾部截断直接证明开闭集的大偏差上下界。

</div>

<div data-mb-exercise="ch131-ex05">

在 $\gamma=1$ 的情形计算均值、方差的首项及速率函数，核对中心附近二次项，并解释为何这些结论还不足以给出单个整数能量的概率首项。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十一章)
