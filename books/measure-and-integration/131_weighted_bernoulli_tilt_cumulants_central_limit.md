# 第一百三十一章　幂速率 Bernoulli 倾斜能量的中心极限定理与大偏差

第130章利用指数倾斜及能量集中建立了热迹和谱计数的对数渐近。本章进一步确定倾斜能量的方差主项，通过独立中心变量的特征函数证明中心极限定理，再由二次倾斜及指数矩估计证明大偏差原理并确定速率函数。

## 131.1 独立指示变量与矩估计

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

当 $t>0$，相应各固定阶的矩和均有限，由 $p_i\le e^{-ta_i}$ 及 $a_i$ 的幂增长可知。第130章已证明均值及方差的求和公式。下面用统一的 Riemann 和方法计算波动规模。令 $h=t^\kappa$，则 $ta_i=(hi)^\gamma$。对固定整数 $r\ge1$，有

$$
\sum_i a_i^r p_i=t^{-r}\sum_i
\frac{(hi)^{r\gamma}}{1+e^{(hi)^\gamma}}
=O(t^{-r-\kappa}).
$$

这是因为乘以网格长度 $h$ 后得到连续可积函数的 Riemann 和，尾部由最终单调递减且可积的 $(hi)^{r\gamma}e^{-(hi)^\gamma}$ 控制；先在紧区间估计 Riemann 和，再控制其余尾和即可证明。类似地，对参数 $p_i(1-p_i)$ 的和也可作该估计。

特别地，三阶绝对中心矩满足

$$
\mathbb E_t|a_i(\xi_i-p_i)|^3
=a_i^3 p_i(1-p_i)\big((1-p_i)^2+p_i^2\big)
\le a_i^3p_i .
$$

故其总和 $B_t=\sum_i\mathbb E_t|a_i(\xi_i-p_i)|^3=O(t^{-\kappa-3})$。

## 131.2 方差主项与对数热迹的导数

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

可逐项求导：在任何远离零的紧时间区间上，相关导数由 $a_i^r e^{-t_0a_i}$ 型可求和序列控制。方差渐近由显式级数的换元计算导出，而非直接把 $\log Z(t)\sim Ct^{-\kappa}$ 对 $t$ 微分两次；一般不能由函数的渐近等价直接推出导数的渐近等价。

## 131.3 中心极限定理的特征函数证明

定义归一化中心变量

$$
Y_t=\frac{X_t-m_t}{\sqrt{V_t}},\qquad
Y_{i,t}=\frac{a_i(\xi_i-p_i)}{\sqrt{V_t}}.
$$

固定任意 $t>0$，中心级数在 $L^2$ 收敛：独立中心变量的部分尾平方范数等于尾方差和，总方差有限；能量级数几乎处处只有有限个非零指标，故该中心级数的极限确为 $Y_t$。现有

$$
\sum_i \mathbb E_t Y_{i,t}^2=1,\qquad
\sum_i\mathbb E_t|Y_{i,t}|^3
=\frac{B_t}{V_t^{3/2}}=O(t^{\kappa/2})\longrightarrow0 .
$$

为明确处理无穷独立三角阵列，采用如下特征函数证明。固定实 $u$，利用 $|e^{iz}-1-iz+z^2/2|\le |z|^3/6$ 对实 $z$ 成立（积分型 Taylor 余项），有

$$
\mathbb E_t e^{iuY_{i,t}}=1+d_{i,t},\quad
d_{i,t}=-\frac{u^2}{2}\mathbb E_tY_{i,t}^2+R_{i,t},
\quad |R_{i,t}|\le\frac{|u|^3}{6}\mathbb E_t|Y_{i,t}|^3.
$$

因此 $\sum_i d_{i,t}\to-u^2/2$，且 $\sum_i|d_{i,t}|$ 对充分小 $t$ 一致有界。并且由 Hölder，单项归一化方差的上确界不超过其归一化三阶绝对中心矩的上确界的 $2/3$ 次幂，故 $\sup_i|d_{i,t}|\to0$。当这些模长均小于 $1/2$，使用 $1+d$ 附近以零为对数值的解析分支及其级数展开，误差满足 $|\log(1+d)-d|\le C|d|^2$。求和的总误差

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

分母替换由方差渐近和 Slutsky 定理成立。弱收敛不蕴含单个格点的概率相对渐近，后者需要局部极限定理。

## 131.4 大偏差的极限对数矩母函数及其变换

设缩放能量 $W_t=t^{\kappa+1}X_t$，其均值趋于 $\kappa C$。用速度 $v_t=t^{-\kappa}$ 研究其大偏差。由指数倾斜的概率定义，对于任意实 $u<1$，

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

当 $w=0$，令 $u\to-\infty$ 得 $I(0)=C$，与上述公式从右连续的极限相同；当 $w<0$，同样令 $u\to-\infty$ 得 $I(w)=+\infty$。该函数非负（在 Legendre 上确界中取 $u=0$ 即可），由正半轴公式的严格凸性可知在 $w=\kappa C$ 处恰为零；它在整个实轴下半连续、在自变量趋于正无穷时趋于无穷，故各有限次水平集均紧。下节将直接证明相应的大偏差上下界。

## 131.5 开集下界与闭集上界的直接证明

以下证明：对实开集 $O$、实闭集 $F_0$，

$$
\begin{aligned}
\liminf_{t\downarrow0}v_t^{-1}\log\mathbb P_t(W_t\in O)
&\ge-\inf_{w\in O}I(w),\\
\limsup_{t\downarrow0}v_t^{-1}\log\mathbb P_t(W_t\in F_0)
&\le-\inf_{w\in F_0}I(w).
\end{aligned}
$$

约定空集下确界为正无穷，零概率的对数为负无穷。

先证明上界。固定 $w\ge0$ 和半径 $\delta>0$，对于任意 $u<1$，若 $|W_t-w|<\delta$，则 $uW_t\ge uw-|u|\delta$。故由指数 Markov 不等式得

$$
\limsup v_t^{-1}\log\mathbb P_t(|W_t-w|<\delta)
\le -uw+|u|\delta+\Lambda(u).
$$

给定误差 $\varepsilon>0$，从上节 Legendre 公式选择 $u$ 使 $uw-\Lambda(u)\ge I(w)-\varepsilon$，再取 $\delta$ 足够小使 $|u|\delta\le\varepsilon$（若 $u=0$ 不需此限制）。因此每个 $w$ 有邻域的指数上界不超过 $-I(w)+2\varepsilon$。对闭集截断 $F_0\cap[0,R]$，这是紧集，可取有限个以其中各点为中心的这类邻域覆盖；因有限覆盖的项数固定且 $v_t\to\infty$，有限概率和的归一化对数上极限不超过各项上极限的最大值，得到该紧集上所需上界（加 $2\varepsilon$）。如果截断为空，其事件为零即可。尾部则取 $u=1/2$ 得

$$
\limsup v_t^{-1}\log\mathbb P_t(W_t\ge R)
\le -R/2+\Lambda(1/2),
$$

随 $R\to\infty$ 趋于负无穷，故结合紧集估计且令 $\varepsilon\downarrow0$ 得完整闭集上界。负半轴事件的概率为零，因为 $W_t\ge0$。

为证明下界，取任意 $w>0$，设 $r=(\kappa C/w)^{1/(\kappa+1)}$。考虑新的倾斜概率测度 $\mathbb P_{rt}$；缩放变量仍为 $W_t=t^{\kappa+1}X$，其中 $X$ 是同一有限子集能量函数。在 $\mathbb P_{rt}$ 下，均值趋于 $\kappa C r^{-\kappa-1}=w$，方差为 $t^{2\kappa+2}V_{rt}=O(t^\kappa)\to0$，故 $W_t$ 依概率趋于 $w$。两概率的密度之比为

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

若 $w\in O$，取充分小的 $\delta$ 使邻域包含在 $O$，再 $\delta\downarrow0$，得到开集在该点对应的指数下界 $-I(w)$。若 $0\in O$，还可利用空集状态的概率 $\mathbb P_t(W_t=0)=1/Z(t)$，其指数率为 $-C=-I(0)$。对所有 $w\in O$ 取上确界，得到下界；若 $O$ 只在负半轴，右侧为负无穷而下界平凡。

因此所得 $I$ 是这个倾斜能量族的大偏差原理的速率函数。特别 $\gamma=1$（$\kappa=1,C=\pi^2/12$）时 $I(w)=(\sqrt w-\sqrt C)^2$ 对 $w\ge0$。其中心点处的二阶导数为 $I''(\kappa C)=1/[\kappa(\kappa+1)C]$，与第2、3节方差相符，中心极限定理与大偏差原理刻画不同的概率尺度。

![整数速率归一化速率函数及其中心二次项](assets/figures/ch131-rate-function-quadratic.svg)

图131.1　整数速率情形中，令 z=w/C≥0，归一化速率为 (√z−1)²。它在 z=1 唯一取零，虚线 (z−1)²/4 是该点附近的二阶项，不是全局近似保证。

## 131.6 习题

<div data-mb-exercise="ch131-ex01">

证明能量方差的精确主项及三阶绝对中心矩和的阶数，计算方差积分与热迹常数的关系。

</div>

<div data-mb-exercise="ch131-ex02">

用中心独立变量的特征函数直接证明高斯中心极限，说明怎样处理无穷乘积以及对数余项。

</div>

<div data-mb-exercise="ch131-ex03">

计算缩放能量的对数矩母函数极限及其 Legendre 变换，验证负能量、零能量和均值处的速率。

</div>

<div data-mb-exercise="ch131-ex04">

用指数 Markov、第二次指数倾斜及尾部截断直接证明开闭集的大偏差上下界。

</div>

<div data-mb-exercise="ch131-ex05">

在 $\gamma=1$ 的情形计算均值、方差的主项及速率函数，验证中心附近二次项，并解释为何这些结论还不足以给出单个整数能量的概率主项。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十一章)
