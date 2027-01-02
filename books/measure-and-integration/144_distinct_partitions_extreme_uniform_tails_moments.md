# 第一百四十四章　互异正整数分拆极值的统一尾界及矩收敛

极端顺序统计量的弱收敛不能直接推出其均值、协方差或指数矩的收敛。本章利用未观测整数块的条件期望支配建立对可移动阈值一致的正、负尾界，证明有限极值向量的矩收敛，并计算其协方差以及与主体线性统计的交叉矩。

## 144.1 可移动尾部的条件期望支配

沿用内部鞍点参数选择 $t\downarrow0,b\to b_0$、$b$ 留在实紧区间 $I$；$E_t=\{K=k,X=n\}$ 的概率对充分小的 $t$ 有统一下界 $c t^2$。定义 $\ell_t=\log(1/t)+b$，$y_j=tj-\ell_t$。令 $J_r$ 为第 $r$ 大部件（不足 $r$ 个时约定0），$Y_{t,r}=tJ_r-\ell_t$。这里 $r$ 为固定正整数。在内点固定部件数的模型中 $k=L(b)/t\to\infty$，故最终不会缺少第 $r$ 个部件。

由第141章的条件块支配，若一个非负随机变量只依赖于 $j>R$ 的变量，且 $R\ge L_t:=\lfloor1/t\rfloor$，则

$$
\mathbb E[F\mid E_t]\le C_I\mathbb E F.
$$

因为补集始终含前 $L_t$ 个连续整数，其温度坐标有统一上界，局部概率常数与尾部起点 $R$ 无关。这个性质允许阈值随 $t$ 改变，甚至趋于无穷；因此不限于固定归一化阈值。

## 144.2 正方向的指数尾界

对于 $x\ge0$，记 $N_t(x)=\sum_{y_j>x}\xi_j$。当 $t$ 充分小时 $\ell_t\ge2$，所以该尾部起点至少为 $L_t$。由于 $p_j\le e^{b-tj}=t e^{-y_j}$，用几何级数，

$$
\lambda_t(x):=\mathbb E N_t(x)
\le\frac{t e^{-x}}{1-e^{-t}}\le C e^{-x}.
$$

此界对所有 $x\ge0$ 一致。独立 Bernoulli 变量的下降阶乘矩满足

$$
\mathbb E[N_t(x)(N_t(x)-1)\cdots(N_t(x)-r+1)]
=\sum_{j_1,\ldots,j_r\ {\rm distinct}}\prod_i p_{j_i}
\le\lambda_t(x)^r .
$$

对有限截断先展开，再用单调收敛处理无穷和。事件 $N_t(x)\ge r$ 使下降阶乘至少为 $r!$，所以原概率至多 $\lambda_t(x)^r/r!$。由第1节统一支配，并用 $\{Y_{t,r}>x\}=\{N_t(x)\ge r\}$，得

$$
\boxed{\mathbb P(Y_{t,r}>x\mid E_t)\le C_r e^{-rx}\quad(x\ge0).}
$$

这里允许常数依赖固定 $r$ 与紧参数区间，而不依赖 $t,x$。第 $r$ 大部件的正尾指数估计由同时出现至少 $r$ 个稀有事件产生，从而所得上界的指数系数相对于最大部件为 $r$ 倍。

## 144.3 负方向的双指数尾界

负方向事件要求相应阈值以上的部件不足 $r$ 个。对 $0\le x\le\ell_t-1$，尾部索引 $y_j>-x$ 等价 $tj>\ell_t-x\ge1$，仍满足统一未观测块条件。在这一范围内，利用 $b\in I$ 的有界性，可取统一常数 $c_I>0$ 使，

$$
p_j=\frac{e^{b-tj}}{1+e^{b-tj}}\ge c_I e^{b-tj}\quad(tj\ge1).
$$

若 $R=\lfloor(\ell_t-x)/t\rfloor$，则 $t(R+1)\le\ell_t-x+t$；求几何级数，得

$$
\mathbb E N_t(-x)
=\sum_{j>R}p_j
\ge c_I\frac{e^{b-t(R+1)}}{1-e^{-t}}
\ge c'_I e^x.
$$

独立性给 $\mathbb E e^{-N_t(-x)}\le\exp[-(1-e^{-1})\mathbb E N_t(-x)]$，因为每个因子 $1-p_j(1-e^{-1})\le\exp[-p_j(1-e^{-1})]$。因此 Markov 估计给

$$
\mathbb P(N_t(-x)\le r-1)\le
e^{r-1}\exp[-(1-e^{-1})c'_I e^x].
$$

用第1节条件支配，即得到在 $0\le x\le\ell_t-1$ 内的负向尾界。对于其余范围 $\ell_t-1<x\le\ell_t$ 时，按事件单调性用 $x_0=\ell_t-1$ 的上界；因 $e^{x_0}\ge e^{-1}e^x$，调整常数仍可得到同型上界。若 $x>\ell_t$，$Y_{t,r}\ge-\ell_t$，事件不可能。合并有

$$
\boxed{\mathbb P(Y_{t,r}<-x\mid E_t)\le C_r\exp(-c e^x)
\quad(x\ge0).}
$$

第一段使用的计数事件为 $\{N_t(-x)\le r-1\}=\{Y_{t,r}\le -x\}$（阈值不低于约定的零部件位置），故同样控制严格不等式的事件。后一段使用严格负尾即可。正尾与负尾分别得到指数和双指数上界。

## 144.4 矩收敛与 Gamma 指数矩公式

由上述尾界，对任意固定 $q>0$，$\sup_t\mathbb E[|Y_{t,r}|^q\mid E_t]<\infty$，其中上确界取充分小的 $t$。由非负变量的尾积分公式，亦可估计指数矩：对任意 $s<r$，

$$
\sup_t\mathbb E[e^{sY_{t,r}}\mid E_t]<\infty.
$$

当 $s\ge0$，正向尾的指数积分收敛，因为 $s<r$；负向取值的指数不超过1。当 $s<0$，使用负向双指数尾积分，其指数衰减足以控制任意固定正系数，而正向取值的指数不超过1。对给定 $s<r$ 可选择 $\delta>0$ 足够小使 $(1+\delta)s<r$，故 $e^{sY_{t,r}}$ 的 $(1+\delta)$ 阶矩统一有界。故相应指数函数及任意固定次数多项式的测试值均一致可积。

第138章给 $Y_{t,r}\mid E_t$ 弱收敛于 $Y_r=-\log S_r$，$S_r$ 有 Gamma$(r,1)$ 密度。利用一致可积性将连续有界截断的弱收敛推广到指数及多项式测试，得到

$$
\boxed{\lim_{t\downarrow0}\mathbb E[e^{sY_{t,r}}\mid E_t]
=\mathbb E S_r^{-s}=\frac{\Gamma(r-s)}{\Gamma(r)}
\quad(s<r).}
$$

等号右端由 Gamma 密度积分；$s\ge r$ 时极限变量指数矩发散。对有界连续截断 $\min(e^{sy},M)$ 应用弱收敛，再令 $M\to\infty$，得相应条件指数矩趋 $+\infty$。所有固定多项式矩也收敛于极限变量的相应矩。对于有限极值向量的任何固定多项式，先用各边缘的任意高阶统一矩界和 Hölder 不等式得到 $(1+\delta)$ 阶矩统一有界，再用联合弱收敛及一致可积性得到矩收敛。

## 144.5 极值的均值、方差与协方差

对 $Y_r$ 的指数矩在 $s=0$ 附近取对数后求一阶及二阶导数，得

$$
\mathbb E Y_r=-(\log\Gamma)'(r),\qquad
\operatorname{Var}Y_r=(\log\Gamma)''(r).
$$

这些导数也可直接从 Gamma 积分验证（在正参数紧区间，含 $\log x$ 的积分由正幂与指数尾支配）。为得到整数参数的显式值，考虑 $x>0$，

$$
\int_0^N v^{x-1}(1-v/N)^N\,dv
=\frac{N^x N!}{x(x+1)\cdots(x+N)}.
$$

右式由变量替换 $v/N$ 后逐次分部积分计算 Beta 积分。令 $N\to\infty$，在 $[0,N]$ 上有 $(1-v/N)^N\le e^{-v}$，将积分核在该区间外置零后，由支配收敛知积分趋于 $\Gamma(x)$；对 $x$ 的一、二阶导数同样成立，因为只多出 $\log v,(\log v)^2$，在正参数紧区间仍可积。因而对数导数在正整数 $r$ 处为

$$
(\log\Gamma)'(r)=\lim_N\left[\log N-\sum_{j=0}^N\frac1{r+j}\right]
=H_{r-1}-\gamma,\qquad
(\log\Gamma)''(r)=\sum_{j=r}^\infty j^{-2}.
$$

这里 $H_m=\sum_{j=1}^m j^{-1}$，$H_0=0$，$\gamma=\lim_N(H_N-\log N)$ 为 Euler 常数。后一个级数也等于 $\zeta(2)-\sum_{j=1}^{r-1}j^{-2}$。因此对任意固定的 $r$，

$$
\begin{aligned}
\mathbb E[tJ_r\mid E_t]&=\ell_t+\gamma-H_{r-1}+o(1),\\
\operatorname{Var}(tJ_r\mid E_t)&=\sum_{j=r}^\infty j^{-2}+o(1).
\end{aligned}
$$

由第138章比率分解，若 $i<j$，$Y_i-Y_j$ 为前段独立指数间距之和，且独立于 $Y_j=-\log S_j$（该章已证明这些比率变量与终端到达位置相互独立）。故 $\operatorname{Cov}(Y_i,Y_j)=\operatorname{Var}Y_j$。由联合矩收敛，得到条件分拆的协方差极限：

$$
\boxed{\operatorname{Cov}(tJ_i,tJ_j\mid E_t)\longrightarrow
\sum_{\ell=\max(i,j)}^\infty \ell^{-2}.}
$$

相邻间距的各阶矩和任意固定混合矩也由联合极值向量的多项式矩收敛得到，无须另行证明间距的尾界。

![前五个极值的解析极限协方差矩阵](assets/figures/ch144-extreme-covariance-matrix.svg)

图144.1　每格为相应极值协方差的解析极限的小数近似。对角元素是各极值方差；非对角元素由序号较大者的方差决定。矩阵结构虽来自独立指数间距，极值本身仍相关。

## 144.6 主体线性统计与极值的交叉矩

对第143章任意一个有界、局部 Riemann 可积的实测试函数 $\psi$，记 $W_t=\sqrt t\sum_j\psi(tj)(\xi_j-p_j)$。为从联合独立弱极限推出协方差收敛，先证明 $\mathbb E[|W_t|^4\mid E_t]\le C_\psi$。将和拆成前 $L_t$ 个变量与余下变量。前者未观测区域含位于固定有界温度区间的另一个连续 $L_t$ 整数块，后者补集含前 $L_t$ 个变量，故第141章给两部分的四阶条件矩均受各自无条件矩的固定倍数控制。

无条件下，独立中心化单项的四阶矩和 $\le C t^2\sum_j p_j=O(t)$，其方差和 $\le C t\sum_j q_b(tj)=O(1)$；先对有限截断展开四阶矩，再用几乎必然收敛及 Fatou 引理传递至完整和，得完整和及两部分的四阶矩均一致有界。再用 $|a+b|^4\le8(|a|^4+|b|^4)$，得到条件四阶矩界。结合第4节极值四阶矩，$W_tY_{t,r}$ 的二阶矩由 Cauchy–Schwarz 一致有界，故乘积族一致可积。

第143章给 $(W_t,Y_{t,r})\mid E_t$ 的独立联合极限，其中 $W$ 为中心高斯。通过连续测试截断和一致可积性，

$$
\mathbb E[W_tY_{t,r}\mid E_t]\to\mathbb E[W Y_r]=0.
$$

两边缘均值亦收敛，因而 $\operatorname{Cov}(W_t,tJ_r\mid E_t)\to0$。协方差收敛不仅应用联合弱收敛，还需要上述四阶矩估计保证乘积一致可积。

## 144.7 习题

<div data-mb-exercise="ch144-ex01">

利用下降阶乘矩和未观测块支配，证明第 $r$ 大部件的统一正向指数尾界。

</div>

<div data-mb-exercise="ch144-ex02">

利用负向尾部的期望下界及 Chernoff 估计，证明完整可变阈值范围的双指数负尾界。

</div>

<div data-mb-exercise="ch144-ex03">

从两侧尾界证明极值的全部固定多项式矩及 $s<r$ 的指数矩收敛，计算极限 Gamma 矩比。

</div>

<div data-mb-exercise="ch144-ex04">

由 Beta 积分近似推导整数 Gamma 对数导数，计算最大若干部件均值、方差及任意两个极值的协方差极限。

</div>

<div data-mb-exercise="ch144-ex05">

将主体线性统计拆成两个有未观测块的部分，证明条件四阶矩一致有界，并从联合独立弱极限推导与极值的交叉协方差趋零。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十四章)
