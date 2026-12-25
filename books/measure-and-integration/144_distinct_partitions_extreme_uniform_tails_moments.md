# 第一百四十四章 不同部件分拆极值的统一尾界、矩收敛及主体协方差

弱收敛可以决定极值的分布函数，却不能自动决定均值、方差或指数矩。前几章的尾部全变差比较针对固定极端截断，若截断随样本扩大而移动，仅凭那个结论也不能直接控制无界极值。本章使用第141章的未观测整数块支配，建立适用于可变阈值的尾界，并由此严格推出最大若干部件的矩收敛、极值之间的协方差以及与主体线性统计渐近不相关。

## 144.1 条件变量及可移动尾部的统一支配

沿用内点选参 $t\downarrow0,b\to b_0$、$b$ 留在实紧区间 $I$；$E_t=\{K=k,X=n\}$ 的概率有下界 $c t^2$。定义 $\ell_t=\log(1/t)+b$，$y_j=tj-\ell_t$。令 $J_r$ 为第 $r$ 大部件（不足 $r$ 个时约定0），$Y_{t,r}=tJ_r-\ell_t$。这里 $r$ 为固定正整数。在内点固定部件数的模型中 $k=L(b)/t\to\infty$，故最终不会缺少第 $r$ 个部件。

由第141章的条件块支配，若一个非负随机变量只依赖于 $j>R$ 的变量，且 $R\ge L_t:=\lfloor1/t\rfloor$，则

$$
\mathbb E[F\mid E_t]\le C_I\mathbb E F.
$$

因为补集始终含前 $L_t$ 个连续整数，其温度坐标有统一上界，局部概率常数与尾部起点 $R$ 无关。这个性质允许阈值随 $t$ 改变，甚至趋于无穷；区别于只对固定归一阈值的尾部逼近结论。

## 144.2 正方向指数尾界及其速率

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

这里允许常数依赖固定 $r$ 与紧参数区间，而不依赖 $t,x$。第 $r$ 大部件的正向尾速率由同时出现至少 $r$ 个稀有事件产生，因而确实比单个最大部件多一个 $r$ 倍指数因子。

## 144.3 负方向双指数尾界

负方向事件意味着较高的阈值以上部件不足 $r$ 个。对 $0\le x\le\ell_t-1$，尾部索引 $y_j>-x$ 等价 $tj>\ell_t-x\ge1$，仍满足统一未观测块条件。在这一范围内，用 $b\in I$ 给的统一常数 $C_I$，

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

用第1节条件支配，即得到在 $0\le x\le\ell_t-1$ 内的负向尾界。剩下 $\ell_t-1<x\le\ell_t$ 时，按事件单调性用 $x_0=\ell_t-1$ 的上界；因 $e^{x_0}\ge e^{-1}e^x$，调整常数仍是同形式。若 $x>\ell_t$，$Y_{t,r}\ge-\ell_t$，事件不可能。合并有

$$
\boxed{\mathbb P(Y_{t,r}<-x\mid E_t)\le C_r\exp(-c e^x)
\quad(x\ge0).}
$$

在第一段用的是含等号尾计数事件 $\{N_t(-x)\le r-1\}=\{Y_{t,r}\le -x\}$（阈值不低于缺省位置），故严格小于版本当然受控。后一段使用严格负尾即可。这里负尾双指数和正尾单指数的强度明显不同。

## 144.4 无界矩及 Gamma 矩公式

上述尾界给任意固定 $q>0$，$\sup_t\mathbb E[|Y_{t,r}|^q\mid E_t]<\infty$，其中上确界取充分小的 $t$。由非负变量的尾积分公式，它还给指数矩：对任意 $s<r$，

$$
\sup_t\mathbb E[e^{sY_{t,r}}\mid E_t]<\infty.
$$

当 $s\ge0$，正向尾的指数积分收敛，因为 $s<r$；负向取值的指数不超过1。当 $s<0$，使用负向双指数尾积分，其指数衰减足以控制任意固定正系数，而正向取值的指数不超过1。对给定 $s<r$ 可选择 $\delta>0$ 足够小使 $(1+\delta)s<r$，故 $e^{sY_{t,r}}$ 的 $(1+\delta)$ 阶矩统一有界。这样相应指数测试和任意固定次数的多项式测试均一致可积。

第138章给 $Y_{t,r}\mid E_t$ 弱收敛于 $Y_r=-\log S_r$，$S_r$ 有 Gamma$(r,1)$ 密度。利用一致可积性将连续有界截断的弱收敛推广到指数及多项式测试，得到

$$
\boxed{\lim_{t\downarrow0}\mathbb E[e^{sY_{t,r}}\mid E_t]
=\mathbb E S_r^{-s}=\frac{\Gamma(r-s)}{\Gamma(r)}
\quad(s<r).}
$$

最后一个等式直接由 Gamma 密度积分；$s\ge r$ 时极限变量指数矩发散，不能由上式延拓为有限期望。所有固定多项式矩也趋到极限变量的相应矩。对于有限极值向量的任何固定多项式，先用各边缘的任意高阶统一矩界和 Hölder 不等式得到 $(1+\delta)$ 阶矩统一有界，再用联合弱收敛和一致可积性取期望。

## 144.5 均值、方差与极值间协方差

对 $Y_r$ 的指数矩在 $s=0$ 附近取对数并求前两阶导数，给

$$
\mathbb E Y_r=-(\log\Gamma)'(r),\qquad
\operatorname{Var}Y_r=(\log\Gamma)''(r).
$$

这些导数也可直接从 Gamma 积分验证（在正参数紧区间，含 $\log x$ 的积分由正幂与指数尾支配）。为得到整数参数的显式值，考虑 $x>0$，

$$
\int_0^N v^{x-1}(1-v/N)^N\,dv
=\frac{N^x N!}{x(x+1)\cdots(x+N)}.
$$

右式由代换 $v/N$ 后逐次分部积分求 Beta 积分。令 $N\to\infty$，左边由 $(1-v/N)^N\le e^{-v}$ 支配趋于 $\Gamma(x)$；对 $x$ 的一、二阶导数同样成立，因为只多出 $\log v,(\log v)^2$，在正参数紧区间仍可积。因而对数导数在正整数 $r$ 处为

$$
(\log\Gamma)'(r)=\lim_N\left[\log N-\sum_{j=0}^N\frac1{r+j}\right]
=H_{r-1}-\gamma,\qquad
(\log\Gamma)''(r)=\sum_{j=r}^\infty j^{-2}.
$$

这里 $H_m=\sum_{j=1}^m j^{-1}$，$H_0=0$，$\gamma=\lim_N(H_N-\log N)$ 为 Euler 常数。后一个级数也等于 $\zeta(2)-\sum_{j=1}^{r-1}j^{-2}$。因此所有 $r$ 固定时，

$$
\begin{aligned}
\mathbb E[tJ_r\mid E_t]&=\ell_t+\gamma-H_{r-1}+o(1),\\
\operatorname{Var}(tJ_r\mid E_t)&=\sum_{j=r}^\infty j^{-2}+o(1).
\end{aligned}
$$

由第138章比率分解，若 $i<j$，$Y_i-Y_j$ 为前段独立指数间距之和，且独立于 $Y_j=-\log S_j$（该章已将所有前段比率与终端到达位置独立分解）。故 $\operatorname{Cov}(Y_i,Y_j)=\operatorname{Var}Y_j$。联合矩收敛令此进入有限分拆：

$$
\boxed{\operatorname{Cov}(tJ_i,tJ_j\mid E_t)\longrightarrow
\sum_{\ell=\max(i,j)}^\infty \ell^{-2}.}
$$

相邻间距的各阶矩和任意固定混合矩也由联合极值向量的多项式矩收敛得到，而不需把间距本身重新证明一遍尾界。

## 144.6 与主体线性统计的交叉矩

对第143章任意一个有界实测试 $\psi$，记 $W_t=\sqrt t\sum_j\psi(tj)(\xi_j-p_j)$。为把弱独立加强到协方差收敛，可证明 $\mathbb E[|W_t|^4\mid E_t]\le C_\psi$。将和拆成前 $L_t$ 个变量与余下变量。前者未观测区域含紧温度区间内紧邻的另一个连续 $L_t$ 整数块，后者补集含前 $L_t$ 个变量，故第141章给两部分的四阶条件矩均受各自无条件矩的固定倍数控制。

无条件下，独立中心化单项的四阶矩和 $\le C t^2\sum_j p_j=O(t)$，其方差和 $\le C t\sum_j q_b(tj)=O(1)$；四次展开给全和以及任一部分的四阶矩统一有界。再用 $|a+b|^4\le8(|a|^4+|b|^4)$，得到条件四阶矩界。结合第4节极值四阶矩，$W_tY_{t,r}$ 的二阶矩由 Cauchy–Schwarz 一致有界，故乘积族一致可积。

第143章给 $(W_t,Y_{t,r})\mid E_t$ 的独立联合极限，其中 $W$ 为中心 Gaussian。通过连续测试截断和一致可积性，

$$
\mathbb E[W_tY_{t,r}\mid E_t]\to\mathbb E[W Y_r]=0.
$$

两边缘均值亦收敛，因而 $\operatorname{Cov}(W_t,tJ_r\mid E_t)\to0$。这与弱独立一致，但额外使用了四阶矩控制；仅有联合弱收敛本来不足以推出乘积期望收敛。

## 习题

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
