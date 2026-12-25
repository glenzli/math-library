# 第一百七十四章 Lattès 振荡加权转移的单位圆谱与非格点判据

第172–173章建立了实参数加权转移的谱隙、压力和轨道平均大偏差。但要把对数概率推广到固定宽度区间的精细概率，还需要控制远离零频率的复振荡权重。本章从逆像配对出发，证明振荡转移的统一幂界，并精确刻画何时在单位圆上出现谱值。当振荡相位沿每条逆像路径完全相容时，复权的模不减；这种相容性正是识别非格点性的关键。

## 174.1 归一化振荡算子与一致幂界

沿用第172章的紧平坦商空间 $X$、倍乘 Lattès 映射 $T$、逆像收缩因子 $0<\rho<1$、实 Lipschitz 观测 $f$。固定实倾斜参数 $t$。该章构造了正本征函数 $h_t$、主本征值 $\lambda_t$ 和计重正权 Markov 逆像核 $M_t$。在复 Lipschitz 空间 $\mathcal B$（范数 $\|g\|_{\mathcal B}=\|g\|_\infty+\operatorname{Lip}g$）上定义

$$
V_u g=M_t(e^{iu f}g),\qquad u\in\mathbb R.
$$

它与原复权转移满足 $V_u=\lambda_t^{-1}h_t^{-1}\mathcal L_{t+iu}h_t$，两个 $h_t$ 因子理解为乘法算子。沿用乘积恒等式 $M_t(g\cdot(v\circ T))=(M_tg)v$，归纳给

$$
V_u^n g=M_t^n(e^{iu S_n f}g),\qquad
S_n f(y)=\sum_{j=0}^{n-1}f(T^j y).
$$

因振荡权模为1，$\|V_u^n g\|_\infty\le\|g\|_\infty$。现在看 Lipschitz 半范数。对任意两点 $x,y$，设 $d=d_Q(x,y)$。使用第172章有限逆像路径耦合，令 $A_n$ 为前 $n$ 步匹配全部成功事件，便有 $\mathbb P(A_n^c)\le Bd$，其中 $B\ge0$ 固定于 $t,f,T$。在成功事件上，第 $j$ 步逆向点距离至多 $\rho^j d$，$j=1,\ldots,n$。

从逆向路径的末端观测和 $S_n f$ 恰是这 $n$ 个逆向点的观测和这一事实，得到成功事件上的相位和差模 $\le L_f \rho d/(1-\rho)$，其中 $L_f=\operatorname{Lip}f$。又 $|e^{iu a}-e^{iu b}|\le |u||a-b|$。故该事件上带权函数值差不超过

$$
\rho^n d\operatorname{Lip}g
+|u|L_f\frac{\rho d}{1-\rho}\|g\|_\infty.
$$

匹配失败时差模至多 $2\|g\|_\infty$，取期望、除以 $d>0$ 得

$$
\boxed{\operatorname{Lip}(V_u^n g)\le
\rho^n\operatorname{Lip}g+C_u\|g\|_\infty,\qquad
C_u=2B+|u|L_f\frac{\rho}{1-\rho}.}
$$

该估计对所有 $n\ge1$ 成立，而且 $C_u$ 在频率有界区间内统一有界。结合一致范数收缩得到 $\sup_n\|V_u^n\|_{\mathcal B}<\infty$，由谱半径公式，$r(V_u)\le1$。注意这仍然不能证明严格小于1，因为特殊观测的复相位可以完全抵消振荡。

## 174.2 谱半径等于1必有单位圆本征函数

假设 $r(V_u)=1$。由复 Banach 空间有界算子的谱为非空紧集，取 $\zeta\in\sigma(V_u)$、$|\zeta|=1$。先说明存在近似本征向量：取 $\zeta_j=(1+1/j)\zeta$，均在谱外，预解范数满足 $\|(\zeta_j I-V_u)^{-1}\|\ge1/|\zeta_j-\zeta|$，否则 Neumann 级数将使 $\zeta I-V_u$ 可逆。取预解范数近似取得的单位向量，将其预解像归一化为 $g_j$，则

$$
\|g_j\|_{\mathcal B}=1,\qquad
\|(V_u-\zeta I)g_j\|_{\mathcal B}\to0.
$$

于是对每个固定 $n$，因子分解 $V_u^n-\zeta^n I=(V_u-\zeta I)\sum_{\ell=0}^{n-1}\zeta^{n-1-\ell}V_u^\ell$ 给 $\|(V_u^n-\zeta^n I)g_j\|_{\mathcal B}\to0$。由紧性和 Arzelà–Ascoli 定理，取子列 $g_j$ 一致收敛于一个 Lipschitz 函数 $g$。必须证明 $g$ 非零，才能真正取得本征函数。固定 $n$ 使 $\rho^n<1/2$，第1节估计和近似本征式给

$$
(1-\rho^n)\operatorname{Lip}g_j
\le C_u\|g_j\|_\infty+o(1).
$$

若 $g=0$，右边趋0，则 $\|g_j\|_{\mathcal B}\to0$，矛盾。因此 $g\ne0$。最后用 $V_u$ 在一致范数下的连续性取极限，得 $V_u g=\zeta g$。从而若谱半径达到1，确有单位圆本征函数，而非只有近似向量。这一论证只使用已证的两范数不等式和紧嵌入，没有把整个 Lipschitz 算子错误地当作紧算子。

## 174.3 三角等号与乘法余边界

令 $V_u g=\zeta g$、$|\zeta|=1$ 且 $g\ne0$。设 $M=\|g\|_\infty>0$，在最大点 $x$，

$$
M=|\zeta g(x)|=|M_t(e^{iu f}g)(x)|
\le M_t|g|(x)\le M.
$$

每个计重逆像的权重严格正，故 $\lvert g\rvert=M$ 在 $x$ 的每个逆像上成立。递归得此性质在所有阶逆像上成立。第164章的均匀逆像格网逼近表明这些逆像的并集稠密于 $X$，故由连续性 $|g|\equiv M$。归一化为 $\gamma=g/M$，有 $|\gamma|\equiv1$。此时每个点的三角等号强迫所有正权单位复数 $e^{iu f(y)}\gamma(y)$（$Ty=x$）都等于它们的单位模加权平均 $\zeta\gamma(x)$，所以

$$
\boxed{e^{iu f(y)}\gamma(y)=\zeta\gamma(Ty)\quad(y\in X).}
$$

逆之若有 Lipschitz 单位圆值函数 $\gamma$ 和单位复数 $\zeta$ 满足此式，则 $V_u\gamma=\zeta\gamma$，谱半径为1。因此谱半径等于1与存在上述 Lipschitz 乘法余边界完全等价。

不应把该条件直接改写为全空间实连续对数关系：单位圆值函数未必具有可用的单值连续相位。上式本身不需要任何相位分支。

## 174.4 周期点判据与可检验例子

若 $p$ 为周期点，$T^n p=p$，将乘法余边界关系沿周期连乘，消去 $\gamma$，得到

$$
e^{iu S_n f(p)}=\zeta^n.
$$

对任意两个满足 $T^n p=p,T^n q=q$ 的点，必要条件为

$$
u[S_n f(p)-S_n f(q)]\in2\pi\mathbb Z.
$$

因此若存在某个共同返回时刻 $n$ 和三个周期点 $p_0,p_1,p_2$，使两个差值 $d_j=S_n f(p_j)-S_n f(p_0)$（$j=1,2$）非零且比值 $d_1/d_2$ 无理，那么任何非零 $u$ 都不可能同时满足两条整倍数关系。于是对每个 $u\ne0$，均有 $r(V_u)<1$。这是充分的非格点检验，不声称所有不存在乘法余边界的观测均须通过这组三点检验。

例如取三个互异的周期轨道。它们存在，因为环面倍乘 $c$ 的固定于第 $n$ 次迭代点包含格网 $(c^n-1)^{-1}\Lambda/\Lambda$（$\Lambda$ 为环面格），其点数 $|c^n-1|^2$ 无界，至多二对一的平坦商后仍产生无界多个周期点。三条所选轨道为互不交的有限集；用 Lipschitz 距离截断函数可指定观测在三条轨道上的值分别为 $0,1,\sqrt2$。具体对两条非零赋值的轨道各用一个在轨道上为1、支撑于不相交小邻域内的 Lipschitz 函数，即得一个这样的实 Lipschitz 观测。取三个周期的公倍数 $n$，两差值为 $n,n\sqrt2$。减去 $\mu(f)$ 的中心化常数并不改变差值。这个构造验证非格点条件不是空的。

## 174.5 远离零频率的紧集统一衰减

称观测满足本章的非格点条件，若任意 $u\ne0$ 均无第3节的 Lipschitz 单位圆乘法余边界。条件不依赖 $t$，因为乘法关系只含 $T,f,u$，而所有实 $t$ 的权重同样严格正。于是每个实倾斜参数下，每个非零频率的谱半径严格小于1。

为在傅里叶积分中使用它，还需紧频率集上的统一估计。$u\mapsto V_u$ 在 $\mathcal B$ 算子范数连续（Lipschitz 乘法为有界双线性运算，$e^{iu f}$ 在该 Banach 代数中整解析）。给定任意紧集 $K_0\subset\mathbb R\setminus\{0\}$，对每个 $u_0\in K_0$，由谱半径公式选 $n_0$ 使 $\|V_{u_0}^{n_0}\|_{\mathcal B}<1/2$。连续性给其邻域上同一幂范数 $\le1/2$。有限个邻域覆盖 $K_0$，对应块长 $n_i$ 有限；令 $m_0=\max n_i$，短余数的幂范数由第1节统一有界。对每个 $u$ 选择其覆盖块，将 $n$ 除以该块长后重复应用收缩，得到常数 $C<\infty$、$\theta=2^{-1/m_0}<1$ 使

$$
\boxed{\sup_{u\in K_0}\|V_u^n\|_{\mathcal B}\le C\theta^n.}
$$

这是远离零但频率上界有限时的严格统一控制；不能从紧集覆盖推断所有无界频率有统一谱比。下一章将先用有限频率支撑测试函数，再用逼近将它移到固定宽度区间的概率。

## 习题

<div data-mb-exercise="ch174-ex01">

从乘积恒等式和逆像路径耦合导出振荡算子的两范数幂界，证明谱半径不超过1。

</div>

<div data-mb-exercise="ch174-ex02">

证明谱半径为1时存在单位圆本征函数；说明一致极限为什么不能退化为零。

</div>

<div data-mb-exercise="ch174-ex03">

用最大模点和正权三角等号证明单位圆本征函数与 Lipschitz 乘法余边界等价。

</div>

<div data-mb-exercise="ch174-ex04">

给出周期点差值的非格点充分判据，并说明如何构造满足它的中心化实 Lipschitz 观测。

</div>

<div data-mb-exercise="ch174-ex05">

从逐频率的严格谱半径界推出任一远离零频率紧集上的统一幂衰减，说明局部块长可不同。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十四章)
