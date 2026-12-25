# 第三十九章　环境持续波动时，怎样核验连续反馈最优

恒温房间的温度一路受扰，控制器可以随读数连续调整功率。若只在关门时对温度误差计费，拖到最后再补救可能省去早期能耗，也可能使最后一段控制负担过重。此前可以按时隙倒推，或者等随机时钟响一次再更新。现在温度在任意短时间里都在变化，需要把「下一小步的预计代价」换成沿扩散过程的变化率。这个变化率还能把一份反馈策略与任何可行策略之间的成本差直接算出来。

## 39.1　连续调节怎样记账

固定时域 $T>0$、初始时刻 $t\in[0,T]$ 和一维状态 $x\in\mathbb R$。在满足通常条件的滤过概率空间上，$W$ 是相对于该滤过的实标准布朗运动。动作取值于一个非空 Borel 集 $A\subseteq\mathbb R^m$，控制过程 $u_s$ 对此滤过渐进可测。可用信息包括当前状态与此前历史，未来的布朗增量仍与当前信息独立。给定实值 Borel 函数 $b,\sigma,\ell\colon[0,T]\times\mathbb R\times A\to\mathbb R$ 和 $g\colon\mathbb R\to\mathbb R$，状态满足
$$
X_s=x+\int_t^s b(q,X_q,u_q)\,dq+\int_t^s \sigma(q,X_q,u_q)\,dW_q,\qquad t\le s\le T .
\tag{39.1}
$$
在本章，一份可行控制要求 (39.1) 在所给噪声下有唯一到不可区分的连续适应解，漂移沿路径可积，且扩散系数过程属于平方可积的 Itô 积分空间。使用[《随机微积分》第六章](https://github.com/glenzli/math-library/blob/main/books/stochastic-calculus/06_continuous_ito_integral_and_quadratic_variation.md)的记号，这是简单适应过程在 $L^2(ds\,d\mathbb P)$ 中的闭包 $\mathcal H_T$，$[t,T]$ 上的被积过程可在 $t$ 之前置零。此外要求 $\mathbb E[|g(X_T)|+\int_t^T|\ell(s,X_s,u_s)|\,ds]<\infty$。记总成本和最优值为
$$
J(t,x;u)=\mathbb E\!\left[g(X_T)+\int_t^T\ell(s,X_s,u_s)\,ds\right],
\qquad V(t,x)=\inf_u J(t,x;u).
\tag{39.2}
$$
下确界对上述可行控制取。以下讨论可行类非空的起点，成本下确界可以为 $-\infty$。在 $t=T$ 只付终点成本，$V(T,x)=g(x)$。

固定动作 $a\in A$ 时，对任意二阶连续可微的实函数 $\phi$，在状态 $x$ 的生成元表达式为
$$
(\mathcal L_s^a\phi)(x)=b(s,x,a)\phi'(x)+\tfrac12\sigma(s,x,a)^2\phi''(x).
$$
这与[《随机微积分》第十二章](https://github.com/glenzli/math-library/blob/main/books/stochastic-calculus/12_diffusion_semigroup_and_generator.md)从短时平均得到的表达式一致。这里动作和时间都可以改变系数。例如 $\phi(x)=x^2$ 时，瞬时漂移的贡献是 $2xb(s,x,a)$，噪声另带来 $\sigma(s,x,a)^2$。第十五章的生成元对跳转后的各状态求和，这里用局部导数来记录连续运动的代价。

## 39.2　用漂移的符号核验一份候选成本

给定实函数 $v\in C^{1,2}([0,T]\times\mathbb R)$，即 $v,v_s,v_x,v_{xx}$ 连续，时间端点处取单侧导数。写 $\mathcal L_s^av(s,x)$ 表示生成元对 $v(s,\cdot)$ 的作用。为使沿任意可行路径的积分可取期望，以下验证定理要求
$$
\mathbb E\int_t^T \left(
|v_s(s,X_s)|+|b\,v_x|+\sigma^2|v_{xx}|+|\sigma v_x|^2
\right)\,ds<\infty .
\tag{39.3}
$$
式中系数 $b,\sigma$ 在 $(s,X_s,u_s)$ 处求值，空间导数在 $(s,X_s)$ 处求值。前三项保证普通积分可交换期望，最后一项使
$$
M_q=\int_t^q v_x(s,X_s)\sigma(s,X_s,u_s)\,dW_s
$$
是以零为初值的真正平方可积鞅。

下面用到的时变 Itô 公式，可以从[《随机微积分》第七章引理 7.1、7.2 和定理 7.4](https://github.com/glenzli/math-library/blob/main/books/stochastic-calculus/07_ito_formula_for_continuous_ito_processes.md)得到。先把 $v$ 光滑截断在有界空间范围内。分割时间时，把每段的变化拆成固定右端状态的时间增量和固定左端时间的空间增量。时间增量之和由路径及 $v_s$ 的连续性趋于 $\int v_s\,ds$。空间增量对状态作二阶 Taylor 展开，沿用定理 7.4 证明中的一次项与平方增量估计，权重现在分别是 $v_x(s,X_s)$ 和 $v_{xx}(s,X_s)$。它们沿路径连续，余项仍由紧集上的二阶导数连续模量控制。截断后因此得到
$$
v(q,X_q)-v(t,x)
=\int_t^q\left[v_s(s,X_s)+\mathcal L_s^{u_s}v(s,X_s)\right]ds+M_q .
\tag{39.4}
$$
为去掉截断，取光滑 $\chi_R\in[0,1]$，在 $[-R,R]$ 上为一，在 $[-2R,2R]$ 外为零，用 $\chi_R(x)v(s,x)$ 作截断函数。在 $\sup_{t\le s\le T}|X_s|\le R$ 的事件上，截断公式中的普通积分与原式相同，随机积分则与以 $\chi_R(X_s)v_x(s,X_s)\sigma(s,X_s,u_s)$ 为被积函数的积分相同。这两个有界权重的积分来自引理 7.1 的左端和，左端和在该事件上逐项相同。由 (39.3) 的最后一项，后一被积函数收敛到 $v_x\sigma$ 于 $L^2(ds\,d\mathbb P)$，故该极限属于 $\mathcal H_T$，积分由等距收敛于 $L^2$。连续路径的上确界有限，使截断事件的概率趋于一，于是得到原式 (39.4)，并可取 $\mathbb E M_q=0$。

**定理 39.1（经典 HJB 验证）。** 设 $v(T,x)=g(x)$ 对每个 $x$ 成立，且 (39.3) 对所比较的全部可行控制成立。若对每个 $s<T$、$z\in\mathbb R$ 和 $a\in A$ 都有
$$
R(s,z,a)=v_s(s,z)+\mathcal L_s^av(s,z)+\ell(s,z,a)\ge0,
\tag{39.5}
$$
则任意可行控制都满足
$$
J(t,x;u)-v(t,x)=\mathbb E\int_t^T R(s,X_s,u_s)\,ds\ge0 .
\tag{39.6}
$$
若还有一份可行控制沿实际状态使 $R(s,X_s,u_s)=0$ 于 $ds\,d\mathbb P$ 几乎处处，则该控制最优，且 $V(t,x)=v(t,x)$。

**证明。** 在 (39.4) 中取 $q=T$ 并取期望，将 $v(T,X_T)$ 替换为 $g(X_T)$，再加上累计运行费的期望，就得到 (39.6) 的等式。逐点非负性给出所有控制的共同下界。若某份可行控制使残差积分为零，它达到下界，所以它是最优控制，$v(t,x)$ 就是最优值。反过来，若某份可行控制达到 $v(t,x)$，因残差非负，(39.6) 也迫使残差在乘积测度下几乎处处为零。

常见做法是先求解终值问题
$$
v_s(s,z)+\inf_{a\in A}\left\{\mathcal L_s^av(s,z)+\ell(s,z,a)\right\}=0,\qquad
v(T,z)=g(z).
\tag{39.7}
$$
这是本章的 Hamilton–Jacobi–Bellman 方程，简称 HJB。方程使 (39.5) 对每个动作成立。若要把逐点取等变成反馈策略，还要找到 Borel 可测的选择 $a^*(s,z)$，并在给定噪声下解出使用 $u_s=a^*(s,X_s)$ 的闭环过程。得到的控制须属于可行类，才能把这个选择代回 (39.6)。例如闭环系数不显含时间且对状态全局 Lipschitz 时，可用[《随机微积分》第九章定理 9.1](https://github.com/glenzli/math-library/blob/main/books/stochastic-calculus/09_lipschitz_stochastic_differential_equations.md)的强解结论，再核对成本与积分条件。

**两种取等障碍。** 若 $A=(0,1]$，状态固定，只有运行费 $\ell(s,z,a)=a$，则 $v=0$ 满足 HJB，常值动作 $1/n$ 的成本趋零。但 $t<T$ 时任意可行控制的成本都为正，故下确界为零而无法取到。

若改用 $A=\{-1,1\}$、$dX_s=u_s\,ds$ 且全部费用为零，则每个动作都使残差为零。选择 $z\le0$ 时用 $+1$、$z>0$ 时用 $-1$ 是 Borel 可测的，但从 $x=0$ 开始无法解出闭环。若解曾为正，取一段极大的正值时间区间。由连续性和初值，该区间左端的状态为零，而区间内导数几乎处处为 $-1$，与正值矛盾。若解曾为负，负值时间区间内导数几乎处处为 $+1$，也无法从零进入。因而解只能恒为零，而零处选择的漂移为 $+1$，仍矛盾。这个例子中常值控制可行且最优。

## 39.3　终点用平方计价时，反馈与代价怎样算

延续[第二十三章](23_finite_horizon_lq_and_riccati_identity.md)的线性二次思路，取 $A=\mathbb R$，动力学及成本为
$$
dX_s=u_s\,ds+\sigma_0\,dW_s,\qquad
J(t,x;u)=\mathbb E\!\left[\frac{\gamma}{2}X_T^2+\int_t^T\frac{r}{2}u_s^2\,ds\right],
\tag{39.8}
$$
其中 $\sigma_0\ge0$、$\gamma\ge0$、$r>0$ 为常数。允许全部满足 $\mathbb E\int_t^T u_s^2\,ds<\infty$ 的渐进可测动作。对这种动作，$X_s=x+\int_t^s u_q\,dq+\sigma_0(W_s-W_t)$ 给出唯一连续适应解，且
$$
\sup_{s\in[t,T]}\mathbb E X_s^2
\le 3x^2+3(T-t)\mathbb E\int_t^T u_s^2\,ds+3\sigma_0^2(T-t)<\infty .
$$
因此终点平方、运行费以及 $\mathbb E\int_t^T |u_sX_s|\,ds$ 都有限，最后一项用 Cauchy–Schwarz 即得。

**命题 39.2（加性噪声下的有限期线性二次解）。** 记 $\rho_s=r+\gamma(T-s)$，置
$$
P(s)=\frac{r\gamma}{\rho_s},\qquad
h(s)=\frac{r\sigma_0^2}{2}\log\frac{\rho_s}{r},\qquad
v(s,z)=\tfrac12 P(s)z^2+h(s).
$$
则最优值为 $V(t,x)=v(t,x)$，最优反馈为 $u_s^*=-P(s)X_s^*/r$。对任意可行控制都有
$$
J(t,x;u)-V(t,x)=\frac{r}{2}\mathbb E\int_t^T
\left(u_s+\frac{P(s)}r X_s\right)^2ds .
\tag{39.9}
$$

**证明。** 试取二次函数 $v(s,z)=P(s)z^2/2+h(s)$，终点条件要求 $P(T)=\gamma$、$h(T)=0$。在生成元与运行费中对动作完成平方，
$$
P(s)za+\frac{r}{2}a^2
=\frac{r}{2}\left(a+\frac{P(s)}{r}z\right)^2-\frac{P(s)^2}{2r}z^2 .
$$
因此让平方外的系数消失，得到反向的 Riccati 方程 $P'=P^2/r$ 和 $h'=-\sigma_0^2P/2$。代入题述的 $P,h$ 可逐项验证这两个等式及终点条件，并且 $\rho_s\ge r>0$。此时残差 $R$ 正好是所显示的平方。$P,h$ 及其导数在有限时域上有界，所以上面的二阶矩估计与乘积可积性给出 (39.3) 的前三项。随机积分的被积函数是 $\sigma_0P(s)X_s$，有 $\mathbb E\int_t^T\sigma_0^2P(s)^2X_s^2\,ds<\infty$，故该积分是真鞅，期望为零。

取使平方为零的反馈，在同一布朗运动下可显式写出
$$
X_s^*=\rho_s\left(\frac{x}{\rho_t}+\sigma_0\int_t^s\frac{1}{\rho_q}\,dW_q\right).
$$
用确定函数 $\rho_s$ 的乘积法则和 $\rho_s'=-\gamma$ 直接验证闭环方程。任意另一个闭环解与它之差除以 $\rho_s$ 后恒为初始的零，故解唯一。由等距，其二阶矩是 $\rho_s^2[x^2/\rho_t^2+\sigma_0^2\int_t^s\rho_q^{-2}\,dq]$，在这段时域上有界。因此 $u_s^*=-\gamma X_s^*/\rho_s$ 平方可积，确为可行控制。应用定理 39.1 即得最优值及 (39.9)。当 $\gamma=0$ 时这些式子直接给 $P=h=0$ 和 $u^*=0$。

**例 39.3（把噪声账算进总价）。** 取 $t=0,T=1,r=\gamma=\sigma_0=1$，初态为 $x=2$。有 $P(0)=1/2$ 和 $h(0)=(\log 2)/2$，最优值为 $1+(\log 2)/2$。若始终不调节，终点二阶矩为 $4+1=5$，故成本为 $5/2$。在这个加性噪声模型中，改变 $\sigma_0$ 只改变代价函数的常数项 $h(s)$，对给定 $(s,z)$ 的反馈系数 $P(s)/r$ 不变。

若动作必须落在 $[-M,M]$，其中 $M>0$，用同一个二次候选计算时，点态最小的平方由 $-P(s)z/r$ 到该区间的最近点给出。一旦 $|P(s)z/r|>M$，原反馈就超出可行动作集。这个平方即便在最近点也严格为正，受限 HJB 的取等条件因此失败。原候选仍可由 (39.6) 提供下界，练习 39.3 展示怎样单独求受限最优值。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1（终点只按线性价格收费）。** 取 $dX_s=u_s\,ds+\sigma_0\,dW_s$、$\ell=u_s^2/2$、$g(z)=\kappa z$，其中 $\kappa\in\mathbb R$。允许任意平方可积的渐进可测控制。求一个光滑候选函数，写出它的 HJB 残差并验证一个可行最优控制。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2（用两个账本算不调节的损失）。** 在 (39.8) 中取 $t=0,T=1,r=\gamma=1$、$\sigma_0=\sqrt{2}$、$x=2$。求最优值与零控制的成本。再把零控制的状态代入 (39.9)，计算积分并复核差额。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3（动作饱和时重新算最优值）。** 取 $t=0,T=1,r=\gamma=1$、$\sigma_0=0$、$x=3$，并限制 $|u_s|\le1$。令 $a=-\int_0^1u_s\,ds$，用 Cauchy–Schwarz 得到只依赖 $a$ 的路径成本下界，求受限最优值并与无界控制的值比较。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4（把过程中的温差也计入成本）。** 取 $dX_s=u_s\,ds+dW_s$，运行费 $4X_s^2+u_s^2$，终点费 $2X_T^2$。找一个系数不随时间变化的二次 HJB 候选，证明其闭环策略可行及最优，并给出任意起点 $(t,x)$ 的值。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5（动作若能改变噪声）。** 在 $[0,1]$ 上取 $dX_s=u_s\,dW_s$，其中 $u_s\in\{1,2\}$ 且扩散系数属于 $\mathcal H_1$。运行费为 $6s\,\mathbf1_{\{u_s=1\}}$，终点费为 $X_1^2$。用形如 $v(s,z)=z^2+h(s)$ 的函数写出 HJB，求最优的切换时刻及 $V(0,x)$，并核对取期望的可积条件。

</div>

[查看本章题解](SOLUTIONS.md#第三十九章)
