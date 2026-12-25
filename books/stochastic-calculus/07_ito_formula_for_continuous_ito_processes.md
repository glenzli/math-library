# 第七章　连续 Itô 过程的伊藤公式

多项式可以按增量精确展开，普通的二阶可微函数却有余项。要把前一章的积分过程放进这样的函数里，需要同时回答两件事：二阶项的随机权重随时间变化时，平方增量还能换成二次变差吗？不能全局控制导数时，怎样在每条路径实际走过的有限范围内使用公式？

本章沿用[第六章](06_continuous_ito_integral_and_quadratic_variation.md)的完备滤过、实 Brownian 运动 $B$ 和连续积分 $M^H$，时间限制于 $[0,T]$。所有用于取极限的分割都预先确定。

## 7.1 两种带权的和

**引理 7.1（乘连续适应权重）。** 设 $H\in\mathcal H_T$，$Y$ 是适应的实过程，几乎必然路径连续，且有确定常数 $C$ 使 $\sup_{s\le T}|Y_s|\le C$ 几乎必然。则 $YH\in\mathcal H_T$。对任一确定分割 $\pi$ 的左端和，
$$
\sum_i Y_{t_i}(M_{t_{i+1}}^H-M_{t_i}^H)
\longrightarrow M_t^{YH}\quad\text{于 }L^2,\qquad |\pi|\to0.
$$

**证明。** 完备性允许把例外路径统一改为零；适应的连续过程联合可测，例如可用确定网格的左端取值函数逼近。记 $Y^\pi_s=Y_{t_i}$ 当 $t_i<s\le t_{i+1}$，另置 $Y^\pi_0=Y_0$（这个单点不影响过程范数）。对简单适应过程 $S$，在共同网格上 $Y^\pi S$ 仍为简单过程，因为细格左端不早于原来两个系数的取得时刻，且 $Y^\pi$ 有界。用 $\|Y^\pi(S-H)\|_T\le C\|S-H\|_T$ 可知 $Y^\pi H$（在这段之外置零）属于闭包。同样，先对 $H$ 简单时直接相乘，再用等距逼近，可对每一格得到
$$
I_T(\mathbf1_{(t_i,t_{i+1}]}Y_{t_i}H)
=Y_{t_i}(M_{t_{i+1}}^H-M_{t_i}^H).
$$
对 $[0,T]$ 的网格令网格趋零，$Y^\pi$ 在每条连续路径上一致趋于 $Y$。在 $\mathbb E\int |Y^\pi-Y|^2|H|^2$ 中由 $4C^2|H|^2$ 支配，故 $Y^\pi H\to YH$ 于 $\mathcal H_T$，得到闭包结论。对题中 $[0,t]$ 的网格作同样的时段截断，再由等距取极限，就得到和的收敛。

**引理 7.2（带连续权重的平方增量）。** 若 $H\in\mathcal H_T$，$Y$ 联合可测且几乎必然路径连续，则对任意确定的 $t\in[0,T]$，沿 $[0,t]$ 上网格趋零的确定分割，
$$
\sum_i Y_{t_i}(M_{t_{i+1}}^H-M_{t_i}^H)^2
\longrightarrow \int_0^tY_sH_s^2\,ds\quad\text{于概率}.
$$
这里 $Y$ 不必适应，也不要求有确定的统一上界。连续性只在路径上使用。

**证明。** $t=0$ 时为零。记 $M=M^H$。先另取一个有限的确定粗网格 $0=s_0<\cdots<s_l=t$，并在原分割 $\pi$ 中插入这些点。对固定粗网格，带权的平方和在插点前后的差几乎必然趋零：一次把 $[u,v]$ 在 $r$ 处分开时，差恰为
$$
2Y_u(M_r-M_u)(M_v-M_r)+(Y_u-Y_r)(M_v-M_r)^2.
$$
由于 $M$ 连续且 $Y$ 在紧时间段上路径有界，其模至多为 $4\sup_{s\le t}|Y_s|$ 乘以 $M$ 在网格尺度上的连续模量的平方。而插点数只依赖固定粗网格。

在细化后的和中，把每个 $[s_j,s_{j+1}]$ 内的权重替换为 $Y_{s_j}$。误差的模不超过 $\omega_Y(\delta)$ 乘以细化分割的未加权平方和，其中 $\delta$ 是粗网格的最大格长，
$$
\omega_Y(\delta)=\sup_{\substack{0\le u,v\le t\\|u-v|\le\delta}}|Y_u-Y_v|.
$$
这些未加权平方和的期望都等于 $\mathbb E\int_0^t H_s^2 ds$，由分段等距得到，故在概率上统一有界。又 $\omega_Y(\delta)\to0$ 几乎必然；先用 Markov 不等式把未加权和限制在一个大但固定的上界内，再令 $\delta$ 变小，便知这笔误差在概率上可以统一压小。

粗网格固定时，定理 6.3 应用于每个子时段（用同样的证明，或截取 $H$ 到该时段），各未加权的子时段平方和趋于 $\int_{s_j}^{s_{j+1}}H_s^2ds$ 于 $L^1$。乘有限的随机变量 $Y_{s_j}$ 并相加，得到概率收敛；即使 $Y_{s_j}$ 无确定上界，也可先限制到大而有限的绝对值范围。粗网格对应的极限量与 $\int_0^tY_sH_s^2ds$ 的差，不超过 $\omega_Y(\delta)\int_0^t H_s^2ds$，随 $\delta\downarrow0$ 几乎必然趋零。先固定足够细的粗网格，再令原分割变细，合并这些误差即得结论。

## 7.2 把随机过程中的漂移和噪声分开

**定义 7.3（本章的一维连续 Itô 过程）。** 设 $X_0$ 是有限的 $\mathcal F_0$ 可测实随机变量，$H\in\mathcal H_T$。设实过程 $b$ 渐进可测，即对每个 $t$，$b$ 在 $[0,t]\times\Omega$ 的限制对 $\mathcal B([0,t])\otimes\mathcal F_t$ 可测，并且 $\int_0^T|b_s|ds<\infty$ 几乎必然。令
$$
A_t=\int_0^t b_s\,ds,\qquad X_t=X_0+A_t+M_t^H .
$$
$A$ 适应且几乎必然连续，路径总变差不超过 $\int_0^T|b_s|ds$。本章只处理这一类过程；不会把结论外推到有跳跃的情形。

**定理 7.4（一维 $C^2$ Itô 公式）。** 对定义 7.3 中的 $X$ 与确定的实函数 $f\in C^2(\mathbb R)$，有
$$
f(X_t)=f(X_0)+\int_0^t f'(X_s)b_s\,ds
       +\int_0^t f'(X_s)H_s\,dB_s
       +\frac12\int_0^t f''(X_s)H_s^2\,ds
$$
几乎必然对所有 $t\in[0,T]$ 同时成立。若 $f'(X)H$ 在乘积测度下平方可积，随机积分是第六章的连续积分；否则这里使用下文通过函数截断定义的局部积分，不自动断言它为平方可积鞅。

**证明。** 先设 $f'$ 有界。则 $Y=f'(X)$ 满足引理 7.1。对每个确定的 $t>0$，在 $[0,t]$ 上逐段作二阶 Taylor 展开并相加：
$$
f(X_t)-f(X_0)
=\sum_i f'(X_{t_i})\Delta_i X
+\frac12\sum_i f''(X_{t_i})(\Delta_i X)^2
+\sum_i R_i .
$$
把一次项拆成漂移与随机积分的增量。对漂移，路径连续性使左端权重 $f'(X_{t_i})$ 在每段内一致逼近 $f'(X_s)$，误差用 $\int_0^t|b_s|ds$ 控制，所以收敛到 $\int_0^t f'(X_s)b_s\,ds$。对积分增量，由引理 7.1，极限是 $M_t^{f'(X)H}$。

记 $M=M^H$。由于 $A$ 路径连续且总变差有限，
$$
Q_\pi(A)\le\max_i|\Delta_i A|\int_0^t|b_s|ds\longrightarrow0
\quad\text{几乎必然}.
$$
而 $Q_\pi(M)$ 在概率上统一有界，由定理 6.3 或分段等距可知。由 Cauchy–Schwarz，
$$
\sum_i\big|(\Delta_i X)^2-(\Delta_i M)^2\big|
\le Q_\pi(A)+2\sqrt{Q_\pi(A)Q_\pi(M)}\longrightarrow0
\quad\text{于概率}.
$$
同一估计也使 $Q_\pi(X)$ 在概率上有界。$f''(X)$ 每条连续路径上有界，并且连续，故二次项换成 $M$ 的平方增量不会改变极限；由引理 7.2，它趋于 $\int_0^t f''(X_s)H_s^2ds$。

对余项，固定一条连续路径，$X$ 的值留在一个紧区间 $K$ 内。在 $K$ 上令 $\omega_{f'',K}$ 表示 $f''$ 的连续模量。Taylor 积分余项给出
$$
\sum_i |R_i|
\le \tfrac12\omega_{f'',K}\!\left(\max_i|\Delta_i X|\right)Q_\pi(X).
$$
前一因子沿路径趋零，后一因子在概率上有界，故全项趋零于概率。各极限合在一起，给出每个确定 $t$ 的几乎必然等式。各项都有连续路径（普通积分的被积函数沿路径绝对可积），所以在一个稠密的可数时刻集上取共同的全测集，即得到所有 $t$ 的同时成立。

再处理任意 $f\in C^2$。取 $0\le\chi\le1$ 的紧支撑光滑函数，在 $[-1,1]$ 上等于 $1$。对整数 $R\ge1$，令
$$
f_R(z)=f(0)+\int_0^z \chi(y/R)f'(y)\,dy .
$$
$f_R$ 在 $[-R,R]$ 上与 $f$ 及其前两阶导数相同，而 $f_R'$ 有界。令 $J^R=M^{f_R'(X)H}$。在事件 $E_R=\{\sup_{s\le T}|X_s|\le R\}$ 上，若 $S\ge R$，$f_R'$ 与 $f_S'$ 在整条路径上的取值相同。对任一确定 $t$，引理 7.1 中两组左端和在 $E_R$ 上相同，并分别在 $L^2$ 中趋于 $J_t^R,J_t^S$，所以两极限在 $E_R$ 上也几乎必然相同。对可数的 $R,S$ 和稠密时刻取交并用路径连续性，可在一个全测集上使这些一致性对所有时刻同时成立。

由于 $\bigcup_R E_R$ 的概率为 $1$，可以取 $J_t=\lim_{R\to\infty}J_t^R$，在例外路径取零。这是适应的连续过程：在各好路径上全区间的函数最终一致，再由逐时适应性和滤过完备性得到适应性。在 $E_R$ 上，它等于 $J^R$，不依赖满足这些截断条件的选择（比较两套截断时仍用相同的左端和）。这就是式中的局部积分。把已经证明的公式用于各 $f_R$，在 $E_R$ 上替换回 $f$，得到一般情形。

最后，若 $\mathbb E\int_0^T|f'(X_s)H_s|^2ds<\infty$，则 $f_R'(X)H\to f'(X)H$ 于 $L^2(ds\,d\mathbb P)$，因为 $|f_R'|\le|f'|$ 且逐点收敛。闭包性质说明极限属于 $\mathcal H_T$，定理 6.2 又使连续积分在平方的上确界范数下收敛。因此所定义的局部积分与普通 $L^2$ 积分不可区分。

**例 7.5（常漂移与常波动下的正弦）。** 取 $X_t=x+\mu t+\sigma B_t$，其中 $x,\mu,\sigma$ 为实常数。用 $f(z)=\sin z$，
$$
\sin X_t=\sin x+\sigma\int_0^t\cos X_s\,dB_s
+\int_0^t\left(\mu\cos X_s-\tfrac12\sigma^2\sin X_s\right)ds .
$$
二阶修正由系数的平方 $\sigma^2$ 决定，而不取决于 $\sigma$ 的正负。这里 $\cos X_s$ 有界，随机积分确为平方可积；在一般 $C^2$ 情形，是否可把随机积分的期望直接置为零，仍需检查可积性，不能只凭路径上公式成立。

若噪声部分是任意连续局部鞅，或者漂移是连续有限变差但不能写成 $\int b_s\,\mathrm ds$，可接读[第五十四章定理 54.5](54_continuous_local_martingale_bracket_and_ito_formula.md)。那里构造二次变差测度，并保留平方增量与有限变差部分之间的估计。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1（从公式得到 Brownian 的余弦平均）。** 固定实数 $\theta$。对 $X=B$ 应用本章公式于 $z\mapsto\cos(\theta z)$，证明 $m(t)=\mathbb E\cos(\theta B_t)$ 满足 $m(t)=1-\tfrac12\theta^2\int_0^t m(s)ds$，并解出 $m(t)$。注明哪里用到了普通平方可积的积分，而不是局部积分。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2（怎样消掉指数的漂移）。** 固定实数 $\lambda$，令 $Z_t=\exp(\lambda B_t-\lambda^2t/2)$。通过对 $X_t=B_t-\lambda t/2$ 应用本章公式，证明 $Z_t=1+\int_0^t\lambda Z_s\,dB_s$，检查该积分在有限时域上平方可积，并求 $\mathbb E Z_t$ 与 $\operatorname{Var}(Z_t)$。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3（线性回归到均值的随机过程）。** 设 $a>0$、$x,\sigma\in\mathbb R$，令
$$
X_t=e^{-at}\left(x+\sigma\int_0^t e^{as}\,dB_s\right).
$$
从有限分割上的乘积恒等式出发，证明 $X_t=x-a\int_0^t X_sds+\sigma B_t$ 对所有 $t$ 几乎必然同时成立。求其均值与方差。可以把因子的差作用在确定的 $e^{-at}$ 上，以免预先引用一般随机乘积公式。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4（绝对值的公式为什么多出一项）。** 对 $\varepsilon>0$ 定义 $f_\varepsilon(z)=\sqrt{z^2+\varepsilon^2}$。用本章的公式和第六章的极大估计，证明 $\operatorname{sgn}(B_s)$（在零处约定为零）属于 $\mathcal H_T$，并且
$$
L_t=|B_t|-\int_0^t\operatorname{sgn}(B_s)\,dB_s
$$
几乎必然为连续的非减非负过程。求 $\mathbb E L_t$。提示：把带 $f_\varepsilon''$ 的时间积分看作一族非减过程，并在平方的上确界范数下取极限；不预先使用局部时理论。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5（平滑观测的二次协变差）。** 在定义 7.3 的条件下，取 $f,g\in C^2(\mathbb R)$，并假设 $f',g'$ 有界。证明沿任意网格趋零的确定分割列，
$$
\sum_i\big(f(X_{t_{i+1}})-f(X_{t_i})\big)\big(g(X_{t_{i+1}})-g(X_{t_i})\big)
\longrightarrow\int_0^t f'(X_s)g'(X_s)H_s^2\,ds
$$
于概率。特别写出 $X=B$、$f=\sin$、$g=\cos$ 的极限。

</div>
