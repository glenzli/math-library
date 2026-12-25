# 第五十四章　一般连续鞅，怎样按二次变差积分

用一只确定的钟观看布朗运动。若这只钟在长时间里跑得很慢，路径的增量自然很小。更极端地，可以让钟的累计读数是一条连续的 Cantor 分布函数。钟仍在整个观察窗内走过了一单位，可它的增长集中在一套长度为零的时刻上。按普通时间的长度给随机积分记账，在这个例子里会漏掉全部波动。

[第六章](06_continuous_ito_integral_and_quadratic_variation.md)算出布朗积分的二次变差 $\int H^2\,\mathrm ds$，[第七章](07_ito_formula_for_continuous_ito_processes.md)用它计算复合函数的二阶修正。对一般连续局部鞅，先从路径的平方增量构造一只钟，再用这只钟度量被积函数的平方。这样得到的公式也适用于[第二十二章](22_continuous_martingale_quadratic_variation_clock.md)的布朗时间变换。

## 54.1 从平方增量造出一只钟

设 $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ 满足通常条件，即完备且滤过右连续。各连续过程均取连续版本，必要时在一个公共零集上修改。沿用[第八章](08_stopped_integrals_local_martingales.md)定义 8.2 的连续局部鞅。对停时 $\tau$，记 $M^\tau_t=M_{t\wedge\tau}$。停时的信息域为
$$
\mathcal F_\tau=\{E\in\mathcal F: E\cap\{\tau\le t\}\in\mathcal F_t\ \text{对每个 }t\ge0\}.
$$
若 $\tau$ 只取网格值 $t_i$，该条件等价于 $E\cap\{\tau=t_i\}\in\mathcal F_{t_i}$ 对每个 $i$ 成立，故可逐格检验。

下面用到连续鞅的停时规则。连续真鞅 $Y$ 在有限窗口 $[0,T]$ 内截停后仍为真鞅。对有限网格上的停止，逐格写增量就得到这个结论，因为继续观察的指标在左端已知。对任意停时，将 $\tau\wedge T$ 在网格上向上取整。若停时 $\sigma\le T$ 只取有限个值，则 $Y_\sigma=\mathbb E[Y_T\mid\mathcal F_\sigma]$，这可在 $\{\sigma=t_i\}$ 上逐块验证。固定可积量的这族条件期望一致可积。事实上，对任一此类条件期望 $U$ 和常数 $K,R>0$，
$$
\mathbb E[|U|;|U|>K]
\le \mathbb E[|Y_T|;|Y_T|>R]+R\,\mathbb E|Y_T|/K.
$$
先增大 $R$ 再增大 $K$ 即得。连续路径保证向上取整所得停止变量逐点收敛，所以也在 $L^1$ 中收敛，鞅等式随之成立。以局部化序列应用这个规则，知停止连续局部鞅仍是连续局部鞅。若局部鞅在每个有限窗口内有确定的绝对上界，便可在局部化序列上用支配收敛，得到真鞅。

**定理 54.1（连续局部鞅的括号）。** 设 $M$ 为实值连续局部鞅，$M_0=0$。存在唯一到不可区分的连续适应非减过程 $A$，$A_0=0$，使 $M^2-A$ 为局部鞅。对固定 $T<\infty$ 的确定分割 $\pi=\{0=t_0<\cdots<t_k=T\}$，令
$$
Q^\pi_t(M)=\sum_{i=0}^{k-1}(M_{t_{i+1}\wedge t}-M_{t_i\wedge t})^2,\qquad 0\le t\le T.
$$
当网格趋零时，$\sup_{t\le T}|Q^\pi_t(M)-A_t|$ 依概率趋零，称为在紧时间窗上一致依概率收敛。记 $[M]=\langle M\rangle=A$。任意停时 $\tau$ 满足 $[M^\tau]=[M]^\tau$。

**证明。** 先设在 $[0,T]$ 上 $|M|\le K$，且 $M$ 为真鞅。令
$$
J^\pi_t=\sum_i M_{t_i}(M_{t_{i+1}\wedge t}-M_{t_i\wedge t}).
$$
每一非零项的系数在该段开始时已知。条件均值为零给出 $J^\pi$ 是连续平方可积鞅。不同段的终点项在 $L^2$ 中正交，故 $\mathbb E(J^\pi_T)^2\le K^2\mathbb E M_T^2\le K^4$。平方差沿分割相加给出 $Q^\pi_t=M_t^2-2J^\pi_t$，包括最后一格只走到 $t$ 的情形。因此对所有 $\pi$ 有 $\mathbb E(Q^\pi_T)^2\le 10K^4$。

在两张网格 $\pi,\rho$ 的共同细化 $\eta$ 上，差 $J^\pi-J^\rho$ 的系数是两个旧左端读数的差，其绝对值至多为 $\omega_M(|\pi|+|\rho|)$，即 $M$ 在该时间尺度下的连续模量。用鞅增量正交性与 Cauchy–Schwarz，
$$
\mathbb E|J^\pi_T-J^\rho_T|^2
\le\mathbb E[\omega_M(|\pi|+|\rho|)^2 Q^\eta_T]
\le\big(\mathbb E\omega_M(|\pi|+|\rho|)^4\big)^{1/2}(10K^4)^{1/2}.
$$
第一因子趋零，由连续路径及上界 $2K$ 可用支配收敛。再以第六章引理 6.1 的极大不等式控制上确界。可从任一网格趋零的确定分割列选出子列 $(\pi_k)$，使
$$
\mathbb E\sup_{t\le T}|J^{\pi_{k+1}}_t-J^{\pi_k}_t|^2\le4^{-k}.
$$
于是相邻差上确界的一阶期望至多为 $2^{-k}$，可求和。由 Tonelli 定理，它们的上确界沿几乎每条路径也可求和，所以 $J^{\pi_k}$ 几乎必然一致收敛到连续适应过程 $J$。由上界及 Fatou 不等式，对任意网格趋零的分割，$J^\pi\to J$ 也在平方上确界范数中成立。确定时刻的 $L^2$ 收敛给出 $J$ 的鞅性质。

令 $A=M^2-2J$。如果在 $Q^\pi_t$ 中只保留已经走完的格子，则得到非减函数，而删去的末格平方不超过 $\omega_M(|\pi|)^2$。沿上面选定的分割列，两者一致趋于同一个 $A$，所以 $A$ 连续且非减。$M^2-A=2J$ 是鞅；平方上确界收敛也给出定理所述的概率收敛。

若连续非减的 $A,\widetilde A$ 都满足补偿条件，则 $D=A-\widetilde A$ 是零起点的连续局部鞅。把它停在 $A+\widetilde A$ 首次到达 $n$ 的时刻（也截到 $n$），所得过程是有界真鞅，总变差至多为 $n$。对其确定分割平方和，期望由正交性等于终点二阶矩。另一方面，平方和至多是最大增量绝对值乘 $n$，由连续性和支配收敛其期望趋零。因此该停止鞅为零。让 $n\to\infty$，得 $D=0$。这个唯一性论证只使用局部鞅性质。由停止规则，$(M^\tau)^2-A^\tau=(M^2-A)^\tau$ 也是局部鞅，所以已构造的括号在截停下相容。在各整数窗口重复有界情形的构造，唯一性使这些括号在重叠时段相同。

对一般的 $M$，用 $\sigma_n=\inf\{t:|M_t|\ge n\}\wedge n$。$M^{\sigma_n}$ 是有界真鞅，且 $\sigma_n\uparrow\infty$ 几乎必然。对 $m\ge n$，上面的停止规则与唯一性给出 $[M^{\sigma_m}]^{\sigma_n}=[M^{\sigma_n}]$。在一个公共全测集上，以这组等式把各停止括号拼成 $A$。在每个有限窗口，几乎每条路径最终无需再截停，所以拼接保有连续、适应和非减性质。补偿过程截在 $\sigma_n$ 后是鞅，故为局部鞅。对给定 $T$，在 $\{\sigma_n\ge T\}$ 上，$Q^\pi(M)$ 与 $Q^\pi(M^{\sigma_n})$ 一致，$A$ 与 $[M^{\sigma_n}]$ 也一致。先增大 $n$，再细化分割，得到一般情形的收敛。

这里连续非减的 $A$ 本身是可预测过程。若 $A\equiv0$，在有界的停止窗口内有 $\mathbb E(M^{\sigma_n}_t)^2=\mathbb E A_{t\wedge\sigma_n}=0$，因此 $M$ 不可区分地等于零。

## 54.2 用括号衡量一份可预测权重

对固定 $T$，将 $[0,T]\times\Omega$ 上由
$$
\{0\}\times E,\ E\in\mathcal F_0,\qquad
(s,t]\times E,\ 0\le s<t\le T,\ E\in\mathcal F_s
$$
这些集合生成的 $\sigma$-代数记为 $\mathcal P_T$。对它可测的过程称为**可预测过程**。左连续适应过程可用确定网格左端的过程逐点逼近，因而可预测。这适用于连续过程，也适用于停止指标 $\mathbf1_{\{0<s\le \tau\}}$。若一个过程只在逐时意义下适应，生成条件还未验证。

先取有界连续鞅 $M$、$M_0=0$，记 $A=[M]$。在 $\mathcal P_T$ 上定义有限测度
$$
\mu_A(D)=\mathbb E\int_0^T\mathbf1_D(s,\omega)\,\mathrm dA_s(\omega).
\tag{54.1}
$$
每条路径的 $A$ 诱导 Lebesgue–Stieltjes 测度，在 $0$ 无质量。这里使用[《测度与积分》定理 17.1](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/measure-and-integration/17_stieltjes_measures_and_bounded_variation.md#L9)。对确定时间区间积分的随机可测性来自 $A_t$ 的可测性，继而用单调类定理推广到乘积可测集。可列可加性由路径测度与单调收敛给出，有限性来自 $\mathbb EA_T=\mathbb EM_T^2$。

由生成矩形的指标组成的有限线性组合，在 $L^2(\mathcal P_T,\mu_A)$ 中稠密。具体地，指标落入该闭包的集合族包含全空间，并对取补和可数不交并封闭。后一性质是因为有限部分和在有限测度下趋于并集指标于 $L^2$。生成矩形（加上空集）对交封闭，应用[《测度与积分》引理 7.5 的 $\pi$–$\lambda$ 定理](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/measure-and-integration/07_product_measures_and_tonelli.md#L53)可推广到全部可预测集合，再用简单函数逼近。零时刻矩形没有质量，故可用时间阶梯
$$
H_s=\sum_i \xi_i\mathbf1_{(t_i,t_{i+1}]}(s),\qquad
\xi_i\ \text{有界且 }\mathcal F_{t_i}\text{ 可测}
$$
完成逼近。

**命题 54.2（按括号等距的积分）。** 对有界的 $M$ 和每个 $H\in L^2(\mathcal P_T,\mu_A)$，存在唯一的连续平方可积鞅 $H\cdot M$，由阶梯近似下的平方上确界范数收敛定义。它从零出发，并满足
$$
\mathbb E|(H\cdot M)_T|^2=\mathbb E\int_0^T H_s^2\,\mathrm dA_s,\qquad
[H\cdot M]_t=\int_0^t H_s^2\,\mathrm dA_s.
\tag{54.2}
$$
对停时 $\tau$，有 $(H\cdot M)^\tau=(\mathbf1_{\{s\le\tau\}}H)\cdot M$。若 $H$ 仅对 $\mu_{A^\tau}$ 平方可积，则仍有 $H\cdot M^\tau=(\mathbf1_{\{s\le\tau\}}H)\cdot M$。

**证明。** 对阶梯先定义 $(H\cdot M)_t$ 为系数乘各段截到 $t$ 的增量之和。鞅性质给不同段正交。由 $M^2-A$ 的鞅性质及 $M$ 的条件增量均值为零，
$$
\mathbb E[(M_t-M_s)^2\mid\mathcal F_s]=\mathbb E[A_t-A_s\mid\mathcal F_s].
$$
因此平方和的期望就是式（54.2）的第一个右端。再用 Doob 的极大不等式，阶梯间的积分平方期望上确界不超过输入差的 $L^2(\mu_A)$ 范数平方的四倍。和定理 54.1 一样，可以选一列相邻差的上确界期望可求和的近似，得到连续适应版本。所有近似都趋于同一个积分，鞅及等距性质由确定时刻的 $L^2$ 收敛保留。这样积分只依赖 $H$ 的 $\mu_A$-几乎处处等价类。

令 $Y=H\cdot M$。对任意 $E\in\mathcal F_s$，把 $\mathbf1_E\mathbf1_{(s,t]}H$ 代入等距。对于阶梯，这个积分的终值就是 $\mathbf1_E(Y_t-Y_s)$。乘指标不会放大 $L^2(\mu_A)$ 误差，所以一般 $H$ 也成立。由此得到
$$
\mathbb E[(Y_t-Y_s)^2;E]=\mathbb E\!\left[\int_s^t H_r^2\,\mathrm dA_r;E\right].
$$
也有 $\mathbb E[Y_s(Y_t-Y_s);E]=0$，因为 $Y_s$ 平方可积且 $Y$ 是鞅。于是 $Y^2-\int H^2\,\mathrm dA$ 是鞅，由定理 54.1 的唯一性得到括号公式。该路径积分适应且连续，分别由可预测过程在 $[0,t]$ 上的可测性和连续时钟没有原子得到。

停止公式先对向上网格取整的 $\tau\wedge T$ 验证。细化阶梯后，停止指标在每格左端已知，逐格相加给等式。对非阶梯 $H$ 按平方上确界估计取极限。取整网格继续变细时，右侧被积函数在 $L^2(\mu_A)$ 中收敛，由 $H^2$ 可积得到，左侧由路径连续趋向实际停止过程。另一个停止公式对阶梯就是停增量的定义。对一般 $H$，先在 $L^2(\mu_{A^\tau})$ 中作阶梯逼近。由于 $\int H^2\,\mathrm dA^\tau=\int\mathbf1_{\{s\le\tau\}}H^2\,\mathrm dA$，这组逼近截停后也能在 $L^2(\mu_A)$ 中取极限。

**推论 54.3（路径上有限能量的积分）。** 对一般连续局部鞅 $M$，若 $H$ 可预测，且 $C_t=\int_0^t H_s^2\,\mathrm d[M]_s$ 在每个有限窗口内几乎必然有限，则存在连续局部鞅 $H\cdot M$，满足 $[H\cdot M]=C$。停止等式在局部意义下仍成立。

**证明。** $C$ 连续适应且非减。用定理 54.1 的 $\sigma_n$，再停在 $C$ 首次达到 $n$ 的时刻，得到 $\tau_n=\sigma_n\wedge\inf\{t:C_t\ge n\}$。这些停时递增至无穷，$M^{\tau_n}$ 有界，且对 $\mu_{[M^{\tau_n}]}$ 的平方能量不超过 $n$。由命题 54.2 给出每个停止积分 $H\cdot M^{\tau_n}$。对于 $m\ge n$，该命题的两个停止等式使 $(H\cdot M^{\tau_m})^{\tau_n}=H\cdot M^{\tau_n}$。拼接这些连续过程得到唯一的局部积分，其括号按停止相容性等于 $C$。对任意额外的停时，先在 $\tau_n$ 前检查停止等式，再让 $n\to\infty$。

当 $M=B$ 时，$[B]_t=t$，所以可预测的平方可积输入用的是 $\mathbb P\,\mathrm ds$。第三章的闭包构造使用相同的阶梯积分和范数。若 $A$ 对长度测度奇异，就必须改用 $A$ 的测度。

**例 54.4（一只沿 Cantor 集增长的钟）。** 令 $C$ 为 $\sum_{j\ge1}2\xi_j/3^j$ 的分布函数，其中 $\xi_j$ 是独立公平零一变量。其分布集中在 Cantor 集 $K\subseteq[0,1]$。第 $n$ 步留下 $2^n$ 个长度为 $3^{-n}$ 的闭区间，各有质量 $2^{-n}$，所以 $K$ 的 Lebesgue 测度为零，而任一单点的分布质量也为零。于是 $C$ 连续，$C(0)=0$，$t\ge1$ 时 $C(t)=1$。

令 $M_t=B_{C(t)}$。因为 $C$ 确定且非减，在滤过 $\mathcal F^B_{C(t)}$ 下，$M$ 和 $M_t^2-C(t)$ 都是真鞅，$M$ 连续。由定理 54.1 的唯一性，$[M]=C$。确定过程 $\mathbf1_K(s)$ 可预测，因为 Borel 时间集可由确定区间生成。$\int_0^1\mathbf1_K(s)\,\mathrm dC(s)=1$，故 $\int_0^t(1-\mathbf1_K(s))\,\mathrm dM_s$ 的括号为零。因此 $\int_0^t\mathbf1_K(s)\,\mathrm dM_s=M_t$ 对所有 $t$ 同时成立。这个被积函数作为长度测度下的等价类是零，作为二次变差下的等价类却与常值一相同。

## 54.3 一般连续公式也可以从网格求和得到

**定理 54.5（连续局部鞅与有限变差的 Itô 公式）。** 令 $X_t=X_0+V_t+M_t$，其中 $X_0$ 是有限的 $\mathcal F_0$-可测实随机变量，$M$ 是零起点的连续局部鞅，$V$ 是零起点的连续适应过程且每个有限窗口内的路径总变差有限。另取一个连续适应的实过程 $D$，同样在每个有限窗口内路径总变差有限。给定 $f\in C^2(\mathbb R^2)$，有
$$
\begin{aligned}
f(X_t,D_t)-f(X_0,D_0)
={}&\int_0^t f_x(X_s,D_s)\,\mathrm dM_s
+\int_0^t f_x(X_s,D_s)\,\mathrm dV_s\\
&+\int_0^t f_y(X_s,D_s)\,\mathrm dD_s
+\frac12\int_0^t f_{xx}(X_s,D_s)\,\mathrm d[M]_s
\end{aligned}
\tag{54.3}
$$
几乎必然对所有 $t$ 同时成立。第一项用推论 54.3，后三项是路径上的 Lebesgue–Stieltjes 积分。取 $f(x,y)$ 与 $y$ 无关，得到通常的一维连续半鞅公式。

**证明。** 每个有限窗口内，$f_x(X,D)$ 是路径有界的连续可预测过程，其平方能量随 $[M]$ 有限；其他各积分也由连续性和有限变差而良定义。

固定确定的 $t$，用网格逐段展开 $f(X,D)$ 到二阶。对所有有限变差过程 $L$（这里用 $V,D$），有
$$
\sum_i(\Delta_i L)^2
\le \max_i|\Delta_i L|\ \operatorname{Var}_{[0,t]}(L)\longrightarrow0
\qquad\text{几乎必然}.
$$
而 $Q^\pi_t(M)$ 在概率上有界。由 Cauchy–Schwarz，含一个 $V$ 或 $D$ 增量的二阶交叉项绝对和都趋于零于概率。有界性在每条路径的紧值域上使用，乘这样的有限随机上界仍保留概率收敛。两变量 Taylor 余项绝对和至多是该值域包围盒上 Hessian 的连续模量（以最大增量为尺度）乘 $\frac12\sum_i((\Delta_i X)^2+(\Delta_i D)^2)$。前一个因子趋零，后一个在概率上有界，故余项趋零于概率。

对一次项，带 $V$ 和 $D$ 增量的左端和按路径收敛到相应 Stieltjes 积分。记 $H_s=f_x(X_s,D_s)$，用其左端阶梯 $H^\pi$ 处理带 $M$ 增量的和。令 $\rho_n=\sigma_n\wedge\inf\{s:|H_s|\ge n\}$。在 $0<s\le\rho_n$ 时，$H_s,H^\pi_s$ 的绝对值都不超过 $n$，因为阶梯的左端也在停止之前。若 $\rho_n=0$，停止括号为零。因此在 $\mu_{[M^{\rho_n}]}$ 下有统一的确定上界。又 $H^\pi$ 逐路径一致趋于 $H$，故在 $L^2(\mu_{[M^{\rho_n}]})$ 中收敛。阶梯系数在 $\rho_n$ 之后的值对积分没有贡献，可先把系数裁到 $[-n,n]$ 再使用命题 54.2 的阶梯公式。于是以 $M^{\rho_n}$ 作增量得到的左端和，收敛到 $(H\cdot M)_{t\wedge\rho_n}$。在 $\{\rho_n\ge t\}$ 上，这些左端和等于原来的和，停止积分等于 $(H\cdot M)_t$。给定 $t$，该事件的概率随 $n\to\infty$ 趋于一，故原来的一次项收敛于概率。

最后仅余带连续权重 $G=f_{xx}(X,D)$ 的平方增量和 $\sum_i G_{t_i}(\Delta_i M)^2$。先固定一个有限粗网格，把它的节点插进细分割。由连续性，插入每个节点的平方和改变量趋零，因为涉及的增量都落在一个细格内，且路径权重在有限窗上有界。在共同细化上，改用粗格左端权重的误差至多是 $G$ 在粗网格尺度下的连续模量乘未加权平方和。后者在概率上有界。先取细分割的极限，各粗区间上的未加权平方和由定理 54.1 收敛到 $[M]$ 在该区间的增量。再缩小粗网格，权重误差消失，粗格极限和按 Stieltjes 积分收敛到 $\int G\,\mathrm d[M]$。这给出式（54.3）在确定 $t$ 上几乎必然成立。两边都是连续过程，所以在可数稠密时刻同时成立便推出全部时刻的等式。

例如令 $X=M$、$D=[M]$，用式（54.3）处理 $e^{i\lambda x+\lambda^2y/2}$ 的实部和虚部。由 $\partial_y+\frac12\partial_{xx}$ 在该函数上为零，所得复过程是局部鞅。若停在括号 $[M]$ 首次达到 $U$ 以前，它的模长有确定上界 $e^{\lambda^2U/2}$，因此可作为一致可积鞅取样。这是第二十二章从一般连续局部鞅读出新时钟下正态增量的计算。

## 习题

[查看本章题解](SOLUTIONS.md#第五十四章)

<div data-mb-exercise="ch54-ex01">

**练习 54.1（停在两面墙之间）。** 令 $\tau=\inf\{t:|B_t|\ge1\}$，$M=B^\tau$。求 $[M]_t$ 和 $(M\cdot M)_t$，并核对 $\mathbb E M_t^2$ 与 $\mathbb E(t\wedge\tau)$ 的关系。

</div>

<div data-mb-exercise="ch54-ex02">

**练习 54.2（快钟上逐渐变大的权重）。** 令 $M_t=B_{t^2}$，取滤过 $\mathcal F^B_{t^2}$，$Y_t=\int_0^t s\,\mathrm dM_s$。求 $Y_t$ 的分布、它的括号以及 $Y_t$ 与 $M_t$ 的协方差。

</div>

<div data-mb-exercise="ch54-ex03">

**练习 54.3（按秒看为零的时间集）。** 使用例 54.4 的 $K,C,M$，令 $H=3\mathbf1_K+7\mathbf1_{K^c}$。在 $[0,1]$ 上按普通长度看，$H$ 与哪个常值过程等价？按 $\mu_{[M]}$ 看又与哪个常值过程等价？求 $H\cdot M$ 及其括号。

</div>

<div data-mb-exercise="ch54-ex04">

**练习 54.4（两次停时之间的增量）。** 设 $\tau\le\sigma$ 为停时，令 $H_s=\mathbf1_{\{\tau<s\le\sigma\}}$。证明 $H$ 可预测且 $H\cdot M=M^\sigma-M^\tau$。求其括号，并说明 $[M]^\sigma=[M]^\tau$ 时的结论。

</div>

<div data-mb-exercise="ch54-ex05">

**练习 54.5（在奇异时钟上消掉漂移）。** 使用例 54.4 的 $M,C$。令 $X_t=M_t+C(t)$、$D_t=C(t)$，求 $e^{-D_t/2}\exp(X_t- D_t)$ 的 Itô 公式。判断它是否为真鞅，求其固定时刻的期望。

</div>
