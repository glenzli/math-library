# 第四十九章　拟合了一个风险比，怎样检查它是否随时间变

两种轴承都从安装时开始计时。用 Cox 模型拟合后，得到一个可以报告的风险比。但在头几次故障中，第一种轴承比模型所预期的更少出现，在后几次故障中却更常出现。总的故障次数可能符合拟合值，早段和晚段的偏差仍有可能各朝一个方向。要检查看起来反转的这一段关系，须先确定每次故障的比较对象，再扣掉已经用来估计常数风险比的那份信息。

## 49.1 故障发生时，实际成员离风险集的平均有多远

沿用[第六章](06_cox_partial_likelihood.md)的连续事件时间、共同起点和右删失条件，设固定协变量 $x_i\in\mathbb R$，给定协变量后各设备的潜在故障时间相互独立、整组删失日程与整组故障时间独立。考虑两参数模型
$$
\lambda(t\mid x)=\lambda_0(t)\exp\{x[\beta+\gamma g(t)]\},
\qquad (\beta,\gamma)\in\mathbb R^2.
\tag{49.1}
$$
此处 $\lambda_0$ 非负、可测且局部可积，$g:[0,\infty)\to\mathbb R$ 是事先选定的有界 Borel 函数，例如越过某个使用期限的指标函数。零假设是 $\gamma=0$，此时 $\beta$ 可以取未知的任意常数。约定风险均为零的时刻不取风险率的比值。只处理无并列故障的连续模型。

对第 $j$ 起可见故障，记时刻为 $t_j$，身份为 $i_j$，事前风险集为 $R_j$。记 $g_j=g(t_j)$、$\eta_j=\beta+\gamma g_j$。在某段起点 $s$ 之后、下一次计划删失之前，令 $R$ 为起点的风险集。条件在已有退出记录和删失日程上，$R$ 中各设备继续独立，各自条件在活过 $s$。写 $S_i(t)=\exp(-\int_0^t\lambda(u\mid x_i)\,\mathrm du)$，整组都活到 $t$ 的条件概率为 $Q(t)=\prod_{i\in R}S_i(t)/S_i(s)$。于是下一起故障的联合时间与身份密度是 $Q(t)\lambda_0(t)e^{x_i(\beta+\gamma g(t))}$，因为身份 $i$ 提供其密度，其余成员提供存活函数。对身份求和再相除，在总事件密度为正的时刻得到身份分配。若该段内观察到第 $j$ 起故障，则 $R_j=R$，相应的概率为
$$
p_{ij}(\beta,\gamma)
=\frac{e^{x_i\eta_j}}{\sum_{k\in R_j}e^{x_k\eta_j}},\qquad i\in R_j.
\tag{49.2}
$$
删失改变后续的 $R_j$，每起故障都用自己事件前的风险集。式（49.2）是给定此前记录和本次故障时刻的身份分配。给出后续风险集会暴露此前发生过哪些故障，因而不能用这个式子把给定全部风险集后的身份当作独立样本。

**定义 49.1（Schoenfeld 残差）。** 在 $\gamma=0$ 处，记第 $j$ 个风险集的加权均值和方差为
$$
\bar x_j(\beta)=\sum_{i\in R_j}p_{ij}(\beta,0)x_i,\qquad
v_j(\beta)=\sum_{i\in R_j}p_{ij}(\beta,0)[x_i-\bar x_j(\beta)]^2.
$$
事件残差为 $r_j(\beta)=x_{i_j}-\bar x_j(\beta)$。若模型的真系数是常数 $\beta$，则在式（49.2）的逐次条件分配下，$r_j(\beta)$ 的均值为零、方差为 $v_j(\beta)$，这直接来自加权均值与方差的定义。风险集中所有 $x_i$ 相同时，事件残差和方差均为零。通常画的是拟合后各对 $(t_j,r_j(\widehat\beta))$。正残差表示当次出现的设备，其协变量值高于拟合模型在该风险集中的预期。

## 49.2 常系数已经估过，要从时序对照中扣掉它

由式（49.2）得到部分对数似然
$$
\ell(\beta,\gamma)=\sum_j\left[x_{i_j}(\beta+\gamma g_j)
-\log\sum_{i\in R_j}e^{x_i(\beta+\gamma g_j)}\right].
$$
没有可见故障时取空和零，无法由此估计风险比。沿用第六章的观测信息，即负 Hessian。

**命题 49.2（两列得分与去掉常系数后的信息）。** 在 $(\beta,0)$ 处，得分和观测信息分别是
$$
U_\beta=\sum_j r_j(\beta),\qquad U_\gamma=\sum_j g_jr_j(\beta),\qquad
I=\sum_j v_j(\beta)\begin{pmatrix}1&g_j\\g_j&g_j^2\end{pmatrix}.
\tag{49.3}
$$
当 $I_{\beta\beta}=\sum_j v_j(\beta)>0$ 时，令
$$
\bar g_v=\frac{\sum_j v_j(\beta)g_j}{\sum_j v_j(\beta)},\qquad
S(\beta)=\sum_j(g_j-\bar g_v)r_j(\beta),\qquad
J(\beta)=\sum_j v_j(\beta)(g_j-\bar g_v)^2 .
\tag{49.4}
$$
则 $S=U_\gamma-\bar g_v U_\beta$，且 $J=I_{\gamma\gamma}-I_{\gamma\beta}^2/I_{\beta\beta}$。在部分似然的零假设拟合存在有限最大点 $\widehat\beta$ 时，$S(\widehat\beta)=U_\gamma(\widehat\beta,0)$。若 $J(\widehat\beta)>0$，可形成一维得分统计量 $Q=S(\widehat\beta)^2/J(\widehat\beta)$。

**证明。** 对每个似然项把 $\eta_j$ 当作标量求导。一次导数是故障协变量减去该风险集的加权平均，二次导数是加权方差的相反数，见第六章命题 6.4。$\eta_j$ 对 $(\beta,\gamma)$ 的梯度为 $(1,g_j)^\top$，代入链式法则即得到式（49.3）。对给定 $\beta$，信息的二次型可配方为
$$
I_{\beta\beta}(u+\bar g_v w)^2+J(\beta)w^2
\qquad(u,w\in\mathbb R).
$$
允许常系数方向的增量 $u$ 同时调整时，给定时变方向的增量 $w$ 留下的曲率就是 $J(\beta)w^2$。式（49.4）对得分的同一项调整给出 $S$。在有限的零假设最大点，$U_\beta=0$，所以拟合残差之和为零，且调整前后的时变得分相同。其分母仍是调整后的信息 $J$。

若 $\sum_jv_j(\beta)=0$，所有故障风险集内部的 $x_i$ 都相同，部分似然同时缺少两个参数的信息。若有可比较的风险集，但 $g_j$ 在所有 $v_j(\beta)>0$ 的故障时刻都取同一个值 $c$，则 $J(\beta)=0$。这些风险集中的似然项只含 $\beta+c\gamma$，因此两个参数无法由该部分似然分别识别。即使整段时间上的 $g$ 有起伏，起伏若都落在缺少比较的时刻，也没有时序信息。反过来，若有两个可比较风险集的 $g_j$ 不同，则 $J(\beta)>0$ 对任意有限 $\beta$ 成立。这个条件保证有时序曲率，有限的零假设拟合仍需检查分离，见[第十五章](15_cox_likelihood_existence_and_separation.md)。

例如为早晚两段事先选 $g(t)=\mathbf1_{\{t>a\}}$。即使 $U_\beta(\widehat\beta,0)=0$，晚段残差之和可以很大；早段和晚段各自的信号会在无权总和里相抵。$S$ 对应指定的 $g$ 方向，换成另一种偏差形状可能有不同的敏感度。原始残差的定义见 [Schoenfeld，*Biometrika* 69(1), 239–241（1982）](https://academic.oup.com/biomet/article-abstract/69/1/239/243012)。时间加权得分与残差诊断的联系见 [Grambsch 与 Therneau，*Biometrika* 81(3), 515–526（1994）](https://academic.oup.com/biomet/article-abstract/81/3/515/257037)及其[勘误](https://doi.org/10.1093/biomet/82.3.668)。以下校准直接从独立重复试验推出。

## 49.3 每对只比第一次故障，怎样为得分定尺度

设计若干相互独立且同分布的成对试验，每对有一件 $x=0$ 和一件 $x=1$ 的设备，从同一试验年龄零启动。每对内部的潜在故障时间独立，按式（49.1）分布，观察到第一起故障后就结束这一对。这里首故障前无删失，设 $\int_0^\infty\lambda_0(t)\,\mathrm dt=\infty$，使首故障几乎必然可见。记第 $i$ 对的首故障年龄为 $T_i$，$Y_i=1$ 表示首故障属于 $x=1$，令 $W_i=g(T_i)$。在 $\gamma=0$ 下，式（49.2）给出
$$
\mathbb P(Y_i=1\mid T_i)=p,\qquad p=\frac{e^\beta}{1+e^\beta}.
$$
所以身份 $Y_i$ 与 $T_i$ 独立，也与 $W_i$ 独立。各对构成独立重复的观测 $(W_i,Y_i)$。在一般的时变模型中，给定 $T_i=t$ 的成功概率则为 $e^{\beta+\gamma g(t)}/(1+e^{\beta+\gamma g(t)})$。

**定理 49.3（独立配对试验的零假设极限）。** 设共有 $m\ge1$ 对设备，$\operatorname{Var}(W_1)=s_W^2>0$，$g$ 有界，真模型为 $\gamma=0$、$\beta$ 有限。记 $\bar Y=m^{-1}\sum_i Y_i$、$\bar W=m^{-1}\sum_i W_i$，定义
$$
S_m=\sum_i(W_i-\bar W)(Y_i-\bar Y),\qquad
J_m=\bar Y(1-\bar Y)\sum_i(W_i-\bar W)^2 .
\tag{49.5}
$$
在 $J_m>0$ 时取 $Q_m=S_m^2/J_m$。在 $J_m=0$ 时约定 $Q_m=0$，并标记无法给时序得分定尺度。则 $m\to\infty$ 时 $Q_m\Rightarrow\chi_1^2$，亦即趋于一个标准正态变量的平方的分布。

**证明。** 在零假设下每一对的风险集相同，拟合 $\widehat p=\bar Y$，故有限的 $\widehat\beta=\log(\bar Y/(1-\bar Y))$ 存在时，式（49.4）中的 $v_j=\bar Y(1-\bar Y)$，$\bar g_v=\bar W$。这给出式（49.5）。

记 $\mu=\mathbb EW_1$。从样本中心换到总体中心，
$$
\frac{S_m}{\sqrt m}
=\frac1{\sqrt m}\sum_i(W_i-\mu)(Y_i-p)
-\sqrt m(\bar W-\mu)(\bar Y-p).
$$
两个均值偏差各有 $m^{-1/2}$ 量级，用 Chebyshev 不等式可知它们的乘积乘 $\sqrt m$ 后依概率趋零。第一项用[一维独立同分布中心极限定理](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/probability-and-statistics/10_de_moivre_laplace_from_characteristic_functions.md#L20)。其中每个乘积有界，期望为零，且因身份与年龄独立，方差为 $p(1-p)s_W^2>0$。

分别对有界的 $Y_i,W_i,W_i^2$ 用弱大数律，得到 $\bar Y\to p$ 和 $m^{-1}\sum_i(W_i-\bar W)^2\to s_W^2$，故 $J_m/m\to p(1-p)s_W^2$，均为依概率收敛。特别地，约定取零的事件概率趋于零。由于 $S_m/\sqrt m$ 在概率上有界，$\sqrt{J_m/m}$ 可在除法中用其正的极限代换，误差依概率趋零。得到 $S_m/\sqrt{J_m}$ 的标准正态极限，再取平方即得结论。

同一队列的后续风险集随失败和删失改变，仍可算式（49.3）–（49.4）。要校准一般队列的 $Q$，还需该抽样设计下的联合得分极限、风险集信息收敛和零假设拟合的相合性。定理 49.3 的独立重复来自不同设备对；同一队列中的各事件没有这样的独立性。

**例题 49.4（八对轴承的早晚对照）。** 设先选定年龄分界 $a$。八对试验中，四对在早段发生首故障，身份是 $0,0,0,1$。另四对在晚段发生，身份是 $1,1,1,0$。用 $\{t>a\}$ 的指标作 $g$。因四次首故障属于 $x=1$，拟合 $\widehat\beta=0$。早段残差之和为 $1-4/2=-1$，晚段为 $3-4/2=1$。虽然无权残差之和为零，时序得分是 $S_m=1$。每次事件的 $v=1/4$，故 $J_m=8(1/4)(1/2)^2=1/2$，得到 $Q_m=2$。若将 $g$ 取成常数，全部时序曲率消失。

在这八对中还可作精确核对。给定首故障年龄与总共有四个身份 $1$，在比例风险零假设下，这四个身份的位置在 $\binom84$ 种选法中等概率。晚段的身份 $1$ 个数 $K$ 有
$$
\mathbb P(K=k\mid T_1,\ldots,T_8,\ \textstyle\sum_iY_i=4)
=\frac{\binom4k\binom4{4-k}}{\binom84},\qquad 0\le k\le4.
$$
两侧按 $|K-2|$ 排序，观测 $K=3$ 的精确尾概率是 $(1+16+16+1)/70=17/35$。这个有限样本概率来自事件身份的条件分配。定理 49.3 则描述配对试验数增大时的分布。

## 习题

[查看本章题解](SOLUTIONS.md#第四十九章)

<div data-mb-exercise="ch49-ex01">

**练习 49.1（风险集里的加权中心）。** 一个风险集的协变量为 $-1,0,1$，在 $\beta=\log2$、$\gamma=0$ 下观察到 $x=1$ 的设备故障。求三种身份的条件概率、残差和信息 $v$，并逐项核对残差的条件均值为零。

</div>

<div data-mb-exercise="ch49-ex02">

**练习 49.2（大风险集也未必提供较多变异）。** 两个独立小试验各观察一起故障。风险集的协变量分别是 $(-1,1)$ 和 $(0,0,1,1)$，故障协变量分别为 $1,0$，而 $g$ 分别为 $0,2$。在候选 $\beta=0$ 处算出 $U_\beta,U_\gamma,\bar g_v,S,J$。

</div>

<div data-mb-exercise="ch49-ex03">

**练习 49.3（重新给时间分数定原点）。** 假定 $J(\widehat\beta)>0$，将预选的时间函数换成 $a+b g(t)$，其中 $b\ne0$。说明这如何改变 $S(\widehat\beta)$、$J(\widehat\beta)$ 及其平方标准化统计量。若 $b=0$，能否识别时变系数？

</div>

<div data-mb-exercise="ch49-ex04">

**练习 49.4（六对试验的精确检验）。** 预定早晚分界后得到六对试验，早段三对的首故障身份均为 $0$，晚段三对均为 $1$。计算式（49.5）。在零假设下固定六个故障年龄和总成功数，计算按早晚差的绝对值排序的精确双侧尾概率。

</div>

<div data-mb-exercise="ch49-ex05">

**练习 49.5（固定方向的信号）。** 在相同的独立配对设计下，真系数为 $\beta+\gamma g(t)$，$\gamma\ne0$，仍有 $\operatorname{Var}(W)>0$。设 $Y$ 是一对的首故障身份。证明 $\operatorname{Cov}(W,Y)$ 与 $\gamma$ 同号，并求 $Q_m/m$ 的概率极限。可用一份独立的 $W'$ 来展开协方差。

</div>
