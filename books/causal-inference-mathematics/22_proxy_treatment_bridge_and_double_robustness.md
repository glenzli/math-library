# 第二十二章　一边用结果桥，一边用行动桥，错一边会怎样

上一章从两支代理仪表的读数解出一个结果桥，可以把在某种工艺下观察到的结果运回整个车间。但同一组代理还可以从另一侧工作：给实际采用该工艺的样本加权，让它们在另一支仪表的总体分布上重新对齐。本章把两种桥合到一个估计式里。若其中一支桥的方程拟合错了、另一支仍正确，平均目标不变；若两支都稍有误差，剩下的是两个误差的乘积，而不是必须分别承担两次一阶偏差。

## 22.1　行动桥对齐的是代理总体分布

沿用[上一章](21_proxy_outcome_bridges_and_finite_completeness.md)的有限代理模型，固定工艺 $a$，记 $I_a=\mathbf1_{\{A=a\}}$、$e_a(W)=\mathbb P(A=a\mid W)$。潜态正性和代理条件独立保证 $e_a(W)>0$ 几乎必然。设 $q_a$ 是 $Z$ 的一个有限值函数，考虑可观测方程
$$
\mathbb E[q_a(Z)\mid W,A=a]=\frac1{e_a(W)}.
\tag{22.1}
$$
这就是行动桥（也译处理桥）。其同义形式为 $\mathbb E[I_a q_a(Z)\mid W]=1$：在每一类 $W$ 中，实际工艺样本经过加权后，该条件层的总权重恰与整个总体对齐。

**命题 22.1（潜态加权给出行动桥）。** 若 $R_a(z,u)=\mathbb P(U=u\mid Z=z,A=a)$ 满列秩，则存在一个 $q_a$ 满足
$$
\mathbb E[q_a(Z)\mid U,A=a]=1/\mathbb P(A=a\mid U),
\tag{22.2}
$$
因而满足 (22.1)。

**证明。** 写 $S_a(u,z)=\mathbb P(Z=z\mid U=u,A=a)$。在观察为正概率的行列上，由 Bayes 公式，$S_a$ 是 $R_a^\top$ 左右分别乘可逆对角矩阵 $\operatorname{diag}(\mathbb P(U\mid A=a))^{-1}$、$\operatorname{diag}(\mathbb P(Z\mid A=a))$ 得到的。故 $S_a$ 满行秩，线性系统 $S_aq_a=1/\mathbb P(A=a\mid U)$ 有解。若有 (22.2)，由 $W\perp(A,Z)\mid U$，
$$
\mathbb E[I_a q_a(Z)\mid U,W]
=\mathbb P(A=a\mid U)\mathbb E[q_a(Z)\mid U,A=a]=1.
$$
再条件于 $W$ 得观测方程。

行动桥不是把 $\mathbb P(A=a\mid Z)$ 逐点取倒数。那种朴素权重对齐的是 $Z$ 的分布，而 (22.1) 特意要求对齐另一个代理 $W$。行动桥也不一定非负：这种线性校准需满足矩方程，不是在为每一项定义一个新的抽签概率。

## 22.2　两支桥各自消去一个一阶项

设存在正确的结果桥 $h_a^\star$ 与行动桥 $q_a^\star$，并且上一章的条件让 $\psi_a=\mathbb E h_a^\star(W)$。对任意候选有限函数 $h,q$，定义一条观测给出的增广值
$$
\varphi_a(h,q)=h(W)+I_a q(Z)\,[Y-h(W)].
\tag{22.3}
$$

**定理 22.2（双稳健与精确乘积余项）。** 在上述条件下，
$$
\mathbb E\varphi_a(h,q)-\psi_a
=-\mathbb E\big[I_a(q-q_a^\star)(Z)(h-h_a^\star)(W)\big].
\tag{22.4}
$$
因此当任一候选桥等于正确桥，另一支即使错误，增广值期望仍是 $\psi_a$。若两支都近似，偏差绝对值至多
$$
\mathbb P(A=a)\,\|q-q_a^\star\|_{L^2(Z\mid A=a)}
                      \|h-h_a^\star\|_{L^2(W\mid A=a)}.
\tag{22.5}
$$

**证明。** 结果桥方程表示 $\mathbb E[Y-h_a^\star(W)\mid A=a,Z]=0$，所以对任意 $q$，$\mathbb E[I_a q(Z)(Y-h_a^\star(W))]=0$。另一边由 (22.1)，对任意 $v(W)$ 都有 $\mathbb E[I_a q_a^\star(Z)v(W)]=\mathbb E v(W)$。把 $h$ 写成 $h_a^\star+(h-h_a^\star)$ 代入 (22.3)，取期望减去 $\psi_a$ 后，去掉第一个零均值项，得
$$
\mathbb E(h-h_a^\star)
-\mathbb E[I_a q(Z)(h-h_a^\star)]
=\mathbb E[I_a(q_a^\star-q)(Z)(h-h_a^\star)(W)] .
$$
这就是 (22.4)。最后条件于 $A=a$ 对两个误差的乘积使用 Cauchy–Schwarz；不需要它们独立，得到 (22.5)。

这里的“双稳健”是在识别条件成立后，对两种桥函数的建模误差有一定抵抗力。它不意味着可以同时违反两支代理应该满足的结构条件，也不意味着看见一个数恰好变化很小就检验了这些结构。若在一批数据上训练桥、用独立的另一批数据计算均值，(22.4) 可以条件于训练数据来解释估计的偏差；从这里得到根号样本量的区间还要控制评估方差、估计值的随机波动和识别的强度。

## 22.3　用矩阵看见为什么“两边都有相同的弱方向”

在 $A=a$ 的条件分布下定义 $Th(Z)=\mathbb E[h(W)\mid Z,A=a]$。令 $T^*q(W)=\mathbb E[q(Z)\mid W,A=a]$，则
$$
\mathbb E[(Th)(Z)q(Z)\mid A=a]
=\mathbb E[h(W)q(Z)\mid A=a]
=\mathbb E[h(W)(T^*q)(W)\mid A=a].
$$
也就是说两支桥分别求这个条件算子与其伴随的逆；它们的目标右端分别为 $g_a(Z)$ 与 $1/e_a(W)$。在有限状态下，以条件概率的平方根重标各坐标后，二者对应矩阵的一对转置，有相同的非零奇异值。若某个条件方向极弱，两边在该方向求逆都可能产生大系数。一个估计式能消掉一阶偏差，并不能阻止权重波动本身变大；在具体数据上仍应报告代理能区分到什么程度。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 对[上一章](21_proxy_outcome_bridges_and_finite_completeness.md)的例 21.2，固定 $a=1$，直接由 (22.2) 解出 $q_1(0),q_1(1)$。验证在两类潜态中，$\mathbb E[I_1q_1(Z)\mid U]$ 都为一。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 对同一模型，若候选桥分别是 $h=h_1^\star+u$、$q=q_1^\star+v$，其中 $u,v$ 是常数，求增广估计的偏差。代入 $u=0.2,v=0.5$ 计算数值。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 仍用例 21.2。若错把行动桥设为 $q(Z)=1/\mathbb P(A=1\mid Z)$，先求两个 $q$ 值，再算 $\mathbb E[I_1q(Z)\mid W=1]$，并判断此权重能否作正确行动桥。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 设桥在一批独立训练数据上估计，评估样本量为 $n$。若训练得到的两支桥误差各是 $o_{\mathbb P}(n^{-1/4})$（用 (22.5) 的范数），求条件偏差的阶。若一支零误差但另一支权重可能非常大，能否由此保证区间也非常窄？

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 在例 21.2 中只把 $\mathbb P(Z=1\mid U=0),\mathbb P(Z=1\mid U=1)$ 改为 $0.49,0.51$。再解 (22.2) 并与练习 22.1 比较。为何负权重本身不违反桥的定义，却会提醒我们方差可能很大？

</div>

## 继续阅读

Yifan Cui、Hongming Pu、Xu Shi、Wang Miao 与 Eric Tchetgen Tchetgen，[Semiparametric Proximal Causal Inference](https://doi.org/10.1080/01621459.2023.2191817)，Journal of the American Statistical Association，2024。
