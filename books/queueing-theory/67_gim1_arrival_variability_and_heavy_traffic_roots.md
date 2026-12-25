# 第六十七章　平均到达速度不变，间隔波动能让拥堵增长多少

同样平均每十分钟到来一位顾客，规律地到来与几位接得很紧、偶尔又很久没人来，并不是一回事。上一章给出了非泊松到达、指数服务时的几何根，变化的整个到达分布都压进了一个 Laplace 变换。现在利用该根，既可直接比较固定平均值下的到达规律，也能在接近满负载时看出为什么间隔二阶矩决定常见的拥堵尺度，以及没有二阶矩时会出现什么改变。

## 67.1 到达间隔的波动增大，几何根怎样变化

沿用[第六十六章](66_gim1_geometric_arrival_root_and_calendar_law.md)，固定服务速率 $\mu$ 与平均到达间隔 $m$，满足 $\mu m>1$。比较两个严格正的间隔分布 $A_1,A_2$，设它们的均值相同，且对每个 $s>0$ 有
$$
\mathbb E e^{-sA_1}\le\mathbb E e^{-sA_2}.
$$
例如若 $A_2$ 在凸序下比 $A_1$ 更分散（每个具有有限期望的凸函数的期望不减），则该条件成立。因为函数 $a\mapsto e^{-sa}$ 是凸函数。

**命题 67.1（Laplace 排序传到拥堵）。** 上述条件推出两个内部根 $\sigma_1\le\sigma_2$。相应的到达前队长、日历队长与逗留时间，在通常随机序下都随 $\sigma$ 增大。

**证明。** 在 $z=\sigma_1$ 处，第二种分布的 $F_2(z)=\varphi_2(\mu(1-z))-z$ 非负。上一章的严格凸性证明说明 $F_2$ 在内部根的左边为正、右边直到一以前为负，所以 $\sigma_1$ 不超过 $\sigma_2$。到达队长的尾为 $\sigma^k$，日历队长的尾为固定的 $\rho$ 乘 $\sigma^{k-1}$，逗留时间的尾为 $e^{-\mu(1-\sigma)t}$。三者都随 $\sigma$ 非减。$\square$

用 Jensen 不等式，固定 $m$ 时的最小 Laplace 变换由确定间隔 $A=m$ 取得；严格凸性还说明非退化间隔的变换在每个 $s>0$ 都严格较大。因此确定间隔对应这组指数服务模型中最小的 $\sigma$ 和更短的平均等待。这个比较只针对给定服务与更新到达的队列，不声称任何实际数据只需方差便可排序：命题使用的是整个 Laplace 变换的序。

## 67.2 二阶矩有限：接近满负载的根移动量

保持间隔分布不变，令 $\mu\downarrow\mu_c=1/m$。定义
$$
\delta=1-\sigma,\qquad \eta=1-\rho,\qquad m_2=\mathbb E A^2.
$$
当 $\mu\downarrow\mu_c$ 时有 $\delta\to0$。若有子序列的根离一有正距离，利用连续性，它会给临界值 $\mu_c$ 的一个内部零点。可临界时 $F'(1-)=0$，严格凸性给 $F(z)>0$ 对所有 $z<1$ 成立（在零端也为正），矛盾。

**定理 67.2（二阶矩决定常规重流量尺度）。** 若 $m_2<\infty$，则
$$
\frac{\delta}{\eta}\longrightarrow\frac{2m^2}{m_2}
=\frac2{1+c_a^2},\qquad c_a^2=\frac{\operatorname{Var}(A)}{m^2}.
$$
特别地，对于到达者逗留时间 $T$，
$$
\eta T\ \Rightarrow\ \operatorname{Exp}\left(\frac{2\mu_c}{1+c_a^2}\right).
$$

**证明。** 对 $s\downarrow0$，Taylor 展开并用 $A^2$ 支配余项，可得 $1-\varphi(s)=ms-m_2s^2/2+o(s^2)$。根方程为 $\delta=1-\varphi(\mu\delta)$，除以 $\delta$ 后
$$
\mu m-1=\frac{\mu^2m_2}2\delta+o(\delta).
$$
又 $\eta=(\mu m-1)/(\mu m)$，故得到比率。上一章已证明 $T$ 的速率恰为 $\mu\delta$；放大 $T$ 为 $\eta T$ 之后速率为 $\mu\delta/\eta$，直接给所需弱极限。$\square$

此处并没有用队列长度的扩散近似，而是用一个精确稳态根证明重流量。等待时间 $W$ 与逗留时间的差是本项服务，乘上 $\eta$ 后趋于零，所以二者在这个尺度上有相同的极限。若要比较不同间隔分布在临界附近的代价，可以看无量纲变异系数 $c_a^2$；若负载没有趋近一，就仍需原根方程，不应把局部展开当作精确尾概率。

## 67.3 没有二阶矩时，根比常规尺度更靠近一

若 $\mathbb EA^2=\infty$，仍然有 $\delta\to0$。定义
$$
J(s)=\mathbb E(e^{-sA}-1+sA)\ge0.
$$
根方程恰给 $\mu m-1=J(\mu\delta)/\delta$。而 $J(s)/s^2\to\infty$，由 Fatou 引理即可：非负被积函数除以 $s^2$ 逐点趋于 $A^2/2$。于是 $(\mu m-1)/\delta=\mu^2 J(\mu\delta)/(\mu\delta)^2\to\infty$，即 $\delta/\eta\to0$。所以在此模型中，对任何固定 $M>0$，$\Pr(\eta T>M)=e^{-\mu\delta M/\eta}\to1$。常规重流量尺度已经不能给非退化的有限逗留时间极限。

**例 67.3（Pareto 间隔给出另一个幂次）。** 假定 $A\ge1$ 且 $\Pr(A>x)=x^{-\alpha}$ 对 $x\ge1$ 成立，$1<\alpha<2$。这时 $m=\alpha/(\alpha-1)$。对 $J(s)$ 用尾积分，
$$
J(s)=s\int_0^\infty(1-e^{-sx})\Pr(A>x)\,dx
\sim C_\alpha s^\alpha,\qquad
C_\alpha=\frac{\Gamma(2-\alpha)}{\alpha-1}.
$$
确切地说，在 $x<1$ 的贡献是 $O(s^2)$，其余部分用 $u=sx$ 变成 $s^\alpha\int_s^\infty(1-e^{-u})u^{-\alpha}\,du$。积分在零附近与无穷处都收敛，分部积分得常数。因此
$$
\delta\sim
\left(\frac{\eta}{C_\alpha\mu_c^\alpha}\right)^{1/(\alpha-1)} .
$$
对这个 Pareto 模型，$\delta$ 比 $\eta$ 更小且有明确幂次。若采用 $\delta$ 放大逗留时间，则精确速率公式仍给 $\delta T\Rightarrow\operatorname{Exp}(\mu_c)$；这并不等于一般非指数服务的重流量结论。

延伸阅读：Kingman 的[单服务台重流量研究](https://doi.org/10.1017/S0305004100036094)建立了更广泛的近临界等待理论，本章用 GI/M/1 的精确根把有限和无限到达二阶矩的两种机制明确分开。

## 67.4 习题

<div data-mb-exercise="ch67-ex01">

**练习 67.1。** 对相同均值 $m$ 的确定间隔和指数间隔，比较二者的 $\sigma$。无需数值求根，说明在同一负载下到达者看到的平均队长哪个更小。

</div>

<div data-mb-exercise="ch67-ex02">

**练习 67.2。** 到达间隔均值固定为 $2$。分别取确定间隔与指数间隔，在 $\mu\downarrow1/2$ 时，求 $\delta/\eta$ 的极限和 $\eta T$ 的极限速率。

</div>

<div data-mb-exercise="ch67-ex03">

**练习 67.3。** 到达间隔等概率为 $1,3$。计算 $m,m_2,c_a^2$，得出重流量根的比率和逗留时间的极限速率。

</div>

<div data-mb-exercise="ch67-ex04">

**练习 67.4。** 对例 67.3 取 $\alpha=3/2$，求 $\mu_c$ 并化简 $\delta$ 关于 $\eta$ 的等价式。解释为什么只按 $\eta$ 放大逗留时间并不合适。

</div>

<div data-mb-exercise="ch67-ex05">

**练习 67.5。** 假定 $m_2<\infty$。用上一章日历队长的精确尾概率和定理 67.2，证明 $\eta Q$ 收敛到一个指数分布并写出其速率。

</div>

[查看本章题解](SOLUTIONS.md#第六十七章)
