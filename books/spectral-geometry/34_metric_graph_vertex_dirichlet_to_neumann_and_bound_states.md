# 第三十四章　度量图的顶点 Dirichlet-to-Neumann 映射与负谱

上一章知道，给连通度量图的一个顶点加负惩罚，恰好会产生一个负谱值；但极小极大原理没有告诉我们这个值在哪里。现在先把顶点振幅定成一，解出各条边的函数，再把从顶点出发的总斜率作为一个标量读数。正谱区可以用它跟踪被顶点看见的频率，负谱区则出现一个数量关系：强度很大时，每个边端各自吸收一份衰减，顶点度数正好是这些份数。

## 34.1 顶点 Dirichlet-to-Neumann 函数

沿用[上一章的度量图和顶点条件](33_metric_graph_vertex_forms_and_interlacing.md)。令 $H_D$ 为在 $v$ 固定零值、其余顶点 Kirchhoff 的算子。取实数 $\lambda\notin\sigma(H_D)$。存在唯一边函数 $w_\lambda$，满足逐边 $-w_\lambda''=\lambda w_\lambda$，所有顶点连续，在 $v$ 取值一，其余顶点仍 Kirchhoff。它可以直接写成

$$
w_\lambda=1+\lambda(H_D-\lambda)^{-1}1.
$$

第二项在 $v$ 的迹是零，并且由预解方程得到各边上的微分式；两个解之差若存在，就会是 $H_D$ 在 $\lambda$ 的特征函数，而这里只考虑预解集。定义标量 Dirichlet–Neumann 函数

$$
m(\lambda)=\sum_{e\sim v}\partial_{\rm out}w_{\lambda,e}(v),
\tag{34.1}
$$

其中方向仍是从顶点走进边。这一符号使负谱时的 $m$ 为负。

**命题 34.1（顶点看见的谱与单调性）。** 在 $H_D$ 的实预解集内，$\lambda$ 是参数 $\alpha$ 的谱值当且仅当 $m(\lambda)=\alpha$，此时重数为一。每个预解区间内还有

$$
m'(\lambda)=\|w_\lambda\|_{L^2(\Gamma)}^2>0.
\tag{34.2}
$$

**证明。** 这个区间内的任何特征函数，在 $v$ 若取零便成了 $H_D$ 的特征函数，与假设矛盾。故可归一化顶点值为一，再用唯一性得到 $w_\lambda$。条件 (33.2) 于是正是 $m(\lambda)=\alpha$，且由唯一性给一维特征空间。

对两个实预解点 $\lambda,\mu$，把 $w_\lambda,w_\mu$ 在各边作 Green 恒等式。除 $v$ 外，顶点通量和消失；在 $v$ 两者值为一，故

$$
m(\lambda)-m(\mu)=(\lambda-\mu)\langle w_\lambda,w_\mu\rangle .
$$

预解公式使 $w_\lambda$ 关于 $\lambda$ 在 $L^2$ 中连续，令 $\mu\to\lambda$ 即得 (34.2)。若 $\lambda$ 恰是 $H_D$ 的谱值，就不能套用这个方程判谱：例如在 $v$ 的值与导数和均为零的模式，对任何参数都存在，不会出现在这一条本来就避开 Dirichlet 谱的标量读数中。

## 34.2 负特征值与指数衰减的边能量

取 $\lambda=-\kappa^2$、$\kappa>0$，此时一定不在 $H_D$ 的谱上。由分部积分或能量配方，

$$
-m(-\kappa^2)=
\min_{\substack{u\in\mathcal V\\u(v)=1}}
\sum_e\int_e (|u'_e|^2+\kappa^2|u_e|^2).
\tag{34.3}
$$

确实，$w_{-\kappa^2}$ 与所有零迹变分在这个能量内积下正交，故是最小者；把 $w$ 自己代入逐边分部积分，能量等于在 $v$ 的负导数和。

**定理 34.2（度数决定强吸引首项）。** 记 $d_v$ 为 $v$ 的边端数（自环贡献二），并取 $\ell>0$ 小到从这 $d_v$ 个边端量进去的长度 $\ell$ 小段彼此内部不交、其远端还不碰顶点。则

$$
d_v\kappa\tanh(\kappa\ell)\le -m(-\kappa^2)
\le d_v\kappa\coth(\kappa\ell).
\tag{34.4}
$$

特别地，对唯一负谱值有 $\lambda_1(\alpha)\sim-\alpha^2/d_v^2$，当 $\alpha\to-\infty$。

**证明。** 对 (34.3) 的任一候选，非负能量可只在这些短段上求和来给下界。每一段上固定 $u(0)=1$ 而自由取远端值，极小者满足 $u'(\ell)=0$，所以是 $u(s)=\cosh(\kappa(\ell-s))/\cosh(\kappa\ell)$；其能量为 $\kappa\tanh(\kappa\ell)$。各局部下界相加就是左侧。做上界时在每段远端强制 $u(\ell)=0$，极小者是双曲正弦的相应比值，能量是 $\kappa\coth(\kappa\ell)$。在剩余各段延拓为零，各点取值相容，得到合法的全图试函数和右侧。

由上一章，$\alpha<0$ 时有唯一负特征值。对它写 $\lambda_1(\alpha)=-\kappa^2$，谱方程给 $-m(-\kappa^2)=|\alpha|$。若 $|\alpha|\to\infty$，$\kappa$ 必趋于无穷，否则 $\kappa\coth(\kappa\ell)$ 有界（在零点的极限为 $1/\ell$）。于是 (34.4) 两端除以 $d_v\kappa$ 都趋向一，推出 $|\alpha|/(d_v\kappa)\to1$。边长和远端条件影响后续修正，却不改变这个首项；能向外衰减的边端数量才决定首项里的系数。

## 习题

[查看本章题解](SOLUTIONS.md#第三十四章)

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 在区间 $[0,L]$ 取 $v=0$，在 $L$ 端取 Neumann 条件。分别求 $\lambda=k^2>0$（避开 Dirichlet 谱）和 $\lambda=-\kappa^2$ 时的 $m(\lambda)$。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 设图为 $d\ge2$ 条等长边接成的星图，外端均 Neumann，$v$ 是中心。求顶点看见的正谱方程，并解释 $kL=\pi/2+\pi j$ 处为什么仍有重数 $d-1$ 的模式。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 在实预解区间内沿 $m(\lambda)=\alpha$ 的分支改变 $\alpha$。证明 $d\lambda/d\alpha=|u(v)|^2$，其中 $u$ 是归一化特征函数。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 图是一条长度 $L$ 的自环，两端都接到 $v$。求 $m(-\kappa^2)$ 的精确值，并从谱方程验证负谱首项是 $-\alpha^2/4$。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 验证 (34.4) 用到的两个短段极小能量公式，并证明固定 $\ell$ 时 $-m(-\kappa^2)=d_v\kappa+O(\kappa e^{-2\kappa\ell})$。

</div>
