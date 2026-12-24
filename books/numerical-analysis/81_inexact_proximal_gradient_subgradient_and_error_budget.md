# 第八十一章 不精确近端梯度的次梯度残差与误差预算

前几章分析普通近端梯度、回溯及加速算法时，均假设每次近端子问题能够精确求解。然而复杂正则项的近端映射本身可能需要一个迭代求解器，若每次追求无限精度，外层算法的成本便失去了可用性。本章建立可逐步验证的不精确条件，把向量形式的最优性残差和由 Fenchel 间隙产生的次梯度误差分开控制，并证明在可求和的累计预算下普通变步长近端梯度仍然收敛。下一章将把同一误差模型嵌入加速势函数。

## 81.1 可验证的不精确条件

设 $F=f+h$ 定义在有限维欧氏空间，$f$ 凸可微且梯度 $L$-Lipschitz（$L>0$），$h$ 为真、下半连续凸函数，且存在最优点 $x_*$。给定试探点 $y$ 和步长 $\tau>0$，精确近端候选是

$$
T_\tau(y)=\arg\min_z\left[h(z)+\langle\nabla f(y),z-y\rangle+\frac{\|z-y\|^2}{2\tau}\right].
$$

该最小值存在且唯一，因为子问题是下半连续强凸且强制有界的（真闭凸函数存在仿射下界）。定义 $\epsilon$-次梯度集合

$$
\partial_\epsilon h(z)=\{p:h(v)\ge h(z)+\langle p,v-z\rangle-\epsilon,\quad\forall v\},
$$

其中 $\epsilon\ge0$ 且 $z\in\operatorname{dom}h$。我们允许近端候选 $z$ 满足

$$
p=\frac{y-z}{\tau}-\nabla f(y)+r\in\partial_\epsilon h(z).
$$

向量 $r$ 表示近端最优性等式的残差，而 $\epsilon$ 表示全局支持不等式的标量容差。若 $r=0,\epsilon=0$，恰为精确近端条件。若可评估共轭 $h^*(p)$，则 $p$ 是 $\epsilon$-次梯度当且仅当

$$
h(z)+h^*(p)-\langle p,z\rangle\le\epsilon.
$$

这由共轭的定义直接将对所有 $v$ 的支持不等式取上确界得到。因此只要找到一个相应的 $p$，便可以计算两个误差指标，而不必知道精确近端点。

同时检查局部光滑模型

$$
f(z)\le f(y)+\langle\nabla f(y),z-y\rangle+\frac{\|z-y\|^2}{2\tau}.
$$

当 $\tau\le1/L$ 时此式自动满足；更大的步长可由回溯实际验收。若同时使用近端和回溯容差，需要明确二者的贡献，本章只允许近端误差，局部模型不额外使用容差。

## 81.2 三点估计

任意 $v\in\operatorname{dom}h$，由 $f$ 的凸性下界和局部模型上界，

$$
f(z)-f(v)\le\langle\nabla f(y),z-v\rangle+\frac{\|z-y\|^2}{2\tau}.
$$

再利用 $\epsilon$-次梯度不等式与 $p$ 的表达式，得到

$$
2\tau[F(z)-F(v)]\le
\|y-v\|^2-\|z-v\|^2+2\tau\langle r,z-v\rangle+2\tau\epsilon.
$$

其中平方距离项来自恒等式 $2\langle y-z,z-v\rangle+\|z-y\|^2=\|y-v\|^2-\|z-v\|^2$。该估计是精确近端三点式的扰动版本，保留了原有望远镜结构。

也可以将残差转化为距离精确近端点的界。设 $z_*=T_\tau(y)$，其精确次梯度 $p_*=(y-z_*)/\tau-\nabla f(y)\in\partial h(z_*)$。两条支持不等式相加给 $\langle p-p_*,z-z_*\rangle\ge-\epsilon$，因此 $D=\|z-z_*\|$ 满足

$$
D^2\le\tau\|r\|D+\tau\epsilon,\qquad
D\le\frac{\tau\|r\|+\sqrt{\tau^2\|r\|^2+4\tau\epsilon}}2.
$$

该界说明标量容差在距离估计中一般只能给平方根精度；后续直接使用三点式，能够避免对每个 $\epsilon$ 预先开平方而损失可求和条件。

## 81.3 普通变步长迭代的累计控制

设 $x_k$ 是以上述条件从 $y=x_{k-1}$ 计算出的候选 $z$，步长 $\tau_k>0$，残差 $r_k$，标量容差 $\epsilon_k$。不要求每步目标单调。对固定最优点令

$$
d_k=\|x_k-x_*\|,\quad \delta_k=F(x_k)-F_*\ge0,\quad
B_k=\sum_{j=1}^k\tau_j\|r_j\|,\quad C_k=2\sum_{j=1}^k\tau_j\epsilon_j.
$$

三点估计给

$$
d_k^2+2\tau_k\delta_k\le
d_{k-1}^2+2\tau_k\|r_k\|d_k+2\tau_k\epsilon_k.
$$

令 $M_k=\max_{0\le j\le k}d_j$，在达到最大值的指标处将上述不等式累加、舍去非负目标差，得

$$
M_k^2\le d_0^2+2B_kM_k+C_k,\qquad
M_k\le B_k+\sqrt{B_k^2+d_0^2+C_k}=:D_k.
$$

如果最大值在第零步达到，该式仍显然成立。对全部 $k$ 步求和，有

$$
2\sum_{j=1}^k\tau_j\delta_j\le d_0^2+2B_kD_k+C_k=D_k^2.
$$

因此加权平均 $\bar x_k=\sum_{j=1}^k\tau_jx_j/\sum_{j=1}^k\tau_j$ 及最优已见目标均满足

$$
F(\bar x_k)-F_*,\quad \min_{1\le j\le k}\delta_j
\ \le\ \frac{D_k^2}{2\sum_{j=1}^k\tau_j}.
$$

第一项使用凸性。若 $B_k,C_k$ 一致有界且 $\tau_k\ge\tau_{\min}>0$，得到 $O(k^{-1})$ 平均或最佳目标界；但不据此宣称每个最后迭代目标有同样的点态速率。

## 81.4 收敛到最优点

若 $\sum_j\tau_j\|r_j\|<\infty$、$\sum_j\tau_j\epsilon_j<\infty$ 且 $\inf_j\tau_j>0$，前节证明 $\{x_j\}$ 对每个固定最优点的距离有界，而且 $\sum_j\delta_j<\infty$，故 $\delta_j\to0$。有限维有界序列存在聚点 $x_\infty$，由 $F$ 的下半连续性该点最优。

再固定这个聚点为比较最优点。三点估计给 $d_j^2\le d_{j-1}^2+\eta_j$，其中 $\eta_j=2\tau_j\|r_j\|D_\infty+2\tau_j\epsilon_j$ 为可求和非负序列。因而 $d_j^2+\sum_{\ell>j}\eta_\ell$ 非增且非负，故 $d_j^2$ 有极限。某子列趋于 $x_\infty$，说明这个极限为零，整个迭代收敛于 $x_\infty$。这里有限维假设用于获得强收敛聚点；一般 Hilbert 空间的弱收敛结论需另行证明。

## 81.5 习题

<div data-mb-exercise="ch81-ex01">

对 $h(z)=\lambda\|z\|_1$（$\lambda>0$）计算 $h^*$，给出候选 $z$、向量 $p$ 的可计算 $\epsilon$-次梯度证书。

</div>

<div data-mb-exercise="ch81-ex02">

从两条次梯度支持不等式独立推导 $D^2\le\tau\|r\|D+\tau\epsilon$，并证明 $D\le\tau\|r\|+\sqrt{\tau\epsilon}$。

</div>

<div data-mb-exercise="ch81-ex03">

设 $f(x)=x^2/2,h=0,\tau=1/2$，每次残差 $r_k=2^{-k}$，$\epsilon_k=0$，$x_0=0$。求迭代的显式表达和极限。

</div>

<div data-mb-exercise="ch81-ex04">

设固定步长 $\tau$，$\|r_k\|\le A k^{-2}$、$\epsilon_k\le E k^{-2}$。给出加权平均目标的显式 $O(k^{-1})$ 上界，说明为何无需 $\sum_k\sqrt{\epsilon_k}<\infty$。

</div>

<div data-mb-exercise="ch81-ex05">

对 $f(x)=x^2/2,h=0,\tau=1$ 和常数残差 $r_k=r\ne0$，证明不精确迭代可能停在非最优点，并解释误差预算不可任意忽略。

</div>

[本章习题解答](SOLUTIONS.md#第八十一章)
