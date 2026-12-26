# 第二章　加权矩系统与稳定性

在路径稳定的一个例子里，振幅几乎必然以负指数收缩。可是一条一直没有离开增长环境的轨道，振幅会继续按正指数增长。这样的轨道越来越少，振幅却越来越大。处于增长态的样本转到另一状态时，还带着此前累积的振幅。两种指数谁占上风，需要把振幅的大小和环境的概率一起记账。

## 2.1 在当前环境上重启等待时间

沿用[第一章](01_switching_paths_and_occupation_times.md)的 $J_t$、等待率 $\lambda_0,\lambda_1>0$ 与振幅系数 $a_0,a_1\in\mathbb R$。记 $\mathcal F_t^J=\sigma(J_s:0\le s\le t)$，即到时刻 $t$ 为止的环境信息。在每个固定时刻 $t$，知道 $J_t=i$ 后，剩余等待时间仍为参数 $\lambda_i$ 的指数分布。证明用到指数变量 $H$ 的恒等式

$$
\mathbb P(H>u+v\mid H>u)=e^{-\lambda_i v}\qquad(u,v\ge0).
$$

确切地说，在已完成 $n$ 次切换的事件上，环境历史由完成的等待时间和当前停留已经经过的时间确定。条件在前 $n$ 个等待时间上，当前停留的年龄 $u=t-\tau_n$ 已确定，当前等待时间独立于前 $n$ 个等待时间，而历史对它仅增加了 $H>u$ 的条件。由上式，剩余长度的分布与 $u$ 无关。之后的等待时间仍独立，状态按顺序交替。对 $n$ 的可数可能值合并，得知条件于 $\mathcal F_t^J$，未来环境的分布与从状态 $J_t$ 开始重新运行相同。以下用 $\mathbb E_i$ 表示以 $J_0=i$ 启动的这种分布的期望。

固定矩阶 $p>0$。对于新运行的一个短时段 $[0,h]$，定义 $i,j\in\{0,1\}$ 的权转移量

$$
R_{ji}(h)=\mathbb E_i\left[\exp\left(p\int_0^h a_{J_s}\,ds\right)\mathbf1_{\{J_h=j\}}\right].
$$

若初态为 $i$，没有切换的概率为 $e^{-\lambda_i h}$，且这一事件上的权重恰为 $e^{p a_i h}$。至少两次切换需要前两个独立等待时间都不超过 $h$，其概率至多为 $(\lambda_{\max} h)^2$，其中 $\lambda_{\max}=\max(\lambda_0,\lambda_1)$，这里用 $1-e^{-v}\le v$。所以恰好一次切换的概率为 $\lambda_i h+O(h^2)$。在任何路径上，短时段的权重与一的差都是 $O(h)$，因为 $|\int_0^h a_{J_s}\,ds|\le h\max_i|a_i|$。两次以上切换的加权贡献至多为 $O(h^2)$。于是

$$
R_{ii}(h)=1+(p a_i-\lambda_i)h+O(h^2),\qquad
R_{1-i,i}(h)=\lambda_i h+O(h^2). \tag{2.1}
$$

这些展开在固定模型和矩阶下可对两个初始状态同时使用。

## 2.2 两个环境分量组成加权矩方程

<a id="rode-weighted-moment-system"></a>

**命题 2.1（条件环境的矩系统）。** 从确定初值 $x_0$ 和初始环境 $i_0$ 出发，令

$$
m_i(t)=\mathbb E\bigl[|X_t|^p\mathbf1_{\{J_t=i\}}\bigr],\qquad
m(t)=\binom{m_0(t)}{m_1(t)}.
$$

则每个 $m_i(t)$ 在有限时刻有限，且

$$
m'(t)=K_p m(t),\qquad
K_p=\begin{pmatrix}p a_0-\lambda_0&\lambda_1\\\lambda_0&p a_1-\lambda_1\end{pmatrix},
\qquad m_i(0)=|x_0|^p\mathbf1_{\{i_0=i\}}. \tag{2.2}
$$

**证明。** 第一章的路径公式给出 $|X_t|^p\le |x_0|^p e^{p t\max_i|a_i|}$，故各矩有限，并在每个有限时段有统一上界。同时

$$
|X_{t+h}|^p=|X_t|^p\exp\left(p\int_t^{t+h}a_{J_s}\,ds\right).
$$

条件于 $\mathcal F_t^J$，$|X_t|^p$ 已知，环境在 $J_t$ 重新启动。因此对每个 $j$，$m_j(t+h)=\sum_i R_{ji}(h)m_i(t)$，即 $m(t+h)=R(h)m(t)$。由 (2.1) 得 $R(h)=I+hK_p+O(h^2)$。在有限时间带上，$\|m(t+h)-m(t)\|$ 由常数乘 $h$ 控制，所以 $m$ 连续。右差商趋于 $K_p m(t)$；若 $t>0$，将同一式用在 $t-h$，由 $m(t-h)\to m(t)$ 得左差商也趋于该值。初值由确定的 $x_0,i_0$ 给出。$\square$

边上的 $\lambda_i$ 把状态 $i$ 的矩量移到另一个状态，对角线上也要扣除这个速率。与此同时，$p a_i$ 负责状态内振幅的伸缩。直接合并两行会丢掉条件环境的信息，因此先让这两个量各自演化，再相加读出总矩。

## 2.3 路径指数和矩指数可以有相反符号

<a id="rode-leading-moment-exponent"></a>

**定理 2.2（矩增长指数）。** 记 $b_i=p a_i-\lambda_i$，设 $x_0\ne0$。定义

$$
\Lambda(p)=\frac{b_0+b_1+\sqrt{(b_0-b_1)^2+4\lambda_0\lambda_1}}2. \tag{2.3}
$$

存在只依赖模型和 $p$ 的 $C\ge1$，使任意初始环境下都有

$$
C^{-1}|x_0|^p e^{\Lambda(p)t}\le\mathbb E|X_t|^p\le C|x_0|^p e^{\Lambda(p)t}\qquad(t\ge0).
$$

特别地，$t^{-1}\log\mathbb E|X_t|^p\to\Lambda(p)$。零解指数 $p$ 矩稳定，当且仅当 $\Lambda(p)<0$。这里指数 $p$ 矩稳定指存在 $K\ge1$、$\eta>0$，使 $\mathbb E|X_t|^p\le K e^{-\eta t}|x_0|^p$ 对所有确定初值、初始环境及 $t\ge0$ 成立。

**证明。** 直接求 $K_p$ 的特征方程，得到较大根 $\Lambda=\Lambda(p)$，且 $\Lambda>\max(b_0,b_1)$，因为 $\lambda_0,\lambda_1>0$ 使平方根大于 $|b_0-b_1|$。取行向量 $\ell=(\lambda_0,\Lambda-b_0)$，其两项均为正。特征方程 $(\Lambda-b_0)(\Lambda-b_1)=\lambda_0\lambda_1$ 给 $\ell K_p=\Lambda\ell$。从 (2.2) 得

$$
\ell m(t)=e^{\Lambda t}\ell m(0)=e^{\Lambda t}\ell_{i_0}|x_0|^p.
$$

因为各 $m_i(t)$ 非负，$\ell_{\min}\sum_i m_i(t)\le\ell m(t)\le\ell_{\max}\sum_i m_i(t)$，其中 $\ell_{\min},\ell_{\max}$ 分别是 $\ell$ 的最小和最大分量。故取 $C=\ell_{\max}/\ell_{\min}$ 即得双侧界。取对数并除以 $t$ 得增长指数。若 $\Lambda<0$，上界给出指数稳定，零初值自动满足。若 $\Lambda\ge0$，任何一个非零初值的下界都与指数衰减不相容。$\square$

**反例 2.3（路径收缩而一阶矩增长）。** 重取第一章的 $\lambda_0=\lambda_1=1$、$a_0=-2$、$a_1=1$。定理 1.2 给出几乎必然的路径指数 $-1/2$。而 $p=1$ 时

$$
K_1=\begin{pmatrix}-3&1\\1&0\end{pmatrix},\qquad
\Lambda(1)=\frac{-3+\sqrt{13}}{2}>0.
$$

因此几乎每一条振幅都指数趋于零，但 $\mathbb E|X_t|$ 按正指数增长。前一结论由典型路径的停留比例控制，后一结论给每条路径按实际振幅加权。路径收缩不能排除罕见的长期增长段主导矩。

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 在反例 2.3 中让 $p$ 取任意正值。计算 $K_p$ 的迹和行列式，判定哪些 $p$ 给出指数矩稳定、哪些给出零增长指数、哪些给出正增长指数。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 若 $a_0=a_1=a$，由路径公式直接计算 $\mathbb E|X_t|^p$，再用 (2.3) 验证相同的增长指数。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 若 $i_0=0$、$x_0\ne0$，用 (2.2) 求 $m_0'(0+)$、$m_1'(0+)$ 及总矩的右导数。指出切换所产生的两项在总矩的一阶变化中怎样相消。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 将公式 (2.3) 连续延至 $p=0$。证明 $\Lambda(0)=0$，并计算 $\Lambda'(0)$。由此说明在路径指数严格为负时，为什么所有充分小的 $p>0$ 都给出指数矩稳定。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 假定某个环境 $i$ 有 $a_i>0$。若从该环境出发，仅比较 $[0,t]$ 上无切换的贡献，给出 $\mathbb E|X_t|^p$ 的一个下界。再用 (2.3) 判断当 $p\ge\lambda_i/a_i$ 时矩的增长指数，并说明是否依赖于初始环境。

</div>

[本章习题解答](SOLUTIONS.md#第二章)
