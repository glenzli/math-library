# 第四十五章　随机环境不断切换，到达波动为什么不再只是 Poisson 噪声

即使无限服务没有排队，某一时段的环境也可能让很多任务同时变得容易到达。给定环境的整条强度轨迹后，事件仍可以是相互独立的 Poisson 到达；但环境未被固定时，到达率本身也是随机的。于是同样的平均占用对应比 Poisson 更大的方差，并出现跨越多个时刻的附加相关。本章用一个在两种输入条件间切换的环境构造可精确计算的模型，最后证明指数服务下的随机占用强度竟具有缩放后的 Beta 分布。

## 45.1 条件 Poisson 分布如何成为混合 Poisson 分布

设 $\Lambda(t)\ge0$ 是平稳随机强度过程，路径局部可积、期望为 $\overline\lambda$，且二阶矩有限。给定整个 $\Lambda$ 的轨迹，到达是一份确定强度为 $\Lambda(t)$ 的非齐次 Poisson 流；服务时间独立于环境和到达，按相同的 $G$ 独立抽取。这样由随机强度驱动的到达称为 Cox 流。取整个无限过去的系统并假定 $\mathbb EV<\infty$，令
$$
 M(t)=\int_0^\infty\Lambda(t-r)\overline G(r)\,dr.
$$
该随机量几乎处处有限（非负积分期望等于 $\overline\lambda\mathbb EV$），由 Cauchy–Schwarz 可知其二阶矩也有限：$\mathbb E M(t)^2\le\mathbb E\Lambda(0)^2(\mathbb EV)^2$。条件于强度轨迹，由上一章，
$$
 N(t)\mid\Lambda\sim\operatorname{Pois}(M(t)).
$$

**定理 45.1（随机强度下的占用方差）。** 在上述条件下，
$$
 \mathbb EN(t)=\overline\lambda\,\mathbb EV,\qquad
 \operatorname{Var}(N(t))=\mathbb EM(t)+\operatorname{Var}(M(t)).
 \tag{45.1}
$$
对 $h\ge0$，还可写出
$$
 \operatorname{Cov}(N(t),N(t+h))
 =\overline\lambda\,\mathbb E(V-h)_+
    +\operatorname{Cov}(M(t),M(t+h)).
 \tag{45.2}
$$

**证明。** 条件于环境轨迹时，Poisson 均值和方差都等于 $M(t)$，再使用全期望和全方差得（45.1）。同理，第44章共有任务的条件协方差是 $\int_{-\infty}^t \Lambda(s)\overline G(t+h-s)\,ds$。取期望，由平稳性和 Tonelli 得 $\overline\lambda\int_h^\infty\overline G(r)\,dr=\overline\lambda\mathbb E(V-h)_+$。再用全协方差，加上两条件均值的协方差，即得（45.2）。只要 $M(t)$ 不是常数，（45.1）表明单时刻占用方差严格大于均值；这时普通 Poisson 边际无法仅靠一个平均强度参数来表示真实占用分布。

## 45.2 两状态环境与指数服务的额外时间协方差

设 $J(t)\in\{0,1\}$ 是平稳连续时间 Markov 链，$0\to1$ 的速率为 $a>0$，$1\to0$ 的速率为 $b>0$。记 $\gamma=a+b$、$\pi_1=a/\gamma$、$\pi_0=b/\gamma$，令
$$
 \Lambda(t)=\lambda_0+\Delta J(t),\quad \Delta=\lambda_1-\lambda_0>0,\quad
 0\le\lambda_0<\lambda_1 .
$$
环境强度均值为 $\overline\lambda=\lambda_0+\Delta\pi_1$，方差为 $v_\Lambda=\Delta^2\pi_0\pi_1$。两状态更新方程给
$$
 \mathbb E[J(t+h)\mid J(t)]=\pi_1+e^{-\gamma h}(J(t)-\pi_1).
$$
乘以中心化的当前状态再取期望，得到 $\operatorname{Cov}(\Lambda(t),\Lambda(t+h))=v_\Lambda e^{-\gamma |h|}$。

取独立指数服务，结束速率为 $\beta>0$，则
$$
 M(t)=\int_0^\infty e^{-\beta r}\Lambda(t-r)\,dr .
$$

**命题 45.2（环境引起的占用强度波动）。** 有
$$
 \mathbb EM(t)=\overline\lambda/\beta,\qquad
 \operatorname{Var}(M(t))=\frac{v_\Lambda}{\beta(\beta+\gamma)}.
 \tag{45.3}
$$
若 $\beta\ne\gamma$，$h\ge0$ 时，
$$
 C_M(h):=\operatorname{Cov}(M(t),M(t+h))
 =\frac{v_\Lambda}{\beta+\gamma}
 \left[\frac{e^{-\beta h}}\beta+
       \frac{e^{-\gamma h}-e^{-\beta h}}{\beta-\gamma}\right].
 \tag{45.4}
$$
当 $\beta=\gamma$ 时，中括号改为 $e^{-\beta h}(1/\beta+h)$。

**证明。** 均值直接积分。方差化为双积分 $v_\Lambda\int_0^\infty\int_0^\infty e^{-\beta(r+s)}e^{-\gamma|r-s|}\,dr\,ds$，利用被积函数对称，在 $r=s+u$ 的半边积两倍，得 $2v_\Lambda/(2\beta(\beta+\gamma))$，即（45.3）。对跨时刻协方差，用滤波积分分段表示
$$
 M(t+h)=e^{-\beta h}M(t)+
 \int_0^h e^{-\beta(h-s)}\Lambda(t+s)\,ds.
$$
又 $s\ge0$ 时
$$
 \operatorname{Cov}(M(t),\Lambda(t+s))
 =v_\Lambda\int_0^\infty e^{-\beta r}e^{-\gamma(s+r)}\,dr
 =\frac{v_\Lambda e^{-\gamma s}}{\beta+\gamma}.
$$
代入前一表示再取协方差，得到 $e^{-\beta h} C_M(0)$ 加上单积分 $\int_0^h e^{-\beta(h-s)}v_\Lambda e^{-\gamma s}/(\beta+\gamma)\,ds$。直接计算两指数卷积，得（45.4）与相等速率时的替代式。所有交换均由强度有界与指数权重可积保证。

结合（45.2），真实占用协方差为 $\overline\lambda e^{-\beta h}/\beta+C_M(h)$。第一项是同一批客户尚未离开导致的相关；第二项是两时刻输入环境共享历史导致的相关。即使当前客户都不再是先前那一批，环境的记忆仍可能持续存在。

## 45.3 随机占用强度的精确分布：Beta 混合

除了二阶矩，两状态环境还允许求出 $M(t)$ 的完整平稳分布。标准化强度
$$
 H(t)=\frac{\beta M(t)-\lambda_0}{\Delta}
      =\beta\int_0^\infty e^{-\beta r}J(t-r)\,dr
$$
必处于 $[0,1]$。在环境状态不变的时段内，它满足 $\dot H=\beta(J-H)$；状态切换时 $H$ 连续，而 $J$ 跳转。

**定理 45.3（两状态环境的 Beta–Poisson 混合）。** 平稳时
$$
 H(t)\sim\operatorname{Beta}(a/\beta,b/\beta).
$$
因此占用是一个混合 Poisson 变量，其混合参数为
$$
 M(t)=\frac{\lambda_0+\Delta H(t)}{\beta}.
 \tag{45.5}
$$
特别地，$\mathbb P(N(t)=n)=\mathbb E[e^{-M}M^n/n!]$，一般并不是一个单参数 Poisson 质量函数。

**证明。** 过程 $(H,J)$ 由平稳环境的完整过去确定，因而平稳。记 $m_j=\mathbb EH^j$、$u_j=\mathbb E[JH^j]$，$m_0=1$。连续变化部分给出对 $j\ge1$ 的平稳矩关系
$$
 0=j\beta(u_{j-1}-m_j).
$$
对函数 $JH^j$，连续变化贡献 $j\beta(u_{j-1}-u_j)$（$J^2=J$）；环境跳转从零到一增加 $H^j$，从一到零减少 $H^j$，贡献分别为 $a(m_j-u_j)$、$-b u_j$。于是
$$
 0=j\beta(u_{j-1}-u_j)+a(m_j-u_j)-bu_j .
$$
$j=0$ 时第一项为零，得 $u_0=a/\gamma$。这些关系可通过短时间条件期望变化除以时间取极限得到，所用函数和速率在紧状态空间有界。利用 $m_{j+1}=u_j$、$m_j=u_{j-1}$（$j\ge1$），连同 $j=0$，得到统一递推
$$
 m_{j+1}=\frac{a+j\beta}{a+b+j\beta}m_j,\qquad j\ge0.
 \tag{45.6}
$$
$\operatorname{Beta}(a/\beta,b/\beta)$ 的矩由 Beta 积分比值满足恰好这一递推，且零阶矩为一。因两概率测度都支撑在 $[0,1]$，各阶矩相同意味着对所有多项式积分相同；多项式在连续函数中一致稠密，因此概率测度相同，得到 Beta 分布。将标准化公式反解为（45.5），再按环境条件 Poisson 取全概率，得到所述混合质量函数。

例如利用 Beta 方差式，
$$
 \operatorname{Var}H=\frac{ab\beta}{(a+b)^2(a+b+\beta)} .
$$
因此 $\operatorname{Var}M=(\Delta/\beta)^2\operatorname{Var}H$ 化简为（45.3）中的结果。这是通过两套互相独立的推导（随机环境的相关函数与完整平稳分布）得到的同一个额外方差。

## 45.4 快慢环境的两个边界可直接从 Beta 参数读出

令 $a=c\pi_1,b=c\pi_0$，保持两个环境的平稳比例固定，改变总体切换速度 $c$；指数服务速率仍为固定 $\beta$。当 $c\to\infty$ 时，$\operatorname{Var}H=\pi_0\pi_1\beta/(c+\beta)\to0$，均值始终为 $\pi_1$，故 $H$ 依概率趋向 $\pi_1$。由（45.5）与有界收敛，每个固定占用质量趋于 $\operatorname{Pois}(\overline\lambda/\beta)$ 的相应质量。快速变化的强度在服务持续期间被平均掉。

反过来，当 $c\downarrow0$ 时，$\mathbb E[H(1-H)]=\pi_0\pi_1 c/(c+\beta)\to0$，所以 $H$ 的分布只可能在两个端点集中。其均值始终为 $\pi_1$，由紧区间的弱紧性，任意子序列的弱极限都必须以概率 $\pi_0$ 在零、$\pi_1$ 在一，故整个序列趋于这种二点分布。于是固定占用概率趋向以这两个概率混合的 $\operatorname{Pois}(\lambda_0/\beta)$ 及 $\operatorname{Pois}(\lambda_1/\beta)$ 的概率。两种极限有同样的平均占用，却有不同的方差及分布形状。

## 45.5 小结：环境自己的持续时间也是占用信息

在随机输入强度的模型中，条件 Poisson 噪声与随机强度的波动并存。两状态环境配合指数服务时，环境项的完整平稳分布是缩放和平移后的 Beta；这同时给出混合 Poisson 的精确边际以及额外方差。快环境退回平均强度的普通 Poisson 队列，慢环境则近似在两种不同占用分布间切换。仅使用平均到达率的平稳公式不能同时描述这两种情形。

## 习题

[查看本章题解](SOLUTIONS.md#第四十五章)

<div data-mb-exercise="ch45-ex01">

**练习 45.1。** 若随机强度恰为一个时间上恒定但随机的变量 $L$，其均值为三、方差为二，指数服务速率为二，求平稳占用均值和方差。

</div>

<div data-mb-exercise="ch45-ex02">

**练习 45.2。** 两状态环境取 $a=1,b=3,\lambda_0=2,\lambda_1=6$，服务速率 $\beta=2$。求平均强度、强度方差及平稳占用方差。

</div>

<div data-mb-exercise="ch45-ex03">

**练习 45.3。** 沿用练习 45.2，求标准化占用强度 $H$ 的 Beta 参数、均值和二阶矩，并验证占用强度方差。

</div>

<div data-mb-exercise="ch45-ex04">

**练习 45.4。** 若 $\lambda_0=0$，令 $c=\lambda_1/\beta$。用（45.6）写出 $N$ 的前两阶下降阶乘矩 $\mathbb EN,\mathbb E[N(N-1)]$，并解释何处区分了普通 Poisson 变量。

</div>

<div data-mb-exercise="ch45-ex05">

**练习 45.5。** 固定两个环境的输入强度和各自平稳比例，令环境切换速度分别趋零和趋无穷。求这两种情况下的占用方差极限，并说明其中哪个更大。

</div>
