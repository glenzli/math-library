# 第五十二章　向量弱收敛、中心极限定理与 Delta 法

在多项试验中，各类别频率之和固定为一，因此估计误差之间具有相关性。即使各分量的渐近分布已知，仍须确定联合极限分布才能推导二次型统计量及其他函数的渐近分布。例如[第十五章](15_multinomial_goodness_of_fit.md)的 Pearson 统计量取决于频率误差的联合分布；对于频率比率等统计量，还需研究非线性变换对归一化误差极限的影响。

[第八至十章](08_distribution_functions_and_weak_convergence.md)已经建立一维依分布收敛与中心极限定理。将随机向量向任意固定方向投影，可应用一维结果。本章首先建立以全部一维投影刻画向量弱收敛的判据，再由此证明向量中心极限定理及 Delta 法。

## 52.1 有界连续函数刻画的弱收敛

令 $d\ge1$ 为固定整数。随机向量指取值于 $\mathbb R^d$、对 Borel $\sigma$-代数可测的映射。用 $\|\cdot\|$ 表示欧氏范数。记 $C_b(\mathbb R^d)$ 为所有有界连续实函数。称 $X_n$ **依分布收敛**到 $X$，记为 $X_n\Rightarrow X$，若
$$
\mathbb E f(X_n)\longrightarrow\mathbb E f(X)
\qquad(f\in C_b(\mathbb R^d)).
\tag{52.1}
$$
随机向量列的各分布可定义于不同的概率空间。若 $X_n,Y_n$ 在每个 $n$ 下定义于同一概率空间，则记 $Y_n-X_n\xrightarrow{\mathbb P}0$，当且仅当对任意 $\varepsilon>0$，相应概率空间中的 $\mathbb P(\|Y_n-X_n\|>\varepsilon)\to0$。若对每个 $\varepsilon>0$ 均存在 $R<\infty$ 使所有 $n$ 满足 $\mathbb P(\|X_n\|>R)<\varepsilon$，则称 $\{X_n\}$ 的分布族**紧**。

**引理 52.1（一维口径与紧性）。** 当 $d=1$，式（52.1）等价于在 $F_X$ 的连续点上 $F_{X_n}\to F_X$。在任意固定维数下，$X_n\Rightarrow X$ 蕴含 $\{X_n\}$ 的分布族紧。

**证明。** 在一维情形，给定 $x$ 和 $\delta>0$，构造两个分段线性函数分别作为 $\mathbf1_{\{t\le x\}}$ 的下界与上界。下界函数在 $t\le x-\delta$ 时取值 $1$，从 $x-\delta$ 至 $x$ 线性递减至 $0$，此后恒为 $0$。上界函数在 $t\le x$ 时取值 $1$，从 $x$ 至 $x+\delta$ 线性递减至 $0$，此后恒为 $0$。二者均属于 $C_b(\mathbb R)$，故由式（52.1）可知相应的期望分别收敛。在 $F_X$ 的连续点 $x$，令 $\delta\downarrow0$，两个极限期望均趋于 $F_X(x)$。

反过来，设在 $F_X$ 的连续点上分布函数值收敛。$F_X$ 的跳跃来自正概率的单点，故只有可数多个跳跃点。对任意 $\varepsilon>0$，可选连续点 $a<b$ 使 $\mathbb P(X\notin(a,b])<\varepsilon$，于是 $n$ 充分大时 $\mathbb P(X_n\notin(a,b])<2\varepsilon$。给定 $f\in C_b(\mathbb R)$，按细网格在 $[a,b]$ 分段，端点都选择为连续点。用每段右端上的 $f$ 值在该半开区间作常值逼近，误差因一致连续性可控制在 $\varepsilon$ 内。分段函数在 $(a,b]$ 外取零，每段概率是两端的分布函数之差，故它对 $X_n$ 的期望收敛到对 $X$ 的期望。原函数在外侧的期望误差最多为 $\|f\|_\infty$ 乘相应的外侧概率。让 $\varepsilon$ 趋于零便得式（52.1）。

最后，在 $\mathbb R^d$ 中取连续截断函数 $\min(1,\max(0,\|x\|-R))$。其在 $\|x\|\le R$ 时为零，在 $\|x\|\ge R+1$ 时为一。因此
$$
\limsup_n\mathbb P(\|X_n\|\ge R+1)\le\mathbb P(\|X\|>R).
$$
令 $R$ 充分大，可使右端任意小。对其余有限个指标 $n$，尾概率亦随半径趋于无穷而趋于零，再适当增大半径即得所需紧性。

**一条误差估计。** 对 $f\in C_b(\mathbb R^d)$，记 $\omega_{f,R+1}(\delta)$ 为半径 $R+1$ 的闭球上两点距离不超过 $\delta$ 时 $|f(x)-f(y)|$ 的上确界。对给定的随机向量对 $U,V$，在事件 $\{\|U\|\le R,\ \|V-U\|\le\delta\}$ 上，两者均位于该闭球内（$0<\delta\le1$）。分别在该事件与其补事件上估计期望，得
$$
|\mathbb E f(V)-\mathbb E f(U)|
\le\omega_{f,R+1}(\delta)
  +2\|f\|_\infty\big(\mathbb P(\|U\|>R)+\mathbb P(\|V-U\|>\delta)\big).
\tag{52.2}
$$
固定 $R$ 时，由紧集上的一致连续性，$\omega_{f,R+1}(\delta)\to0$。因而可先控制紧集外的尾概率，再利用紧集上的连续模控制误差。

## 52.2 Cramér–Wold 判据

**定理 52.2（Cramér–Wold 判据）。** 对 $\mathbb R^d$ 中的随机向量列 $X_n$ 和随机向量 $X$，$X_n\Rightarrow X$ 当且仅当 $t^\top X_n\Rightarrow t^\top X$ 对每个 $t\in\mathbb R^d$ 成立。投影极限使用第八章的一维定义。

**证明。** 必要性由在式（52.1）中取 $f(x)=h(t^\top x)$ 并应用引理 52.1 得出。为证充分性，假设所有一维投影均依分布收敛。对各坐标方向应用引理 52.1，利用 $\|x\|>R$ 蕴含至少一个坐标的绝对值大于 $R/\sqrt d$，由并集概率不等式得知分布族 $\{X_n\}$ 紧。同时对任意 $t$，分别以 $\cos,\sin$ 作为对应投影的式（52.1）的测试函数，得到
$$
\varphi_{X_n}(t)=\mathbb E e^{i t^\top X_n}\longrightarrow
\mathbb E e^{i t^\top X}=\varphi_X(t).
$$

给每个向量加上与之独立的随机向量 $\eta G$，其中 $G$ 的 $d$ 个坐标相互独立且服从标准正态分布，$\eta>0$ 固定；必要时通过独立乘积空间实现。随机向量 $\eta G$ 的密度 $\rho_\eta$ 满足
$$
\rho_\eta(z)=(2\pi)^{-d}\int_{\mathbb R^d}
e^{-i t^\top z}e^{-\eta^2\|t\|^2/2}\,\mathrm dt.
$$
该等式可利用[第九章例 9.10](09_characteristic_functions_and_moments.md)对各坐标分别计算：令 $s=\eta t$ 后应用标准正态分布的特征函数。由独立性与 [Tonelli 定理](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/measure-and-integration/07_product_measures_and_tonelli.md#L82)，得 $X_n+\eta G$ 的密度 $q_{n,\eta}(x)=\mathbb E[\rho_\eta(x-X_n)]$。上式积分核的绝对值具有可积的高斯上界，分别对实部和虚部应用 [Fubini 定理](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/measure-and-integration/08_fubini_for_integrable_functions.md#L47)交换期望与积分，得
$$
q_{n,\eta}(x)=(2\pi)^{-d}\int_{\mathbb R^d}
e^{-i t^\top x}\varphi_{X_n}(t)e^{-\eta^2\|t\|^2/2}\,\mathrm dt.
$$
对 $X+\eta G$ 有相同的积分表示，记其密度为 $q_\eta$。由支配收敛定理，$q_{n,\eta}\to q_\eta$ 逐点成立。由于各密度的积分均为一，
$$
\int |q_{n,\eta}-q_\eta|
=2-2\int\min(q_{n,\eta},q_\eta)\longrightarrow0,
$$
其中最小值函数被 $q_\eta$ 支配。因此，对每个有界 Borel 可测函数 $f$，平滑后两随机向量的相应期望之差趋于零。

给定 $f\in C_b(\mathbb R^d)$，由式（52.2）分别比较每个 $n$ 对应的向量 $X_n$ 与 $X_n+\eta G$，以及 $X$ 与 $X+\eta G$。由紧性，可选取共同的 $R$，使各分布的外侧概率任意小。再选择 $\delta$ 使连续模足够小，随后取充分小的 $\eta$ 使 $\mathbb P(\eta\|G\|>\delta)$ 任意小。固定该 $\eta$，令 $n$ 趋于无穷，结合平滑后期望的收敛，即得式（52.1）。

仅有各坐标的边缘分布收敛不足以推出联合分布收敛。设 $Z$ 为标准正态变量，$X_n$ 在奇数 $n$ 时等于 $(Z,Z)$，偶数 $n$ 时等于 $(Z,-Z)$。各坐标的分布恒为标准正态，但沿 $(1,1)^\top$ 方向的投影在 $2Z$ 与 $0$ 之间交替。由于两个子列的投影极限不同，故 $X_n$ 不存在依分布极限。

## 52.3 向量 Lindeberg 中心极限定理

对实对称半正定矩阵 $\Sigma$，由[《线性代数》定理 7.5（实对称谱定理）](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/linear-algebra/07_spectral_theorem_for_real_symmetric_matrices.md#L80)，将各非负特征值取平方根得到半正定平方根矩阵 $\Sigma^{1/2}$。记 $N_d(0,\Sigma)$ 为随机向量 $\Sigma^{1/2}G$ 的分布，其中 $G$ 的各坐标相互独立且均服从标准正态。沿 $t$ 方向的一维投影的特征函数（自变量为实数 $s$）为 $\exp(-s^2 t^\top\Sigma t/2)$，由各标准正态分量的独立性及投影系数的平方和计算得到。允许 $\Sigma$ 具有零特征值，此时分布集中于 $\Sigma$ 的像空间上，方差为零的一维投影恒为零。

**定理 52.3（固定维数的 Lindeberg 中心极限定理）。** 对正整数 $n$，设一行 $X_{n1},\ldots,X_{nm_n}$ 是互相独立的 $\mathbb R^d$ 值随机向量，具有零均值与有限二阶矩。不同的行可以来自不同的概率空间。若
$$
\sum_{j=1}^{m_n}\mathbb E[X_{nj}X_{nj}^\top]\longrightarrow \Sigma
\qquad\text{逐元素},
\tag{52.3}
$$
且对每个 $\varepsilon>0$，
$$
\sum_{j=1}^{m_n}\mathbb E[\|X_{nj}\|^2;\ \|X_{nj}\|>\varepsilon]\longrightarrow0,
\tag{52.4}
$$
则 $\sum_{j=1}^{m_n}X_{nj}\Rightarrow N_d(0,\Sigma)$。极限协方差允许退化。

**证明。** 矩阵 $\Sigma$ 对称且半正定，因为对任意方向 $u$，其二次型为方差和的极限。固定 $u\ne0$，记 $V_{nj}=u^\top X_{nj}$、$v_{nj}=\mathbb E V_{nj}^2$。由协方差和的收敛，$\sum_j v_{nj}\to v=u^\top\Sigma u$。由不等式 $|V_{nj}|\le\|u\|\|X_{nj}\|$ 可知 $\sum_j\mathbb E[V_{nj}^2;|V_{nj}|>\delta]\to0$ 对任意 $\delta>0$ 成立。故
$$
\max_j v_{nj}\le \delta^2+\sum_j\mathbb E[V_{nj}^2;|V_{nj}|>\delta].
$$
先取 $n$ 的上极限再令 $\delta\downarrow0$，可知 $\max_j v_{nj}\to0$。
固定 $s\in\mathbb R$。令 $r(z)=e^{iz}-1-iz+z^2/2$。由[第十章引理 10.3](10_de_moivre_laplace_from_characteristic_functions.md)，有 $|r(z)|\le |z|^3/6$。另一方面，由积分余项公式 $e^{iz}-1-iz=-z^2\int_0^1(1-a)e^{iaz}\,\mathrm da$ 得 $|r(z)|\le z^2$。当 $|V_{nj}|\le\delta$ 时采用三阶余项界，在其余事件上采用二阶余项界，得到
$$
\sum_j|\mathbb E r(s V_{nj})|
\le \frac{|s|^3\delta}{6}\sum_j v_{nj}
   +s^2\sum_j\mathbb E[V_{nj}^2;|V_{nj}|>\delta].
$$
先取上极限，再令 $\delta\downarrow0$，可知左端趋于零。因此各项特征函数 $\varphi_{V_{nj}}(s)$ 与 $1-s^2v_{nj}/2$ 的绝对差之和趋于零。对任意 $w\ge0$，有 $|e^{-w}-1+w|\le w^2/2$，而 $\sum_j v_{nj}^2\le(\max_j v_{nj})\sum_j v_{nj}\to0$。故 $\varphi_{V_{nj}}(s)$ 与 $e^{-s^2 v_{nj}/2}$ 的绝对差之和亦趋于零。两组因子的模均不超过一，由乘积差的逐项替换估计，其乘积之差的绝对值不超过各因子之差的绝对值之和。由行内独立性得投影总和的特征函数趋于 $e^{-s^2v/2}$。

由第十章定理 10.2 的一维 Lévy 连续性定理，投影总和依分布收敛于 $N_d(0,\Sigma)$ 的相应投影。该结论包含 $v=0$ 时的点质量极限，而 $u=0$ 方向的投影恒为零。由所有一维投影收敛及定理 52.2，即得所述向量中心极限定理。

**推论 52.4（样本均值及一致有界的行）。** 若 $Z_i$ 独立同分布于 $\mathbb R^d$，均值为 $\mu$，协方差为有限矩阵 $\Sigma$，则 $\sqrt n(\bar Z_n-\mu)\Rightarrow N_d(0,\Sigma)$。更一般地，在第 $n$ 行取 $n$ 个独立同分布向量 $Z_{ni}$，允许行分布随 $n$ 改变。若 $\|Z_{ni}-\mathbb E Z_{ni}\|\le C$ 对固定 $C<\infty$ 成立，且行内单次协方差 $\Sigma_n\to\Sigma$，则 $\sqrt n(\bar Z_n-\mathbb E Z_{n1})\Rightarrow N_d(0,\Sigma)$。

**证明。** 在固定分布的情形，代入 $X_{ni}=(Z_i-\mu)/\sqrt n$，式（52.3）左侧等于 $\Sigma$，式（52.4）左侧为
$$
\mathbb E[\|Z_1-\mu\|^2;\ \|Z_1-\mu\|>\varepsilon\sqrt n],
$$
由二阶矩有限而趋于零。行分布改变时，取 $X_{ni}=(Z_{ni}-\mathbb E Z_{n1})/\sqrt n$。协方差和为 $\Sigma_n$，且当 $C/\sqrt n\le\varepsilon$ 时式（52.4）左侧为零。

第十五章的多项计数是上述一致有界行的一个例子。另一方面，行总方差收敛于正数并不足以确保正态极限：若方差主要来自低概率而幅度固定的非无穷小增量，则极限分布可能为 Poisson 型，见习题 52.2。

## 52.4 连续映射、Slutsky 法则与 Delta 法

**命题 52.5（连续映射和 Slutsky 法则）。** 若 $X_n\Rightarrow X$ 且 $g:\mathbb R^d\to\mathbb R^k$ 连续，则 $g(X_n)\Rightarrow g(X)$。若 $Y_n$ 与 $X_n$ 在每个 $n$ 下成对定义，且 $Y_n\xrightarrow{\mathbb P}c$ 为 $\mathbb R^m$ 中的常向量，则 $(X_n,Y_n)\Rightarrow(X,c)$。

**证明。** 连续映射定理直接由 $h\circ g\in C_b(\mathbb R^d)$（$h\in C_b(\mathbb R^k)$）得到。由于 $(X_n,c)\Rightarrow(X,c)$ 是式（52.1）应用于连续映射 $x\mapsto(x,c)$ 的结果，接下来只需比较 $(X_n,c)$ 与 $(X_n,Y_n)$，二者的欧氏距离依概率趋于零。引理 52.1 保证 $(X_n,c)$ 的分布族紧，应用式（52.2）先取充分大的 $R$、再取充分小的 $\delta$，最后令 $n$ 趋于无穷，即得二者测试函数期望之差趋于零。

当比率统计量的分母依概率趋于常数 $c\ne0$ 时，可在 $|y-c|\le |c|/2$ 上采用倒数函数 $1/y$，并将其在两侧延拓为对应端点处的常值，得到在整条实轴上连续的函数。应用连续映射定理得到比率的极限；原统计量与采用上述延拓所得统计量取值不同的概率趋于零，故二者关于任意有界测试函数的期望差趋于零。样本分母为零时，可对原比率统计量预先约定任一有限值。

**定理 52.6（向量 Delta 法）。** 设 $\theta$ 在开集 $U\subseteq\mathbb R^d$ 中，$g:U\to\mathbb R^k$ 为 Borel 映射且在 $\theta$ 可微，导数为矩阵 $Dg(\theta)$。令 $a_n>0$ 且 $a_n\to\infty$。若
$$
a_n(T_n-\theta)\Rightarrow Z,
$$
则 $T_n\xrightarrow{\mathbb P}\theta$，并且
$$
a_n\big(g(T_n)-g(\theta)\big)\Rightarrow Dg(\theta)Z.
\tag{52.5}
$$
在 $T_n\notin U$ 时可把 $g(T_n)$ 定义为任一固定向量。特别地，$Z\sim N_d(0,\Sigma)$ 时极限是 $N_k(0,Dg(\theta)\Sigma Dg(\theta)^\top)$。

**证明。** 由引理 52.1，$a_n(T_n-\theta)$ 的分布族紧。对任意 $r>0$，由于 $a_nr\to\infty$，故 $\mathbb P(\|T_n-\theta\|>r)\to0$，从而 $\mathbb P(T_n\notin U)\to0$ 且估计量一致。在 $\theta$ 的邻域内，由可微性有 $g(\theta+v)-g(\theta)=Dg(\theta)v+r(v)$，其中 $r(0)=0$，且 $\|r(v)\|/\|v\|\to0$。

固定误差阈值 $\varepsilon>0$，由紧性选取 $M\ge1$，使 $\mathbb P(a_n\|T_n-\theta\|>M)$ 一致小于任意给定的正数；再选取 $\delta>0$，使半径为 $\delta$ 的球包含于 $U$，且 $\|r(v)\|\le(\varepsilon/M)\|v\|$ 对 $\|v\|\le\delta$ 成立。当 $a_n\|T_n-\theta\|\le M$ 且 $\|T_n-\theta\|\le\delta$ 时，归一化余项不超过 $\varepsilon$。其余事件的概率可控制得任意小，故式（52.5）的左端减去 $Dg(\theta)a_n(T_n-\theta)$ 后依概率趋于零。由命题 52.5 的连续映射定理与 Slutsky 法则得式（52.5）。若 $Z$ 为正态向量，线性变换后的一维投影仍服从中心正态，方差由 $Dg(\theta)\Sigma Dg(\theta)^\top$ 确定，再由定理 52.2 确定联合分布。

**例题 52.7（两个频率的比值）。** 设甲、乙两类概率是 $a>0,b>0$，且 $a+b\le1$。对 $n$ 次独立试验，将两类计数之比 $N_A/N_B$ 用于估计 $a/b$（若 $N_B=0$，约定估计为零）。求根号样本量尺度下的极限方差。

**解。** 单次试验向量为 $(\mathbf1_A,\mathbf1_B)^\top$，均值为 $(a,b)^\top$，协方差为
$$
\Sigma=
\begin{pmatrix}a(1-a)&-ab\\-ab&b(1-b)\end{pmatrix}.
$$
由推论 52.4，频率向量 $(N_A/n,N_B/n)$ 的归一化误差具有向量正态极限。令 $g(x,y)=x/y$，该函数在 $y>0$ 时可微，在 $(a,b)$ 处的导数为 $J=(1/b,-a/b^2)$。由定理 52.6，极限方差为
$$
J\Sigma J^\top=\frac{a}{b^2}+\frac{a^2}{b^3}.
$$
这里 $J(a,b)^\top=0$，所以 $\Sigma=\operatorname{diag}(a,b)-(a,b)^\top(a,b)$ 中的后一项对方差无贡献。例如 $a=1/4,b=1/2$ 时，样本比值围绕 $1/2$ 波动，根号样本量尺度的极限方差为 $3/2$。当 $b=0$ 时，总体比值本身未定义，计算中的导数无从取起。

相同的 Delta 法也可处理[第四十二章](42_replicate_measurements_and_covariance_ratio_inference.md)中的协方差比率估计。当函数在目标参数处的导数为零时，一阶 Delta 法仅给出点质量极限；进一步确定非退化的误差极限需要更高阶的展开，参见习题 52.5。

## 习题

[查看本章题解](SOLUTIONS.md#第五十二章)

<div data-mb-exercise="ch52-ex01">

**练习 52.1（退化的多元正态极限）。** 设 $Y_i$ 独立同分布，在 $-1,1$ 上等概率取值，令 $Z_i=(Y_i,2Y_i,3)^\top$。求 $\sqrt n(\bar Z_n-\mathbb E Z_1)$ 的极限分布、协方差矩阵的秩，以及所有极限投影方差为零的方向。

</div>

<div data-mb-exercise="ch52-ex02">

**练习 52.2（Lindeberg 条件失效的三角阵）。** 固定 $\lambda>0$。对任意整数 $n>\lambda$，第 n 行含 $n$ 个独立的 $B_{nj}\sim\operatorname{Bernoulli}(\lambda/n)$。令 $X_{nj}=B_{nj}-\lambda/n$。验证式（52.3）与（52.4）是否成立，并利用一维特征函数求 $\sum_jX_{nj}$ 的实际极限分布。

</div>

<div data-mb-exercise="ch52-ex03">

**练习 52.3（以样本标准差归一化样本均值）。** 设 $Z_i$ 独立同分布，均值为 $\mu$，方差为 $0<\sigma^2<\infty$。令 $s_n^2=n^{-1}\sum_i(Z_i-\bar Z_n)^2$。证明 $\sqrt n(\bar Z_n-\mu)/s_n\Rightarrow N(0,1)$（在 $s_n=0$ 时取零），并指出对平方观测应用大数定律所需的矩条件。

</div>

<div data-mb-exercise="ch52-ex04">

**练习 52.4（对数频率比的渐近分布）。** 在例题 52.7 的模型下，取统计量 $\log(N_A/N_B)$，任一计数为零时约定其值为零。求该统计量经中心化并乘以 $\sqrt n$ 后的极限分布。

</div>

<div data-mb-exercise="ch52-ex05">

**练习 52.5（零导数与二阶渐近展开）。** 设 $\hat p_n$ 为 $n$ 次独立公平 Bernoulli 试验的成功频率。令 $g(p)=p(1-p)$。分别求 $\sqrt n(g(\hat p_n)-1/4)$ 和 $n(g(\hat p_n)-1/4)$ 的极限分布，并说明两种归一化尺度不同的数学原因。

</div>
