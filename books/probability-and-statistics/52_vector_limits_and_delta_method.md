# 第五十二章　向量弱收敛、中心极限定理与 Delta 法

一次试验只会落入甲、乙、丙三类中的一类。把三类的频率与各自的真值作差，甲类多出来的份额必定由另外两类承担。三个偏差各自都可以近似正态，但要算三项偏差平方和的分布，还得知道它们在同一轮试验中怎样一起变化。[第十五章](15_multinomial_goodness_of_fit.md)的 Pearson 统计量就依赖这层联合关系。将同一份记录改用频率比值来报告，又要问：在真值附近，做除法如何改变误差的尺度？

[第八至十章](08_distribution_functions_and_weak_convergence.md)给出了实数轴上的分布收敛和一维中心极限定理。把向量投影到任意直线上，便可利用这些结果。要恢复整个向量的极限，还需要证明不同投影给出的信息合在一起确实足够。

## 52.1 有界连续函数刻画的弱收敛

令 $d\ge1$ 为固定整数。随机向量指取值于 $\mathbb R^d$、对 Borel $\sigma$-代数可测的映射。用 $\|\cdot\|$ 表示欧氏范数。记 $C_b(\mathbb R^d)$ 为所有有界连续实函数。称 $X_n$ **依分布收敛**到 $X$，记为 $X_n\Rightarrow X$，若
$$
\mathbb E f(X_n)\longrightarrow\mathbb E f(X)
\qquad(f\in C_b(\mathbb R^d)).
\tag{52.1}
$$
每个向量的分布可以来自不同的概率空间。若 $X_n,Y_n$ 在每个 $n$ 下成对定义，则记 $Y_n-X_n\xrightarrow{\mathbb P}0$ 若对任意 $\varepsilon>0$，该对所在空间中 $\mathbb P(\|Y_n-X_n\|>\varepsilon)\to0$。若对每个 $\varepsilon>0$ 都能找到 $R<\infty$ 使所有 $n$ 有 $\mathbb P(\|X_n\|>R)<\varepsilon$，称 $\{X_n\}$ 的分布族**紧**。

**引理 52.1（一维口径与紧性）。** 当 $d=1$，式（52.1）等价于在 $F_X$ 的连续点上 $F_{X_n}\to F_X$。在任意固定维数下，$X_n\Rightarrow X$ 蕴含 $\{X_n\}$ 的分布族紧。

**证明。** 在一维下，给定 $x$ 和 $\delta>0$，用两个分段线性函数夹住 $\mathbf1_{\{t\le x\}}$。下界函数在 $t\le x-\delta$ 取 $1$，从 $x-\delta$ 到 $x$ 线性降为 $0$，之后保持 $0$。上界函数在 $t\le x$ 取 $1$，从 $x$ 到 $x+\delta$ 降为 $0$，之后保持 $0$。两函数均属于 $C_b(\mathbb R)$，故由式（52.1）下界与上界的期望分别收敛。在 $F_X$ 的连续点 $x$，令 $\delta\downarrow0$，两个极限期望都趋于 $F_X(x)$。

反过来，设在 $F_X$ 的连续点上分布函数值收敛。$F_X$ 的跳跃来自正概率的单点，故只有可数多个跳跃点。对任意 $\varepsilon>0$，可选连续点 $a<b$ 使 $\mathbb P(X\notin(a,b])<\varepsilon$，于是 $n$ 充分大时 $\mathbb P(X_n\notin(a,b])<2\varepsilon$。给定 $f\in C_b(\mathbb R)$，按细网格在 $[a,b]$ 分段，端点都选择为连续点。用每段右端上的 $f$ 值在该半开区间作常值逼近，误差因一致连续性可控制在 $\varepsilon$ 内。分段函数在 $(a,b]$ 外取零，每段概率是两端的分布函数之差，故它对 $X_n$ 的期望收敛到对 $X$ 的期望。原函数在外侧的期望误差最多为 $\|f\|_\infty$ 乘相应的外侧概率。让 $\varepsilon$ 趋于零便得式（52.1）。

最后在 $\mathbb R^d$ 中用连续截断 $\min(1,\max(0,\|x\|-R))$。它在 $\|x\|\le R$ 时为零，在 $\|x\|\ge R+1$ 时为一。因此
$$
\limsup_n\mathbb P(\|X_n\|\ge R+1)\le\mathbb P(\|X\|>R).
$$
右侧可随 $R$ 取大而任意小。余下有限多个 $n$ 的尾概率也随半径趋于无穷而趋于零，再增大半径即得紧性。

**一条误差估计。** 对 $f\in C_b(\mathbb R^d)$，令 $\omega_{f,R+1}(\delta)$ 为半径 $R+1$ 的闭球内两点距离不超过 $\delta$ 时 $|f(x)-f(y)|$ 的上确界。给定一对向量 $U,V$，在 $\{\|U\|\le R,\ \|V-U\|\le\delta\}$ 上，两者都落在该闭球（$0<\delta\le1$）。将这个事件与其余样本点分开，得到
$$
|\mathbb E f(V)-\mathbb E f(U)|
\le\omega_{f,R+1}(\delta)
  +2\|f\|_\infty\big(\mathbb P(\|U\|>R)+\mathbb P(\|V-U\|>\delta)\big).
\tag{52.2}
$$
固定 $R$ 时，$\omega_{f,R+1}(\delta)\to0$。这就使我们能够先选共同的高概率区域，再在区域里使用连续性。

## 52.2 Cramér–Wold 判据

**定理 52.2（Cramér–Wold 判据）。** 对 $\mathbb R^d$ 中的随机向量列 $X_n$ 和随机向量 $X$，$X_n\Rightarrow X$ 当且仅当 $t^\top X_n\Rightarrow t^\top X$ 对每个 $t\in\mathbb R^d$ 成立。投影极限使用第八章的一维定义。

**证明。** 正向对式（52.1）取 $f(x)=h(t^\top x)$，再用引理 52.1。反向设所有投影收敛。对坐标方向使用引理 52.1，再利用 $\|x\|>R$ 蕴含某个坐标的绝对值大于 $R/\sqrt d$，由并集界知 $\{X_n\}$ 的分布族紧。同时对每个 $t$，将 $\cos,\sin$ 用于投影的式（52.1），知
$$
\varphi_{X_n}(t)=\mathbb E e^{i t^\top X_n}\longrightarrow
\mathbb E e^{i t^\top X}=\varphi_X(t).
$$

给每个向量添上独立的 $\eta G$，其中 $G$ 有 $d$ 个独立标准正态坐标，$\eta>0$ 固定，必要时在各自的概率空间上另取独立乘积。$\eta G$ 的密度 $\rho_\eta$ 满足
$$
\rho_\eta(z)=(2\pi)^{-d}\int_{\mathbb R^d}
e^{-i t^\top z}e^{-\eta^2\|t\|^2/2}\,\mathrm dt.
$$
这个等式可逐坐标用[第九章例 9.10](09_characteristic_functions_and_moments.md)计算，先换元 $s=\eta t$ 再取标准正态的特征函数。独立性及 [Tonelli 定理](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/measure-and-integration/07_product_measures_and_tonelli.md#L82)给出 $X_n+\eta G$ 的密度 $q_{n,\eta}(x)=\mathbb E[\rho_\eta(x-X_n)]$。上式的积分核绝对值有可积的高斯上界，分别对实部和虚部用 [Fubini 定理](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/measure-and-integration/08_fubini_for_integrable_functions.md#L47)交换期望与积分，得到
$$
q_{n,\eta}(x)=(2\pi)^{-d}\int_{\mathbb R^d}
e^{-i t^\top x}\varphi_{X_n}(t)e^{-\eta^2\|t\|^2/2}\,\mathrm dt.
$$
对 $X+\eta G$ 也有同样的式子，记密度为 $q_\eta$。由支配收敛知 $q_{n,\eta}\to q_\eta$ 逐点成立。因为这些密度的积分都是一，
$$
\int |q_{n,\eta}-q_\eta|
=2-2\int\min(q_{n,\eta},q_\eta)\longrightarrow0,
$$
其中最小值函数由 $q_\eta$ 支配。故对每个有界 $f$，平滑后两边的期望差趋于零。

对任意 $f\in C_b(\mathbb R^d)$，用式（52.2）在每个 $n$ 下比较 $X_n$ 与 $X_n+\eta G$，也比较 $X$ 与 $X+\eta G$。由紧性，可以用同一个 $R$ 使两边的外侧概率都任意小。再选 $\delta$ 使连续性误差任意小，接着减小 $\eta$ 使 $\mathbb P(\eta\|G\|>\delta)$ 任意小。固定这样的 $\eta$ 后让 $n$ 趋于无穷，便得到式（52.1）。

只看坐标方向会丢失联合关系。令 $Z$ 为标准正态，$X_n$ 在奇数 $n$ 时取 $(Z,Z)$，在偶数 $n$ 时取 $(Z,-Z)$。每个坐标的分布始终都是标准正态，沿 $(1,1)^\top$ 的投影却在 $2Z$ 和 $0$ 之间交替，两个子列的极限不同，所以 $X_n$ 没有依分布极限。

## 52.3 向量 Lindeberg 中心极限定理

对实对称半正定矩阵 $\Sigma$，用[《线性代数》定理 7.5（实对称谱定理）](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/linear-algebra/07_spectral_theorem_for_real_symmetric_matrices.md#L80)将各非负特征值开平方，得到 $\Sigma^{1/2}$。记 $N_d(0,\Sigma)$ 为 $\Sigma^{1/2}G$ 的分布，其中 $G$ 的坐标独立且服从标准正态。沿 $t$ 投影的特征函数（在实数 $s$ 上）是 $\exp(-s^2 t^\top\Sigma t/2)$。由独立性，这正是把各标准正态坐标上的系数平方相加所得。允许 $\Sigma$ 有零特征值，此时向量集中在 $\Sigma$ 的像空间，方差为零的投影恒为零。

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

**证明。** $\Sigma$ 对称且半正定，因为任意 $u$ 上的二次型是方差和的极限。对固定 $u\ne0$，记 $V_{nj}=u^\top X_{nj}$、$v_{nj}=\mathbb E V_{nj}^2$。有 $\sum_j v_{nj}\to v=u^\top\Sigma u$。由 $|V_{nj}|\le\|u\|\|X_{nj}\|$ 得 $\sum_j\mathbb E[V_{nj}^2;|V_{nj}|>\delta]\to0$ 对每个 $\delta>0$ 成立。因此
$$
\max_j v_{nj}\le \delta^2+\sum_j\mathbb E[V_{nj}^2;|V_{nj}|>\delta].
$$
先取 $n$ 的上极限再令 $\delta\downarrow0$，可知 $\max_j v_{nj}\to0$。
固定 $s\in\mathbb R$。令 $r(z)=e^{iz}-1-iz+z^2/2$。由[第十章引理 10.3](10_de_moivre_laplace_from_characteristic_functions.md)，$|r(z)|\le |z|^3/6$。另一方面，从 $e^{iz}-1-iz=-z^2\int_0^1(1-a)e^{iaz}\,\mathrm da$ 可得 $|r(z)|\le z^2$。在 $|V_{nj}|\le\delta$ 时使用三阶界，其余部分使用二阶界，于是
$$
\sum_j|\mathbb E r(s V_{nj})|
\le \frac{|s|^3\delta}{6}\sum_j v_{nj}
   +s^2\sum_j\mathbb E[V_{nj}^2;|V_{nj}|>\delta].
$$
同样先取上极限，再令 $\delta\downarrow0$，左侧便趋于零。故单项特征函数 $\varphi_{V_{nj}}(s)$ 与 $1-s^2v_{nj}/2$ 的绝对差之和趋于零。对 $w\ge0$，$|e^{-w}-1+w|\le w^2/2$，而 $\sum_j v_{nj}^2\le(\max_j v_{nj})\sum_j v_{nj}\to0$。因此 $\varphi_{V_{nj}}(s)$ 与 $e^{-s^2 v_{nj}/2}$ 的绝对差之和也趋于零。两组因子的模均不超过一，逐项替换给出乘积差绝对值不超过这些单项差之和。利用行内独立性，得到投影总和的特征函数趋于 $e^{-s^2v/2}$。

用第十章定理 10.2 的一维 Lévy 连续性定理，投影总和依分布收敛到 $N_d(0,\Sigma)$ 的对应投影。这包括 $v=0$ 的点质量，$u=0$ 的投影本来就恒为零。所有投影都收敛，再用定理 52.2 即得结论。

**推论 52.4（样本均值及一致有界的行）。** 若 $Z_i$ 独立同分布于 $\mathbb R^d$，均值为 $\mu$，协方差为有限矩阵 $\Sigma$，则 $\sqrt n(\bar Z_n-\mu)\Rightarrow N_d(0,\Sigma)$。更一般地，在第 $n$ 行取 $n$ 个独立同分布向量 $Z_{ni}$，允许行分布随 $n$ 改变。若 $\|Z_{ni}-\mathbb E Z_{ni}\|\le C$ 对固定 $C<\infty$ 成立，且行内单次协方差 $\Sigma_n\to\Sigma$，则 $\sqrt n(\bar Z_n-\mathbb E Z_{n1})\Rightarrow N_d(0,\Sigma)$。

**证明。** 在固定分布的情形，代入 $X_{ni}=(Z_i-\mu)/\sqrt n$，式（52.3）左侧等于 $\Sigma$，式（52.4）左侧为
$$
\mathbb E[\|Z_1-\mu\|^2;\ \|Z_1-\mu\|>\varepsilon\sqrt n],
$$
由二阶矩有限而趋于零。行分布改变时，取 $X_{ni}=(Z_{ni}-\mathbb E Z_{n1})/\sqrt n$。协方差和为 $\Sigma_n$，且当 $C/\sqrt n\le\varepsilon$ 时式（52.4）左侧为零。

第十五章的多项计数是这个有界行的例子。相反，即便每一行的总方差恰好趋于一个正数，若方差来自偶尔发生的固定幅度跳跃，极限也可能是 Poisson 型，见习题 52.2。

## 52.4 连续映射、Slutsky 法则与 Delta 法

**命题 52.5（连续映射和 Slutsky 法则）。** 若 $X_n\Rightarrow X$ 且 $g:\mathbb R^d\to\mathbb R^k$ 连续，则 $g(X_n)\Rightarrow g(X)$。若 $Y_n$ 与 $X_n$ 在每个 $n$ 下成对定义，且 $Y_n\xrightarrow{\mathbb P}c$ 为 $\mathbb R^m$ 中的常向量，则 $(X_n,Y_n)\Rightarrow(X,c)$。

**证明。** 连续映射结论由 $h\circ g\in C_b(\mathbb R^d)$（$h\in C_b(\mathbb R^k)$）直接得到。式（52.1）还给出 $(X_n,c)\Rightarrow(X,c)$，因为 $x\mapsto(x,c)$ 连续。比较 $(X_n,c)$ 与 $(X_n,Y_n)$，二者的距离依概率趋于零。引理 52.1 保证 $(X_n,c)$ 的分布族紧，使用式（52.2）先取大 $R$，再取小 $\delta$，最后让 $n$ 趋于无穷，得到两者的测试函数期望差趋于零。

涉及比值时，若分母趋于常数 $c\ne0$，可在 $|y-c|\le |c|/2$ 上使用 $1/y$，再把这个函数在两侧分别延为端点的常数，使它在整条实轴上连续。连续映射给出比值的极限，因为统计量与这个延拓版本不一致的概率趋于零，有界测试函数上的期望差也趋于零。这里允许在样本分母为零时给比值一个预先约定的有限值。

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

**证明。** 由引理 52.1，$a_n(T_n-\theta)$ 的分布族紧。给定 $r>0$，$a_nr\to\infty$，所以 $\mathbb P(\|T_n-\theta\|>r)\to0$，即有一致性和 $\mathbb P(T_n\notin U)\to0$。在 $\theta$ 邻域内，可微性给出 $g(\theta+v)-g(\theta)=Dg(\theta)v+r(v)$，其中 $r(0)=0$，$\|r(v)\|/\|v\|\to0$。

固定误差阈值 $\varepsilon>0$，由紧性取 $M\ge1$ 使 $\mathbb P(a_n\|T_n-\theta\|>M)$ 一致小于任给的正数；再取 $\delta>0$ 使半径 $\delta$ 的球在 $U$ 内，且 $\|r(v)\|\le(\varepsilon/M)\|v\|$ 对 $\|v\|\le\delta$ 成立。当 $a_n\|T_n-\theta\|\le M$ 且 $\|T_n-\theta\|\le\delta$ 时，余项在放大后也至多为 $\varepsilon$。其余样本点的概率可任意小，所以式（52.5）左边减去 $Dg(\theta)a_n(T_n-\theta)$ 后依概率趋于零。用命题 52.5 的连续映射和 Slutsky 法则得到式（52.5）。若 $Z$ 正态，则线性变换后各投影仍是零均值正态，方差由 $Dg(\theta)\Sigma Dg(\theta)^\top$ 给出，按定理 52.2 确定所述联合分布。

**例题 52.7（两个频率的比值）。** 设甲、乙两类概率是 $a>0,b>0$，且 $a+b\le1$。对 $n$ 次独立试验，将两类计数之比 $N_A/N_B$ 用于估计 $a/b$（若 $N_B=0$，约定估计为零）。求根号样本量尺度下的极限方差。

**解。** 单次试验向量为 $(\mathbf1_A,\mathbf1_B)^\top$，均值为 $(a,b)^\top$，协方差为
$$
\Sigma=
\begin{pmatrix}a(1-a)&-ab\\-ab&b(1-b)\end{pmatrix}.
$$
推论 52.4 针对 $(N_A/n,N_B/n)$ 给出向量正态极限。令 $g(x,y)=x/y$，在 $y>0$ 时可微，在 $(a,b)$ 上的导数为 $J=(1/b,-a/b^2)$，故按定理 52.6 极限方差为
$$
J\Sigma J^\top=\frac{a}{b^2}+\frac{a^2}{b^3}.
$$
这里 $J(a,b)^\top=0$，所以 $\Sigma=\operatorname{diag}(a,b)-(a,b)^\top(a,b)$ 中的后一项对方差无贡献。例如 $a=1/4,b=1/2$ 时，样本比值围绕 $1/2$ 波动，根号样本量尺度的极限方差为 $3/2$。当 $b=0$ 时，总体比值本身未定义，计算中的导数无从取起。

同一个展开也用于[第四十二章](42_replicate_measurements_and_covariance_ratio_inference.md)的协方差比值。若导数在真值处为零，一阶极限只给出点质量，更细的尺度需要下一阶展开，见习题 52.5。

## 习题

[查看本章题解](SOLUTIONS.md#第五十二章)

<div data-mb-exercise="ch52-ex01">

**练习 52.1（只有一条方向在波动）。** 设 $Y_i$ 独立同分布，在 $-1,1$ 上等概率取值，$Z_i=(Y_i,2Y_i,3)^\top$。求 $\sqrt n(\bar Z_n-\mathbb E Z_1)$ 的极限分布、协方差的秩，以及所有在极限中方差为零的投影方向。

</div>

<div data-mb-exercise="ch52-ex02">

**练习 52.2（方差和收敛，但有固定幅度的跳跃）。** 固定 $\lambda>0$。对每个整数 $n>\lambda$，该行含 $n$ 个独立的 $B_{nj}\sim\operatorname{Bernoulli}(\lambda/n)$。令 $X_{nj}=B_{nj}-\lambda/n$。检查式（52.3）和式（52.4），再用一维特征函数求 $\sum_jX_{nj}$ 的真实极限。

</div>

<div data-mb-exercise="ch52-ex03">

**练习 52.3（用同一批观测估计尺度）。** 设 $Z_i$ 独立同分布，均值为 $\mu$，方差为 $0<\sigma^2<\infty$，令 $s_n^2=n^{-1}\sum_i(Z_i-\bar Z_n)^2$。证明 $\sqrt n(\bar Z_n-\mu)/s_n\Rightarrow N(0,1)$（在 $s_n=0$ 时取零），指出平方观测的大数律只需要哪个矩条件。

</div>

<div data-mb-exercise="ch52-ex04">

**练习 52.4（从频率比改报对数频率比）。** 使用例题 52.7 的模型，报告 $\log(N_A/N_B)$，任一计数为零时取零。求该统计量中心化、乘以 $\sqrt n$ 后的极限分布。

</div>

<div data-mb-exercise="ch52-ex05">

**练习 52.5（导数为零的误差尺度）。** 设 $\hat p_n$ 是 $n$ 次独立公平抛掷的成功频率。取 $g(p)=p(1-p)$。分别求 $\sqrt n(g(\hat p_n)-1/4)$ 和 $n(g(\hat p_n)-1/4)$ 的极限分布，并解释两种尺度为何不同。

</div>
