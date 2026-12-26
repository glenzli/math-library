# 第五十章　先取商还是先张量，什么时候得到同一个代数

闭理想是一批在商中被视为零的元素。给整个代数再添一个张量因子后，这批元素生成的闭理想当然仍然落到零，但商映射的核会不会比它更大？最大张量积可以用交换表示的普遍性质直接回答；最小张量积则会把问题变成对固定张量因子的检验。本章还给出一条用矩阵逼近读出最小张量核的直接证明。

## 50.1　把两个步骤的差异写成核

设 $\mathcal A,\mathcal D$ 为非零含幺 $C^*$ 代数，$\mathcal I\subsetneq\mathcal A$ 是闭双侧理想，$\mathcal B=\mathcal A/\mathcal I$，商映射记作 $q$。允许 $\mathcal I=0$；$\mathcal I=\mathcal A$ 时商为零，后面所有核等式都退化为整个张量积。由[第三十八章](38_approximate_identities_and_closed_ideals.md)，不额外假设自伴性也有 $\mathcal I^*=\mathcal I$。对 $\gamma=\min$ 或 $\max$ 令
$$
J_\gamma=\overline{\mathcal I\odot\mathcal D}^{\,\mathcal A\otimes_\gamma\mathcal D}.
\tag{50.1}
$$
这里先把 $\mathcal I\odot\mathcal D$ 看作代数张量 $\mathcal A\odot\mathcal D$ 的子空间，再在指定完备化里闭合；不需要另外给无单位理想加一个单位才能定义它。代数子空间 $\mathcal I\odot\mathcal D$ 对整个代数张量的左右乘法保持不变，对伴随也封闭，因此 $J_\gamma$ 是闭双侧星理想。

[第四十八章](48_spatial_and_maximal_cstar_tensor_norms.md)的范数控制给出星同态
$$
q_\gamma:\mathcal A\otimes_\gamma\mathcal D\longrightarrow
            \mathcal B\otimes_\gamma\mathcal D,
\qquad q_\gamma(a\otimes d)=q(a)\otimes d.
$$
它在代数张量上已有满射，延拓的像是闭的（以核取商后单射等距），所以仍满射。又 $J_\gamma\subseteq\ker q_\gamma$。称 $\mathcal D$ 在本章的含幺环境下是正合的，若对每个这样的 $\mathcal A,\mathcal I$ 都有 $\ker q_{\min}=J_{\min}$。这个条件的含义就是：最小张量积先取商再闭合，不会识别掉比原理想张量所生成的闭理想更多的元素。

## 50.2　最大张量总能计算这张商图

**定理 50.1（最大张量的商正合性）。** 对上述 $\mathcal A,\mathcal I,\mathcal D$，有
$$
(\mathcal A\otimes_{\max}\mathcal D)/J_{\max}
\simeq(\mathcal A/\mathcal I)\otimes_{\max}\mathcal D
\tag{50.2}
$$
的含幺等距星同构，且单个张量的像为 $q(a)\otimes d$。特别地 $\ker q_{\max}=J_{\max}$。

**证明。** 写 $\mathcal E=(\mathcal A\otimes_{\max}\mathcal D)/J_{\max}$，$p$ 为其商映射。映射 $a\mapsto p(a\otimes1)$、$d\mapsto p(1\otimes d)$ 是两份交换的含幺星同态。第一份在 $\mathcal I$ 上为零，故下降为 $\bar\pi:\mathcal B\to\mathcal E$；第二份记为 $\bar\rho$。它们仍交换，因为对 $\mathcal B$ 的任意元素可先选 $\mathcal A$ 中的提升。取 $\mathcal E$ 的忠实含幺表示，把 $\bar\pi,\bar\rho$ 送入同一 Hilbert 空间；定理 48.2 得到 $\mathcal B\otimes_{\max}\mathcal D$ 的表示。它在代数张量上的值已在 $\mathcal E$ 的表示像中，该像闭，所以整个表示都在这个像中。识别回 $\mathcal E$，就有映射
$$
R(b\otimes d)=\bar\pi(b)\bar\rho(d).
$$
因为 $q_{\max}$ 在 $J_{\max}$ 上为零，它给出 $S:\mathcal E\to\mathcal B\otimes_{\max}\mathcal D$。在 $q(a)\otimes d$ 上，$SR$ 给出原张量；在 $p(a\otimes d)$ 上，$RS$ 也给出原元素。这两类元素的线性张成各自稠密，所以 $S,R$ 互逆。等距随星同态单射性而来。

**推论 50.2（核性推出正合性）。** 若 $\mathcal D$ 是[第四十九章](49_completely_positive_approximation_and_nuclearity.md)意义下的核代数，则它是正合的。

**证明。** 交换两个代数因子的翻转 $a\otimes d\mapsto d\otimes a$ 在最小范数下由 Hilbert 空间张量的酉翻转实现，在最大范数下则只交换测试的两份表示，所以在两种范数下都等距。因此核性同时使 $\mathcal A\odot\mathcal D$ 和 $\mathcal B\odot\mathcal D$ 上的两种范数一致。两边的完备化可按恒等映射识别；$J_{\max}$ 与 $J_{\min}$ 亦变成同一子空间，且两张 $q_\gamma$ 变成同一映射。由定理 50.1 得 $\ker q_{\min}=J_{\min}$。

## 50.3　用矩阵近似直接追踪最小张量核

**命题 50.3（矩阵逼近的核证明）。** 若 $\mathcal D$ 满足 (49.2) 的含幺完全正矩阵逼近性质，则对任何 $z\in\ker q_{\min}$，存在 $J_{\min}$ 中的元素以范数任意接近 $z$，从而 $z\in J_{\min}$。这个结论可不经过最大张量积来证明。

**证明。** 给由逼近性质得到的含幺完全正映射 $\phi:\mathcal D\to M_n$、$\psi:M_n\to\mathcal D$。由命题 49.1 和翻转等距性，
$$
w=(\operatorname{id}_{\mathcal A}\otimes\phi)(z)
\in\mathcal A\otimes_{\min}M_n\simeq M_n(\mathcal A).
$$
在代数张量上有两条自然映射的相容式，延拓后仍成立：
$$
(q\otimes\operatorname{id}_{M_n})(w)
=(\operatorname{id}_{\mathcal B}\otimes\phi)(q_{\min}(z))=0.
$$
在矩阵代数的识别下，左侧是把 $q$ 逐个作用在矩阵条目上，故 $w=[w_{ij}]$ 的每个 $w_{ij}$ 属于 $\mathcal I$。因为这是一个有限矩阵，
$$
(\operatorname{id}_{\mathcal A}\otimes\psi)(w)
=\sum_{i,j=1}^n w_{ij}\otimes\psi(E_{ij})\in\mathcal I\odot\mathcal D .
$$

这些回程元素可逼近 $z$。给定误差 $\eta>0$，先选有限和 $z_0=\sum_{k=1}^N a_k\otimes d_k$ 使 $\|z-z_0\|_{\min}<\eta/3$。选择 $\phi,\psi$ 在有限集 $\{d_k\}$ 上充分逼近恒等，使 $\sum_k\|a_k\|\|\psi\phi(d_k)-d_k\|<\eta/3$；这是 (49.2) 的直接应用。两张张量图都是收缩，因此
$$
\|(\operatorname{id}\otimes\psi\phi)(z)-z\|_{\min}
\le 2\|z-z_0\|_{\min}
   +\sum_k\|a_k\|\|\psi\phi(d_k)-d_k\|<\eta.
$$
这就把任意小的误差限制在已经落入 $\mathcal I\odot\mathcal D$ 的回程元素上。取闭包即得结论。

## 习题

[查看本章题解](SOLUTIONS.md#第五十章)

<div data-mb-exercise="ch50-ex01">

**练习 50.1（在一个端点取商）。** 令 $\mathcal A=C([0,1])$，$\mathcal I=\{f:f(0)=0\}$、$\mathcal D=M_n(\mathbb C)$。在连续矩阵值函数的实现中，求张量商映射的核及一个元素 $x$ 的商范数。给出范数最小的一个代表。

</div>

<div data-mb-exercise="ch50-ex02">

**练习 50.2（直和给出的分裂情况）。** 令 $\mathcal A=\mathcal A_1\oplus\mathcal A_2$，其中两分量非零含幺，取 $\mathcal I=\mathcal A_1\oplus0$。证明对任一 $\gamma=\min,\max$ 和任意非零含幺 $\mathcal D$，$\mathcal A\otimes_\gamma\mathcal D$ 等距星同构于 $(\mathcal A_1\otimes_\gamma\mathcal D)\oplus(\mathcal A_2\otimes_\gamma\mathcal D)$，且 $q_\gamma$ 就是第二投影。对最大范数的证明，考虑两个中央分量投影。

</div>

<div data-mb-exercise="ch50-ex03">

**练习 50.3（在代数张量中计算到核的距离）。** 对 $z\in\mathcal A\odot\mathcal D$，证明
$$
\inf_{v\in\mathcal I\odot\mathcal D}\|z+v\|_{\max}
=\|(q\odot\operatorname{id})(z)\|_{\max}.
$$
若把两侧改用最小范数，证明右侧总为左侧的下界；再给出可推出等号的一种已证条件。

</div>

<div data-mb-exercise="ch50-ex04">

**练习 50.4（随张量一同提升正元）。** 给正收缩 $b\in(\mathcal A/\mathcal I)\otimes_{\min}\mathcal D$，证明它总有正收缩提升 $a\in\mathcal A\otimes_{\min}\mathcal D$，并可使 $\|a\|=\|b\|$。为此是否必须事先知道 $\mathcal D$ 正合？说明你用的是哪一个核。

</div>

<div data-mb-exercise="ch50-ex05">

**练习 50.5（逐步按有限误差修正）。** 在命题 50.3 的前提下，给 $z\in\ker q_{\min}$ 和任意正数 $\eta$。先取 $z_0\in\mathcal A\odot\mathcal D$ 使 $\|z-z_0\|_{\min}<\eta$，再用矩阵逼近构造 $v\in\mathcal I\odot\mathcal D$，使 $\|z-v\|_{\min}<3\eta$ 且 $\|v\|_{\min}\le\|z\|_{\min}$。解释为何第二个界不由三角不等式单独给出。

</div>
