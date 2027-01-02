# 第二十九章　Dirichlet 过程高斯混合与截断误差

几份读数看起来相差不多，不意味着它们必须来自同一个潜在均值；几份来自同一均值的读数，也几乎不会恰好相等。[第十九章](19_dirichlet_process_stick_breaking_and_conjugacy.md)和[第二十章](20_polya_prediction_and_exchangeable_partitions.md)直接观察随机分布抽出的值，本章则在这些值外面加上测量噪声。分组从可见的相等关系变成需要推断的对象。模型允许无限开组，可是实际计算只能存有限条折棍；需要同时说清究竟近似的是联合概率、平均后验，还是任一份指定数据的后验。

## 29.1 Dirichlet 过程高斯混合的分区后验

设 $\gamma>0$，$G\sim\operatorname{DP}(\gamma,H)$，其中 $H=N(m_0,\tau^2)$、$\tau^2>0$。给定 $G$，各潜在位置 $\theta_i$ 独立采自 $G$；给定潜在位置，读数 $X_i$ 独立且 $X_i\mid\theta_i\sim N(\theta_i,\sigma^2)$，$\sigma^2>0$ 已知。$\mathcal P$ 记潜在位置相等产生的指标分区，$K_n=|\mathcal P|$ 记样本中**用到**的组数，而不是先验上所有可用组数。即使同一组的均值相同，条件读数仍有各自的独立噪声。

对非空块 $S$ 写
$$
 m(S)=\int \prod_{i\in S}\phi_{\sigma^2}(x_i-\theta)\,H(d\theta),
 \qquad
 v_S=(\tau^{-2}+|S|\sigma^{-2})^{-1},\qquad
 \mu_S=v_S\Big(\tau^{-2}m_0+\sigma^{-2}\sum_{i\in S}x_i\Big),
$$
其中 $\phi_{\sigma^2}$ 是中心正态密度。把某个已知块的读数与高斯先验配方，得到其均值后验 $N(\mu_S,v_S)$。因此 $m(S\cup\{i\})/m(S)$ 就是用这个块预测新读数的密度，方差为 $\sigma^2+v_S$。这是[第二十八章](28_finite_mixture_collapsed_allocations_and_partitions.md)的块内积分，跨块权重改由过程先验决定。

**命题 29.1（积分后的分区和预测）。** 指定一个无标签分区 $\mathcal P$ 后，分区与读数的联合密度为
$$
 p(\mathcal P,x)
 ={ \gamma^{|\mathcal P|}\over(\gamma)^{\overline n}}
   \prod_{S\in\mathcal P} (|S|-1)!\,m(S),
 \qquad (\gamma)^{\overline n}=\prod_{j=0}^{n-1}(\gamma+j).
$$
给定分区与读数，对下一条读数的预测为
$$
 { \gamma\over \gamma+n} \phi_{\sigma^2+\tau^2}(x-m_0)
 +\sum_{S\in\mathcal P}{ |S|\over\gamma+n}
      \phi_{\sigma^2+v_S}(x-\mu_S).
$$

**证明。** [第二十章](20_polya_prediction_and_exchangeable_partitions.md)的 Pólya 预测给每个新组一个 $\gamma$，已有组的后续加入则依次贡献 $1,\ldots,|S|-1$；分母依时标为 $\gamma,\ldots,\gamma+n-1$。基准分布连续，开新组抽到的位置几乎必然与已有组不同；给定分区，各组潜在均值在看到读数之前仍独立服从 $H$。于是读数条件密度在块之间积分分离，得第一式。预测时按 Pólya 权重选旧组或新组；分别将观测噪声与组均值后验或先验卷积，得第二式。未知分区时还要按第一式归一化后的分区后验做平均，而不是先选一张最可能的分区再只用它。

## 29.2 折棍截断与尾部概率界

用第十九章的折棍写 $G=\sum_{j\ge1}w_j\delta_{\eta_j}$，$w_j=V_j\prod_{i<j}(1-V_i)$，$V_j$ 独立服从 $\operatorname{Beta}(1,\gamma)$，原子 $\eta_j$ 独立采自 $H$。令 $R_M=\prod_{j\le M}(1-V_j)$。固定一个位置 $\theta_\star$，取
$$
 G^{[M]}=\sum_{j\le M}w_j\delta_{\eta_j}+R_M\delta_{\theta_\star}.
$$
它仍是一份概率分布。这个截断把尾端质量集中到一个位置，与把保留的 $w_j$ 除以 $1-R_M$ 是两种不同构造。

**定理 29.2（截断给联合律和数据平均后验的误差）。** 对固定样本大小 $n$，分别从 $G,G^{[M]}$ 生成 $(\mathcal P,X_{1:n})$，联合律记为 $P,Q$。以总变差 $\operatorname{TV}(P,Q)=\sup_B|P(B)-Q(B)|$ 度量，则
$$
 \operatorname{TV}(P,Q)
 \le E[1-(1-R_M)^n]
 \le n\left({\gamma\over1+\gamma}\right)^M.
$$
若 $P_X$ 表示原模型数据边缘分布，原后验与截断后验还满足
$$
 E_{X\sim P_X}\operatorname{TV}\big(P(\mathcal P\mid X),
                                      Q(\mathcal P\mid X)\big)
 \le 2\operatorname{TV}(P,Q).
$$
同一联合界也上界数据边缘的总变差。不过它不直接给每一份固定数据上的后验误差上界。

**证明。** 共享原子、折棍和每次选标签的随机数；在截断模型中，凡原模型选到第 $M$ 枚之后的标签，就将其位置替为 $\theta_\star$。两个模型还可共享正态观测噪声。若全体标签都在保留段，分区与数据均相同；给定折棍，失配机会至多 $1-(1-R_M)^n$。在任何事件上，两指示之差皆被失配指示控制，所以取期望给联合总变差。再用 $1-(1-u)^n\le nu$ 和 $E(1-V_j)=\gamma/(1+\gamma)$。数据边缘的事件也是联合空间中的事件，故同样受控。

为比较后验，引入 $\bar Q(dx,d\mathcal P)=P_X(dx)Q(d\mathcal P\mid x)$。分区取值有限；逐 $x$ 选择条件概率差为正的那些分区，便见 $\operatorname{TV}(P,\bar Q)$ 等于原模型数据下的后验总变差均值。另一方面，$Q$ 与 $\bar Q$ 共享同一条件概率核，因此它们的总变差等于数据边缘的总变差：任一事件的条件概率介于零和一，反向可仅取数据边缘事件。三角不等式给结论。若把 $n$ 也提高，应同时增大 $M$；例如只要 $M\log(1+1/\gamma)-\log n\to\infty$，此界就趋零。

平均误差保证可再通过 Markov 不等式变为“先验预测下一类罕见数据之外”的概率保证，但它没有说给定已拿到的那组 $x$ 时能不看后验就下结论。更重要的是，近似占用组数够准确，和“这个占用组数等于真实来源数”也不是一回事；[下一章](30_dp_mixture_occupied_cluster_count_inconsistency.md)会给一个精确反例。

## 习题

[查看本章题解](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01">

**练习 29.1（组号相同，数值也未必近）。** 写出两条读数同组的先验概率；再求同组、异组两种情况下 $X_1-X_2$ 的条件方差，说明为什么不能用数值相等直接认组。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2（折棍保留多少才有一条可用证书）。** 取 $\gamma=2,n=40$。按定理 29.2 的简单指数界，求要使联合误差保证至多 $0.01$ 应保留的最小 $M$，再求要使原模型数据下的平均后验总变差保证至多 $0.01$ 要保留多少。

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3（很小的联合误差不能拦住罕见大错）。** 构造取值均为 $\{0,1\}$ 的数据 $X$ 与隐变量 $T$ 的两种联合律，要求二者的 $X$ 边缘相同、联合总变差为任意给定 $0<\epsilon<1$，而在 $X=1$ 时后验总变差恰为 $1$。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4（两个零读数应合成一组吗）。** 取 $m_0=0,\gamma=2,\sigma^2=\tau^2=1$，观测 $x_1=x_2=0$。计算同组对异组的后验赔率及同组概率。列出哪个因子来自 Pólya 先验，哪个来自正态边缘密度。

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5（把平均保证写成先验预测概率）。** 设联合截断误差上界为 $\delta$。对 $0<\eta<1$ 推导在原模型数据分布下、某份数据的后验总变差超过 $\eta$ 的概率上界。若 $\delta=0.001,\eta=0.05$，证书能排除多少概率质量？

</div>
