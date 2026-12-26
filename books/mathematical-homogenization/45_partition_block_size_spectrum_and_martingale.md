# 第四十五章　不同大小的块各有多少：精确期望谱与发现数的随机极限

单块的 Beta–二项边缘律已经建立。由于每个样本属于一个块，而一个大小为 $r$ 的块恰被 $r$ 个样本代表，单块边缘概率可以直接换算成整个划分的大小计数谱。本章进一步说明：不同大小块的平均数量具有同一个 $n^\alpha$ 增长阶，而总块数经过确定性归一化后收敛到一个非退化随机量。全部结论均关于上一章的一致可交换划分，不额外假设独立块数。

## 45.1　从一个样本所在块的大小到全部块数

令 $M_{n,r}$ 为 $\Pi_n$ 中大小恰为 $r$ 的块数，$K_n=\sum_{r=1}^n M_{n,r}$。对于每个指定划分都有
$$
 \sum_{i=1}^n\mathbf1_{\{|B(i)|=r\}}=rM_{n,r},
 $$
其中 $B(i)$ 是包含编号 $i$ 的块。由可交换性，左端取期望后等于 $n\Pr(R_n=r)$。代入 (44.3)，得到

**定理 45.1（大小计数谱）。**
$$
 \begin{aligned}
 \mathbb E M_{n,r}
 &=\binom nr\frac{B(r-\alpha,n-r+\theta+\alpha)}
                          {B(1-\alpha,\theta+\alpha)}\\
 &=\binom nr\frac{(1-\alpha)_{r-1}(\theta+\alpha)_{n-r}}
                         {(1+\theta)_{n-1}} .
 \end{aligned}
 \tag{45.1}
$$
式中 $1\le r\le n$。对于 $r>n$，计数恒为零。

**证明。** 上述逐划分的计数恒等式及可交换性给出 $\mathbb E M_{n,r}=(n/r)\Pr(R_n=r)$。代入 (44.3)，用 $(n/r)\binom{n-1}{r-1}=\binom nr$，即得到第一式；再用 Beta 函数与上升阶乘的关系，得到第二式。证毕。

该公式区分了按随机样本观察的块大小与按块平等计数的大小。如果随机样本很可能来自大块，这不意味着大块数量多；因子 $n/r$ 刻画了两种统计的区别。

对每个固定整数 $r\ge1$，将二项式和 Beta 函数改写为 Gamma 函数，推出
$$
 \lim_{n\to\infty} n^{-\alpha}\mathbb E M_{n,r}
 =\frac{\Gamma(1+\theta)\Gamma(r-\alpha)}
  {\Gamma(1-\alpha)\Gamma(\theta+\alpha)r!}.
 \tag{45.2}
$$
具体而言，$\binom nr/n^r\to1/r!$，而 Gamma 函数中的大小参数比
$\Gamma(n-r+\theta+\alpha)/\Gamma(n+\theta)\sim n^{\alpha-r}$。相乘得 $n^\alpha$，剩余因子均为与 $n$ 无关的常数。这里使用固定 $r$ 的渐近，不将它视为同时关于 $r,n$ 的一致估计。

## 45.2　一个由总块数产生的鞅

记 $\mathcal F_n$ 为前 $n$ 个编号形成的划分历史。由 (44.1)，
$$
 \Pr(K_{n+1}=K_n+1\mid\mathcal F_n)
       =\frac{\theta+\alpha K_n}{n+\theta}.
 \tag{45.3}
$$
引入 $C_n=K_n+\theta/\alpha$，初值 $c=1+\theta/\alpha>0$。用
$$
 d_n=\prod_{j=1}^{n-1}\left(1+\frac{\alpha}{j+\theta}\right)
   =\frac{\Gamma(n+\theta+\alpha)\Gamma(1+\theta)}
      {\Gamma(n+\theta)\Gamma(1+\theta+\alpha)}
 \tag{45.4}
$$
表示确定性增长因子，且 $d_1=1$。

**定理 45.2（发现数鞅及其极限）。** $X_n=C_n/d_n$ 是平方可积非负鞅，并且在 $L^2$ 与几乎必然意义下收敛到 $X_\infty$。记 $D=\Gamma(1+\theta)/\Gamma(1+\theta+\alpha)$，则
$$
 \frac{K_n}{n^\alpha}\longrightarrow S=DX_\infty
 \tag{45.5}
$$
在上述两种意义下均成立。极限 $S$ 非负且非退化，并满足
$$
 \mathbb E S=\frac{\Gamma(1+\theta)}{\alpha\Gamma(\theta+\alpha)},\qquad
 \mathbb E S^2
 =c(c+1)\frac{\Gamma(1+\theta)}{\Gamma(1+\theta+2\alpha)} .
 \tag{45.6}
$$

**证明。** 由 (45.3)，$C_n$ 是每步增零或增一的过程，增一概率为 $\alpha C_n/(n+\theta)$。于是
$$
 \mathbb E[C_{n+1}\mid\mathcal F_n]
 =\left(1+\frac{\alpha}{n+\theta}\right)C_n .
$$
除以 $d_{n+1}$ 得鞅性质，有限 $n$ 时 $C_n$ 有界。特别地 $\mathbb E C_n=cd_n$。为控制二阶矩，注意增一时 $C(C+1)$ 增加 $2(C+1)$，故
$$
 \mathbb E[C_{n+1}(C_{n+1}+1)\mid\mathcal F_n]
 =\left(1+\frac{2\alpha}{n+\theta}\right)C_n(C_n+1).
$$
迭代可得
$$
 \mathbb E[C_n(C_n+1)]
 =c(c+1)\frac{\Gamma(n+\theta+2\alpha)\Gamma(1+\theta)}
                {\Gamma(n+\theta)\Gamma(1+\theta+2\alpha)} .
 \tag{45.7}
$$
由 Gamma 比值渐近，$d_n\sim Dn^\alpha$，且 (45.7) 的增长阶为 $n^{2\alpha}$。减去 $\mathbb E C_n$ 得到 $\mathbb E C_n^2$，再除以 $d_n^2$ 得 $\sup_n\mathbb E X_n^2<\infty$。平方可积鞅收敛定理于是给出两种意义的收敛；利用 $K_n=C_n-\theta/\alpha$ 及 $d_n/n^\alpha\to D$ 推出 (45.5)。此处 $L^2$ 收敛允许通过极限计算一、二阶矩，用 (45.4)、(45.7) 即得 $\mathbb ES=cD$ 和第二式；再用 $\Gamma(1+\theta+\alpha)=(\theta+\alpha)\Gamma(\theta+\alpha)$ 化简第一式。

最后，第一次更新的成功概率为 $(\theta+\alpha)/(1+\theta)$，严格在零和一之间，故 $\operatorname{Var}(X_2)>0$。鞅方差非减，且 $L^2$ 收敛保持方差的极限，因此 $\operatorname{Var}(S)=D^2\operatorname{Var}(X_\infty)\ge D^2\operatorname{Var}(X_2)>0$。证毕。

所以不能从平均发现数的幂律推出归一化发现数集中在该均值上。本章证明非负与非退化，尚不从这两个性质推断 $S$ 几乎必然严格正。

## 45.3　归一化后的平均频谱

由 $\mathbb EK_n=cd_n-\theta/\alpha$ 和 (45.2)，每个固定 $r$ 满足
$$
 \lim_{n\to\infty}\frac{\mathbb E M_{n,r}}{\mathbb E K_n}
 =q_r=\frac{\alpha\Gamma(r-\alpha)}{\Gamma(1-\alpha)r!}.
 \tag{45.8}
$$
这些数不依赖 $\theta$。它们的和确实为一：将 Gamma 比值表示为 Beta 积分，
$$
 q_r=\frac{\alpha}{\Gamma(1-\alpha)\Gamma(1+\alpha)}
 \int_0^1 t^{r-\alpha-1}(1-t)^\alpha\,dt .
$$
各项非负，交换求和与积分并使用 $\sum_{r\ge1}t^{r-1}=1/(1-t)$，
$$
 \sum_{r\ge1}q_r
 =\frac{\alpha B(1-\alpha,\alpha)}
        {\Gamma(1-\alpha)\Gamma(1+\alpha)}=1 .
$$
因此定义 $q_r^{(n)}=\mathbb E M_{n,r}/\mathbb E K_n$（$r>n$ 时取零）得到一个概率分布族，逐点收敛到概率分布 $q$。还可证明 $\sum_{r\ge1}|q_r^{(n)}-q_r|\to0$：先取有限上界 $R$ 使 $\sum_{r>R}q_r$ 很小，前 $R$ 项逐点收敛使尾质量 $\sum_{r>R}q_r^{(n)}$ 也很小，拆分有限段和尾段即可。

这个结论是期望之比的统计谱，而不是 $\mathbb E(M_{n,r}/K_n)$ 的极限。后者涉及同一划分内部的随机相关性，不能交换除法与期望。

## 45.4　单次更新的守恒核对

给定当前划分，让某个大小为 $r$ 的块增大一号的概率总和为 $(r-\alpha)M_{n,r}/(n+\theta)$。以 $\mu_{n,r}=\mathbb E M_{n,r}$ 记均值，便得到
$$
 \begin{aligned}
 \mu_{n+1,1}&=\mu_{n,1}+\frac{\theta+\alpha\mathbb EK_n
                                      -(1-\alpha)\mu_{n,1}}{n+\theta},\\
 \mu_{n+1,r}&=\mu_{n,r}+
 \frac{(r-1-\alpha)\mu_{n,r-1}-(r-\alpha)\mu_{n,r}}{n+\theta},
 \qquad 2\le r\le n+1.
 \end{aligned}
 \tag{45.9}
$$
在第二式中采用越界 $\mu_{n,n+1}=0$。第一式的来源是新块贡献一个、旧单元素块长大使该计数减一；第二式中上一大小流入、当前大小流出。按 $r$ 求和后流入流出完全相消，留下总块数的平均增量 $(\theta+\alpha\mathbb EK_n)/(n+\theta)$；按 $r$ 加权求和则给出每步样本总数增加一的恒等式。这两条守恒是检查 (45.1) 的另一条独立路径。

## 习题

<div data-mb-exercise="ch45-ex01">

**练习 45.1。** 在 $\alpha=1/2,\theta=0,n=3$ 时计算全部三个 $\mathbb E M_{3,r}$。核实加权和为三。

</div>

<div data-mb-exercise="ch45-ex02">

**练习 45.2。** 用 (45.8) 求 $q_1,q_2,q_3$，并推导任意 $r\ge1$ 时 $q_{r+1}/q_r$。

</div>

<div data-mb-exercise="ch45-ex03">

**练习 45.3。** 在 $\alpha=1/2,\theta=0$ 时计算 (45.6) 的极限均值、二阶矩与方差。

</div>

<div data-mb-exercise="ch45-ex04">

**练习 45.4。** 用 (45.9) 推出 $\sum_{r=1}^{n+1} r\mu_{n+1,r}=n+1$。指出每一类更新的贡献。

</div>

<div data-mb-exercise="ch45-ex05">

**练习 45.5。** 证明 $\sum_{r\ge1}r q_r=\infty$。解释这与 $\sum_rq_r=1$ 并不矛盾。

</div>
