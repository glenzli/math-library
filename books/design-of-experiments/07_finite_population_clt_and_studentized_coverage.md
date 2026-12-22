# 第七章　有限总体正态近似与学生化覆盖

上一章给出了精确方差，但知道方差与知道统计量有正态形状是两件事。若整张响应表只有一个人的读数特别大，这个人抽到哪一组就可能决定大半结果，即使样本很多也没有钟形。这里先证明一条“不让任何单个单位支配”的有限总体中心极限定理。再用各组样本方差做学生化，看看得到的区间究竟是渐近精确，还是因为忽略个体效应差异而偏宽。

## 7.1　条件 Bernoulli 给出有限总体极限定理

对每个 $N$，固定实数 $a_{Ni}$（$1\le i\le N$），要求
$$
\sum_i a_{Ni}=0,\qquad \sum_i a_{Ni}^2=1,\qquad
\max_i|a_{Ni}|\longrightarrow0.
$$
均匀抽取恰好 $n_1$ 个单位，令 $Z_i$ 为抽中指标；设 $p_N=n_1/N\to p\in(0,1)$。

**定理 7.1（不放回的三角阵中心极限定理）。** 在这些条件下，
$$
\frac{\sum_i(Z_i-p_N)a_{Ni}}{\sqrt{p_N(1-p_N)}}
\ \xrightarrow{\ d\ }\ \mathcal N(0,1).
\tag{7.1}
$$
标准化的有限样本方差是 $N/(N-1)$，所以用它的精确标准差再调整也不改极限。

**证明。** 令 $\xi_i$ 相互独立、均服从参数 $p_N$ 的 Bernoulli 分布。条件在 $\sum_i\xi_i=n_1$ 上，每个大小为 $n_1$ 的子集等概率，所以条件分布就是抽签。令 $\psi_N(u)=\mathbb E e^{iu(\xi_i-p_N)}$、$b_i=t a_{Ni}/\sqrt{p_N(1-p_N)}$，其中 $t$ 是固定实数。利用整数傅里叶关系
$$
\mathbf1_{\{\sum_i\xi_i=n_1\}}=
\frac1{2\pi}\int_{-\pi}^{\pi}
       e^{iv(\sum_i\xi_i-n_1)}\,dv,
$$
条件特征函数就是
$$
\frac{\displaystyle\int_{-\pi}^{\pi}\prod_i\psi_N(v+b_i)\,dv}
     {\displaystyle\int_{-\pi}^{\pi}\psi_N(v)^N\,dv}.
\tag{7.2}
$$
分母是 $2\pi$ 乘条件事件的严格正概率，故比值有定义。

取一个小的固定 $\delta>0$。由于 $p_N$ 远离 $0,1$，有
$|\psi_N(u)|^2=1-4p_N(1-p_N)\sin^2(u/2)$。当 $\delta\le |v|\le\pi$ 时，$\max_i|b_i|\to0$ 使所有 $v+b_i$ 与 $2\pi\mathbb Z$ 有统一正距离；乘积绝对值至多 $\exp(-cN)$。当 $|v|\le\delta$ 时，平方正弦可由常数乘 $(v+b_i)^2$ 从下方控制。又因 $\sum_i b_i=0$，
$$
\sum_i(v+b_i)^2=Nv^2+\sum_i b_i^2,
$$
所以乘积被 $e^{-cNv^2}$ 控制。两个界同样适用于分母（令 $t=0$）。

现在在近零积分中换 $v=s/\sqrt N$。固定 $s$，居中 Bernoulli 的 Taylor 展开给 $\log\psi_N(u)=-p_N(1-p_N)u^2/2+O(|u|^3)$，余项界统一。所有 $u=s/\sqrt N+b_i$ 的最大绝对值趋零，平方和等于 $s^2+t^2/[p_N(1-p_N)]$，故三次余项总和趋零。因此乘积趋于 $\exp(-p(1-p)s^2/2-t^2/2)$。由前述可积高斯界，扩大后的积分可用支配收敛；远区贡献乘 $\sqrt N$ 后仍趋零。分母有同一个正高斯积分但没有 $e^{-t^2/2}$ 因子。比值于是趋于 $e^{-t^2/2}$，由特征函数连续性定理得到 (7.1)。有限样本方差的说法由第六章的抽签协方差及 $\sum a_{Ni}^2=1$ 直接算得。

## 7.2　把极限定理带回均值差

潜在响应表现在可随 $N$ 变化。沿用式 (6.2) 的 $c_i$、以及第六章的 $\widehat\tau,\tau$ 和 $\widehat V=s_1^2/n_1+s_0^2/n_0$。记
$$
V_N=N\operatorname{Var}(\widehat\tau),\qquad V_N^+=S_1^2/p_N+S_0^2/(1-p_N).
$$
只要 $S_c^2>0$，取 $a_{Ni}=(c_i-\bar c)/\sqrt{\sum_j(c_j-\bar c)^2}$。若满足定理 7.1 的最大项条件，则
$$
\frac{\widehat\tau-\tau}{\sqrt{\operatorname{Var}(\widehat\tau)}}
=\sqrt{\frac{N-1}{N}}\,
 \frac{\sum_i(Z_i-p_N)a_{Ni}}{\sqrt{p_N(1-p_N)}}
\ \xrightarrow{\ d\ }\ \mathcal N(0,1).
\tag{7.3}
$$

**定理 7.2（Neyman 学生化覆盖）。** 设 $p_N\to p\in(0,1)$；每组的中心化总体四阶矩 $N^{-1}\sum_i|Y_i(z)-\bar Y(z)|^4$ 随 $N$ 有界；并且 $V_N\to V>0$、$V_N^+\to V^+<\infty$。则 $V^+\ge V$，$N\widehat V-V_N^+\to0$ 在概率意义下成立。设 $\Phi$ 为标准正态分布函数，$z_{1-\alpha/2}$ 为其相应分位数，$0<\alpha<1$。区间
$$
\left[\widehat\tau-z_{1-\alpha/2}\sqrt{\widehat V},
       \widehat\tau+z_{1-\alpha/2}\sqrt{\widehat V}\right]
\tag{7.4}
$$
的抽签覆盖率趋于 $2\Phi(z_{1-\alpha/2}\sqrt{V^+/V})-1\ge1-\alpha$。

**证明。** 因 $p_N,1-p_N$ 远离零，两份四阶矩有界给 $\max_i|c_i-\bar c|=O(N^{1/4})$。另一方面由 $V_N=p_N(1-p_N)S_c^2$，$\sum_i(c_i-\bar c)^2$ 与 $N$ 同阶，于是 (7.3) 适用。对某个组，令 $d_i=Y_i(z)-\bar Y(z)$，并令 $\overline{d}_{\rm samp}$、$\overline{d^2}_{\rm samp}$ 分别是组内 $d_i,d_i^2$ 的均值。抽签的方差计算给，一个固定表的均匀子样本均值方差为 $(1-m/N)S^2/m$。应用于 $d_i$ 和 $d_i^2$；两份总体方差因四阶矩界而一致有界，样本量 $m$ 与 $N$ 同阶。Chebyshev 不等式因此给 $\overline{d}_{\rm samp}\to0$ 和 $\overline{d^2}_{\rm samp}-N^{-1}\sum_i d_i^2\to0$ 依概率。由样本方差的均值平方分解得 $s_z^2-S_z^2\to0$，代回 $N\widehat V$ 即得一致性。

最后 $V_N^+-V_N=S_\tau^2\ge0$，故 $V^+\ge V>0$。由 Slutsky 定理，$\widehat\tau$ 减去 $\tau$ 后除以 $\sqrt{\widehat V}$，趋于方差 $V/V^+$ 的中心正态分布。若某次出现 $\widehat V=0$，可以在证明中任意定义该比值，因为其概率趋零；区间本身仍有意义。正态分布在两端连续，故覆盖率有给定极限。若 $V^+=V$ 则渐近精确；若 $V^+>V$ 则严格偏保守。这个结论不取代前面尖锐零假设的有限样本检验，也没有给出任意小样本的覆盖保证。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 当 $n_1=n_0=N/2$ 时，将式 (6.2) 化为只用 $Y_i(1)+Y_i(0)$ 的抽签总和，并求它的精确方差。对 $N=4$ 核对与第一章的公式一致。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 对偶数 $N$，令 $Y_1(1)=Y_1(0)=\sqrt N$，其余响应全部为零，各组一半。求 $\sqrt N\,\widehat\tau$ 的分布，并指出定理 7.1 的哪个条件不满足。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 对偶数 $N$，令 $Y_i(0)$ 在 $-1$ 与 $1$ 各有一半，$Y_i(1)=Y_i(0)+2$，各组一半。求 $\tau,V,V^+$ 并写出 (7.4) 的极限覆盖率。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 同样各组一半，令 $Y_i(0)$ 在 $-1,1$ 各半，而 $Y_i(1)=0$ 对所有 $i$。求学生化极限方差，并与常数效应情形比较区间覆盖率。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 取 $Y_i(1)=-Y_i(0)$，$Y_i(0)$ 在 $-1,1$ 各半，仍均衡抽签。证明 $\widehat\tau$ 无随机波动，而 $N\widehat V$ 仍趋于一个正数。解释为什么不应为这个例子套用定理 7.2 的正态结论。

</div>
