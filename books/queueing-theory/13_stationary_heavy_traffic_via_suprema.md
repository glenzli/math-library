# 第十三章　平稳等待的重交通指数极限与随机游走上确界

短时间的积压曲线可以用反射 Brownian 运动逼近，但平稳队伍不是从某个共同的空队时刻开始的。它的等待取决于整个过去中最大的一段净输入；过去再久，也必须先有理由忽略它。本章把随机游走的时间拆成越来越长的窗口，证明遥远窗口超过零的概率一致可控。这样才能把有限窗的扩散极限推到平稳等待，并说明指数分布的参数怎样由输入方差决定。

## 13.1 无限窗口随机游走上确界的极限控制

沿用第十二章的独立同分布零均值 $Z_k$、$0<\sigma^2=\mathbb E Z_k^2<\infty$ 与实际净输入 $Z_k-\varepsilon$。记一条前向随机游走为
$$
P_n=\sum_{k=0}^{n-1}Z_k,\qquad X^{(\varepsilon)}_n=P_n-\varepsilon n,\qquad P_0=0 .
$$
由第六章的平稳构造，且倒读有限个独立输入不改变其联合分布，平稳等待 $W_\varepsilon^*$ 的分布等于 $\sup_{n\ge0}X^{(\varepsilon)}_n$ 的分布。两者的分布等式可先限制到有限最大值，再用单调极限。负漂移时该最大值几乎处处有限。

**引理 13.1（遥远窗口的概率界）。** 对任意整数 $N\ge1$，
$$
\mathbb P\left(\sup_{n\ge N} X^{(\varepsilon)}_n>0\right)
\le \frac{4\sigma^2}{\varepsilon^2N}.
\tag{13.1}
$$

**证明。** 若在 $[2^jN,2^{j+1}N]$ 内某时刻 $n$ 有 $X^{(\varepsilon)}_n>0$，则 $\max_{k\le 2^{j+1}N}|P_k|\ge \varepsilon 2^jN$。对独立居中增量，Kolmogorov 最大不等式给
$$
\mathbb P\!\left(\max_{k\le 2^{j+1}N}|P_k|\ge\varepsilon 2^jN\right)
\le \frac{2^{j+1}N\sigma^2}{\varepsilon^2 2^{2j}N^2}
=\frac{2\sigma^2}{\varepsilon^2 N}2^{-j}.
$$
此不等式也可从 $\{P_k^2\}$ 为非负次鞅的最大不等式得到。对 $j\ge0$ 求和即得 (13.1)。这不是说每个固定 $\varepsilon$ 下等待的分布已经是指数，而是说在 $N$ 取重标时间 $T/\varepsilon^2$ 的量级时，截掉其后的正超越统一只花 $O(1/T)$ 的概率。

**定理 13.2（平稳重交通极限）。** 在上述模型中，
$$
\varepsilon W_\varepsilon^*\ \Rightarrow\
M:=\sup_{t\ge0}[\sigma B(t)-t].
\tag{13.2}
$$

**证明。** 分别记完整最大值和有限最大值为
$$
M_\varepsilon=\varepsilon\sup_{n\ge0}X_n^{(\varepsilon)},\qquad
M_{\varepsilon,T}=\varepsilon\max_{0\le n\le N_{\varepsilon,T}}X_n^{(\varepsilon)},\quad
N_{\varepsilon,T}=\lceil T/\varepsilon^2\rceil .
$$
后者至少为零。如果二者不同，就在截断点之后出现严格正超越。由 (13.1)，$\mathbb P(M_\varepsilon\ne M_{\varepsilon,T})\le4\sigma^2/T$。对固定 $T$，在第十二章的插值输入中取初值零，得到 $X_\varepsilon\Rightarrow\sigma B-t$。插值最大值在节点处取得，而末端时刻 $\varepsilon^2N_{\varepsilon,T}$ 趋于 $T$；取上确界的运算在一致收敛且终点趋于 $T$ 时连续，故
$$
M_{\varepsilon,T}\Rightarrow M_T:=\sup_{0\le t\le T}(\sigma B(t)-t).
$$
Brownian 端也可以得到同一类截断控制：在 $[2^jT,2^{j+1}T]$ 出现正超越时，$\sup_{u\le2^{j+1}T}|\sigma B(u)|\ge2^jT$；用非负次鞅 $\{\sigma^2 B(u)^2\}$ 的最大不等式并对 $j$ 求和，得 $\mathbb P(\sup_{t\ge T}(\sigma B(t)-t)>0)\le4\sigma^2/T$。由连续性，有限窗的最大值有限，此概率界趋零也保证 $M$ 几乎处处有限。对任一有界连续测试函数 $f$，将 $\mathbb E f(M_\varepsilon)$ 和 $\mathbb E f(M)$ 先分别换成有限窗版本，总误差至多 $16\|f\|_\infty\sigma^2/T$。再令 $\varepsilon\downarrow0$，最后令 $T\to\infty$，即得所需弱收敛。

## 13.2 负漂移 Brownian 运动的上确界分布

**命题 13.3（指数参数）。** 对 $M$ 如 (13.2)，有
$$
\mathbb P(M>b)=\exp(-2b/\sigma^2)\quad(b\ge0).
\tag{13.3}
$$
所以 (13.2) 的极限是率为 $2/\sigma^2$、均值为 $\sigma^2/2$ 的指数分布。

**证明。** 写 $Y_t=\sigma B(t)-t$，令 $\theta=2/\sigma^2$。Brownian 独立高斯增量给 $\mathbb E e^{\theta(Y_{t+h}-Y_t)}=e^{h(-\theta+\theta^2\sigma^2/2)}=1$，所以 $e^{\theta Y_t}$ 为均值一的鞅。设 $a,b>0$，$\tau$ 为 $Y$ 首次到达 $-a$ 或 $b$ 的时刻。它几乎处处有限：若在任一整数时刻还未离开 $(-a,b)$，下一单位时间的增量超过 $a+b$ 的概率是一个与当前位置无关的正数；迭代得到未离开的概率趋零。由路径连续，停住后的指数过程被 $e^{\theta b}$ 界住。先在 $t\wedge\tau$ 应用有界时刻的可选停止，再令 $t\to\infty$ 取支配极限，得
$$
1=e^{\theta b}p+e^{-\theta a}(1-p),\qquad
p=\mathbb P(Y\text{ 先到 } b\text{ 而非 }-a)
=\frac{1-e^{-\theta a}}{e^{\theta b}-e^{-\theta a}}.
$$
令 $a\to\infty$，事件递增到「曾到达 $b$」：若曾到达，之前在有限时段内有有限下界，足够大的 $a$ 不会先被触及。故到达概率为 $e^{-\theta b}$。最后，「$M>b$」等于曾到达 $b+1/j$ 的事件对所有正整数 $j$ 的并（可直接用连续性），得 (13.3)，包括 $b=0$。结论是分布极限，不能只靠这一步把平稳均值也直接取极限。

## 13.3 平稳上确界与反射过程不变分布

从零出发，有限窗极限的反射过程是 $R(t)=Y_t-\inf_{0\le s\le t}Y_s$，因为 $Y_0=0$。故
$$
R(t)=\sup_{0\le u\le t}(Y_t-Y_{t-u}).
$$
对固定 $t$，反向读取的增量过程 $(Y_t-Y_{t-u})_{0\le u\le t}$ 与 $(Y_u)_{0\le u\le t}$ 同分布：正向的相邻无交叠增量独立，倒序读取仍独立，且每一段的均值与方差只取决于长度；连续性将有限维分布的相等提升为路径律相等。故 $R(t)\overset{\rm d}=M_t$，而 $M_t\uparrow M$。这说明从空队在重标时间 $t$ 观察、再令 $t\to\infty$，得到与先取排队平稳分布再重标同一个一维极限。前一条结论只看固定窗口；后一条之所以成立，是因为另外证明了 (13.1)，不只是交换极限记号。关于更一般的平稳重交通极限可对读 [Whitt 与 You 的 GI/GI/1 研究](https://www.columbia.edu/~ww2040/Dep_121017.pdf)。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 对练习 12.3 中的独立服务与到达间隔模型，求 $\varepsilon W_\varepsilon^*$ 与 $(1-\rho_\varepsilon)W_\varepsilon^*$ 各自指数极限的率、均值，并说明哪一步只是换算尺度。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 令 $Y_t=\sqrt2\,B(t)-t$，从零出发。求它先到 $\log2$ 而非 $-\log2$ 的概率，以及没有下方障碍时曾到 $\log2$ 的概率；解释两个概率为什么不同。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 另设 $Z_k$ 有界，证明存在 $c>0$，使对充分小 $\varepsilon$ 有 $\mathbb E e^{c\varepsilon(Z_0-\varepsilon)}\le1$。利用第六章指数超鞅界，给出 $\varepsilon W_\varepsilon^*$ 的统一指数尾界，并证明其均值及方差收敛到极限指数分布的相应量。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 令 $R^x=\Gamma(x+\sigma B-t)$，记 $P_h f(x)=\mathbb E f(R^x(h))$。对有界连续 $f$ 证明 $P_h f$ 连续。由习题 12.2 的重启公式和本章的从零长期极限，证明式 (13.3) 给出的指数分布对这个反射过程不变。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 设基础到达间隔 $A$ 为均值 $m$ 的指数分布，且与均值同为 $m$、二阶矩有限的服务 $S$ 独立。将实际到达间隔改为 $A/(1-\delta)$，其中 $0<\delta<1$，不再用第十二章的加常数办法。记 $\varepsilon_\delta=\mathbb E[A/(1-\delta)-S]$。比较居中部分和与基础居中部分和，应用最大不等式证明同一扩散和截断论证仍适用。最后把 $\varepsilon_\delta W_\delta^*$ 换算为 $\delta W_\delta^*$，与第十一章核对参数。

</div>
