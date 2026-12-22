# 第三章　临界磁化为什么不是高斯涨落

上一章表明，临界点 $a=1,b=0$ 只有一个磁化峰，且每格磁化趋于零。零的附近还有什么可算？若各自旋独立，总磁化的典型大小是 $\sqrt N$。但在临界点，把熵和能量放到一起，通常收紧磁化的二次项正好抵消。为找到真正的宽度，不能再只比较极大值；需要保留下一项，并用网格上的权重算出一个完整的极限分布。

## 3.1 二次项消掉以后

**引理 3.1（熵差的四次项）。** 沿用定义 2.4，记 $I(m)=\log2-s(m)$。在 $|m|<1$ 时，
$$
I(m)=\sum_{j=1}^{\infty}\frac{m^{2j}}{(2j-1)(2j)}
=\tfrac12 m^2+\tfrac1{12}m^4+O(m^6)\quad(m\to0).
$$
在整个 $[-1,1]$ 上都有 $I(m)\ge m^2/2+m^4/12$。

**证明。** $I(0)=0$，且 $I'(m)=\operatorname{arctanh}m$。先把 $(1-m^2)^{-1}$ 展成几何级数，再在任意固定的 $[-r,r]$（$0<r<1$）内逐项积分两次，从 $0$ 积到 $m$，就得到级数。所有项的系数为正且幂次为偶数，故前两项给出下界；两端由连续性覆盖。余项为 $O(m^6)$，例如在 $|m|\le1/2$ 时，可以用几何级数控制从 $m^6$ 起的项。

在零场临界点，$N(\Phi_{1,0}(m)-\log2)=-Nm^4/12+O(Nm^6)$。令 $m=y/N^{1/4}$，四次项就变成固定大小 $-y^4/12$；相应地，总磁化的尺度是 $N^{3/4}$。为看清哪些温度和外场变化也能保留在极限中，写成
$$
a_N=1+\alpha N^{-1/2},\qquad b_N=\gamma N^{-3/4},
\qquad Y_N=N^{1/4}M_N=\frac{S_N}{N^{3/4}},
$$
其中 $\alpha,\gamma\in\mathbb R$ 固定。此时 $N(a_N-1)m^2/2=\alpha y^2/2$、$Nb_Nm=\gamma y$，也是固定大小。这个随 $N$ 缩小的参数范围叫作本章的临界窗口。

## 3.2 从离散权重得到极限密度

**引理 3.2（远离全同向构型的 Stirling 估计）。** 固定 $0<r<1$。对满足 $|m_{k,N}|\le r$ 的格点，令 $m=m_{k,N}$，则
$$
\binom Nk=\sqrt{\frac{2}{\pi N}}\,
\frac{e^{Ns(m)}}{\sqrt{1-m^2}}\bigl(1+O_r(N^{-1})\bigr).
$$
误差对这些格点一致。

**证明。** 使用带余项的 Stirling 公式 $n!=\sqrt{2\pi n}(n/e)^n e^{O(1/n)}$（$n\ge1$）。因 $k/N=(1+m)/2$，在给定范围内 $k$ 和 $N-k$ 都至少是 $N(1-r)/2$，三处余项的对数总和是 $O_r(1/N)$。对 $\binom Nk=N!/(k!(N-k)!)$，幂因子的商是 $e^{Ns(m)}$，根号因子的商是 $(2\pi Np(1-p))^{-1/2}$，其中 $p=(1+m)/2$。用 $p(1-p)=(1-m^2)/4$ 化简，再把对数误差指数化，得到结果。靠近 $m=\pm1$ 时不用这条估计，那里仍有引理 2.5 的全区间上界。

**定理 3.3（临界窗口的四次密度、矩与配分函数）。** 对上述临界窗口，令
$$
g_{\alpha,\gamma}(y)=\exp(\alpha y^2/2+\gamma y-y^4/12),\qquad
C_{\alpha,\gamma}=\int_{\mathbb R}g_{\alpha,\gamma}(y)\,dy.
$$
则 $C_{\alpha,\gamma}$ 有限且严格为正。在参数 $(a_N,b_N)$ 的 Gibbs 分布下，$Y_N$ 弱收敛到密度 $g_{\alpha,\gamma}/C_{\alpha,\gamma}$，并且对任意连续且至多多项式增长的函数 $f$ 都有
$$
\lim_{N\to\infty}\mathbb E[f(Y_N)]
=\frac1{C_{\alpha,\gamma}}\int_{\mathbb R} f(y)\,g_{\alpha,\gamma}(y)\,dy .
$$
同一归一化还给出
$$
\lim_{N\to\infty}\frac{Z_N(a_N,b_N)}{2^N N^{1/4}}
=\frac{C_{\alpha,\gamma}}{\sqrt{2\pi}}.
$$

**证明。** 密度分子的四次负项压过二次项和一次项，故积分有限，正性显然。还要证明有限格点的远端不会漏掉质量。令
$$
y_k=N^{1/4}m_{k,N},\qquad \Delta_N=2N^{-3/4},\qquad
A_N(y_k)=\frac{w_N(k)}{2^N\sqrt{2/(\pi N)}} ,
$$
其中 $w_N$ 取参数 $a_N,b_N$。在固定的有界 $y$ 区间里，$m=y/N^{1/4}$ 一致趋于零。由引理 3.1，
$$
N\bigl(\Phi_{a_N,b_N}(m)-\log2\bigr)
=\alpha y^2/2+\gamma y-y^4/12+O(N^{-1/2}|y|^6).
$$
引理 3.2 中的因子 $(1-m^2)^{-1/2}$ 在同一区间一致趋于 $1$，从而 $A_N(y_k)-g_{\alpha,\gamma}(y_k)$ 在该区间的格点上一致趋于零。

接着控制尾部。若 $|m|\le1/2$，由引理 3.1 的全区间下界和引理 3.2，
$$
A_N(y_k)\le C\exp\bigl(-y_k^4/12+|\alpha|y_k^2/2+|\gamma|\,|y_k|\bigr)
$$
对充分大 $N$ 成立，其中 $C$ 与 $N$ 无关。若 $|m|>1/2$，引理 2.5 给出同一个指数上界，只是前因子换成 $\sqrt{\pi N/2}$。这时 $y_k^4>N/16$、$|y_k|\le N^{1/4}$，所以对充分大 $N$，该指数不超过 $-N/384$。因此这部分任意固定多项式加权后的总和，乘以网格间距 $\Delta_N$，都趋于零。

对剩下的 $|m|\le1/2$ 部分，固定一个至多多项式增长的连续 $f$。当 $|y|$ 足够大时，四次负项也压过 $|f(y)|$ 的多项式上界，因此 $|f(y_k)| A_N(y_k)\le C' e^{-|y_k|^4/48}$。在正半轴上，此上界随 $y_k$ 递减；$\Delta_N e^{-y_k^4/48}$ 不超过它在 $[y_k-\Delta_N,y_k]$ 上的积分。负半轴用反射作同样估计。因 $\Delta_N\le2$，尾部 $|y_k|>R$ 的两侧和乘以 $\Delta_N$，被 $2C'\int_{R-2}^\infty e^{-y^4/48}\,dy$ 控制，可随 $R\to\infty$ 任意缩小。

在 $[-R,R]$ 里，前面的一致近似和普通 Riemann 和给出积分；网格是否以零为格点不影响结论，因为间距趋于零。合并尾界，得到
$$
\Delta_N\sum_{k=0}^N f(y_k) A_N(y_k)
\longrightarrow \int_{\mathbb R} f(y)g_{\alpha,\gamma}(y)\,dy .
$$
先用 $f=1$ 得分母趋于 $C_{\alpha,\gamma}$，再作比值得期望极限。配分函数公式则由 $Z_N=2^N\sqrt{2/(\pi N)}\sum_k A_N(y_k)$ 和 $\Delta_N=2N^{-3/4}$ 直接化简得到。

**推论 3.4（单个格点的概率）。** 对任意固定 $R<\infty$，在 $|y_k|\le R$ 的格点上一致有
$$
\frac{\mathbb P_{N,a_N,b_N}(Y_N=y_k)}{\Delta_N}
-\frac{g_{\alpha,\gamma}(y_k)}{C_{\alpha,\gamma}}\longrightarrow0 .
$$

**证明。** 左式的第一项等于 $A_N(y_k)/(\Delta_N\sum_j A_N(y_j))$。定理 3.3 的证明给出了分子在紧区间上的一致估计，分母收敛到严格正的常数 $C_{\alpha,\gamma}$，故可直接取比。

## 3.3 涨落的宽度能直接读出什么

**例题 3.5（临界方差和四阶矩）。** 取 $\alpha=\gamma=0$，即 $a_N=1,b_N=0$。极限分布关于零对称。令 $\Gamma(z)=\int_0^\infty u^{z-1}e^{-u}\,du$（$z>0$），换元 $u=y^4/12$ 可得，对任意整数 $j\ge0$，
$$
\frac{\int_{\mathbb R}y^{2j}e^{-y^4/12}\,dy}{\int_{\mathbb R}e^{-y^4/12}\,dy}
=12^{j/2}\frac{\Gamma((2j+1)/4)}{\Gamma(1/4)}.
$$
因此，定理 3.3 的矩收敛给出
$$
\frac{\operatorname{Var}_{N,1,0}(S_N)}{N^{3/2}}
\longrightarrow \sqrt{12}\,\frac{\Gamma(3/4)}{\Gamma(1/4)},
\qquad \mathbb E_{N,1,0}[Y_N^4]\longrightarrow3.
$$
第一式利用了每个有限 $N$ 的零场均值都是零；第二式用 $\Gamma(5/4)=\Gamma(1/4)/4$，可由分部积分验证。极限密度的对数含四次项而不是二次项，它并非高斯分布。

**例题 3.6（零场窗口里峰可以分成两个）。** 保持 $\gamma=0$ 而让 $\alpha$ 改变。极限密度的对数导数为 $\alpha y-y^3/3$。若 $\alpha\le0$，密度在正半轴递减，只有零处一个峰；若 $\alpha>0$，它在正半轴先升后降，峰落在 $y=\sqrt{3\alpha}$，另一峰在 $-\sqrt{3\alpha}$。对应回每格磁化，两峰都在随 $N$ 缩小的 $N^{-1/4}$ 尺度内。它们不是在固定低温下彼此保持正常数距离的宏观两相。

不同温区的尺度确实不同：固定 $a<1$ 时二次项仍在，按 $\sqrt N$ 缩放总磁化给出高斯极限，见练习 3.4。这里的四次律和临界窗口是对全连接二值模型证明的，不外推到第一章的近邻环，也不是对所有相变模型的普适性断言。

## 继续阅读

- Richard S. Ellis、Charles M. Newman，[Limit theorems for sums of dependent random variables occurring in statistical mechanics](https://doi.org/10.1007/BF00533049)，研究依赖自旋和的不同尺度极限。本章的证明直接使用二项式计数与带尾界的离散求和。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（控制熵展开的全部余项）。** 对 $|m|<1$，证明
$$
0\le I(m)-m^2/2-m^4/12\le \frac{m^6}{30(1-m^2)}.
$$
由此写出固定 $R$ 时，在 $|y|\le R$、$m=yN^{-1/4}$ 的范围内，$N(I(m)-m^2/2)-y^4/12$ 随 $N$ 消失的一个统一上界。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（为什么通常尺度的窄窗抓不住临界磁化）。** 在 $a=1,b=0$，记 $C=C_{0,0}$。用推论 3.4 证明
$$
\mathbb P_{N,1,0}(|S_N|\le\sqrt N)\sim \frac{2}{C}\,N^{-1/4}.
$$
要显式说明 $S_N$ 可取值的奇偶限制怎样进入计数。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（不用 Gamma 函数求四阶和八阶矩）。** 设 $Y$ 的密度与 $e^{-y^4/12}$ 成正比。对每个整数 $j\ge0$，用分部积分证明 $\mathbb E Y^{j+4}=3(j+1)\mathbb E Y^j$，并据此求 $\mathbb E Y^4$ 和 $\mathbb E Y^8$。解释该结论如何给出临界 $Y_N$ 的八阶矩极限。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（二次项没消掉时）。** 取固定 $a<1$ 和 $b=0$。令 $X_N=S_N/\sqrt N$。沿用定理 3.3 的方法，证明 $X_N$ 弱收敛到均值 $0$、方差 $(1-a)^{-1}$ 的高斯分布，并且 $Z_N(a,0)/2^N\to(1-a)^{-1/2}$。要同时处理 $|M_N|\le1/2$ 与 $|M_N|>1/2$ 的尾部。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（临界时，均值对外场更敏感）。** 先对有限 $N$ 证明
$$
\partial_b\mathbb E_{N,a,b} M_N=N\operatorname{Var}_{N,a,b}(M_N).
$$
再在 $a=1,b=0$ 处求右边除以 $N^{1/2}$ 的极限。若固定 $\alpha$、把窗口参数 $\gamma$ 视为变量，证明极限密度下的均值关于 $\gamma$ 的导数等于相应方差；说明可以在积分号下求导的理由。

</div>
