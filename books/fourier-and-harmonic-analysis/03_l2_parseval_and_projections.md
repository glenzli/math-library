# 第三章　平方积分与 Parseval 恒等式

用一条曲线代替另一条曲线，怎样判断代替得好不好？若直接把两条曲线的差积分，正负可能正好抵消。例如，用 $\sin x$ 代替零函数，差在一个周期上的积分是零；但两条曲线并不贴合，$\sin^2 x$ 在一个周期内的平均值是 $1/2$。先平方再取平均，就能把这种偏离算进去。现在只准用常数、正弦和余弦来拟合，而且只准用前几阶频率。第一章算出的 Fourier 系数，真的能让这个平均平方误差最小吗？即使每次都选到了最好的拟合，随着可用频率越来越多，误差也未必自动趋于零。这是两个不同的问题：前一个靠正交来解，后一个需要知道三角多项式究竟能逼近哪些函数。

## 3.1 怎样量出平方误差

固定一个周期 $I=[-\pi,\pi]$。函数允许取复值，用 $C_{\mathrm{per}}$ 表示全体连续的 $2\pi$ 周期复值函数。对复值的误差，要取模的平方；再除以周期长度，所得的就是平均值。例如，常数误差 $c$ 的平均平方是 $|c|^2$。

**定义 3.1（平方积分长度）。** 设 $f,g$ 是 $2\pi$ 周期函数。若两者在 $I$ 上有界且 Riemann 可积，以下用 Riemann 积分；若两者在 $I$ 上 Lebesgue 可测且 $\int_I |f|^2\,dx$、$\int_I |g|^2\,dx$ 都有限，则也可用 Lebesgue 积分。定义
$$
\langle f,g\rangle=\frac{1}{2\pi}\int_I f(x)\overline{g(x)}\,dx,
\qquad
\|f\|_2=\sqrt{\langle f,f\rangle}.
$$
用 $P$ 代替 $f$ 的平均平方误差是 $\|f-P\|_2^2$；称 $P_N$ 均方收敛到 $f$，是指 $\|f-P_N\|_2\to0$。

有界 Riemann 可积函数的乘积仍 Riemann 可积。在 Lebesgue 情形，$2|f\overline g|\le |f|^2+|g|^2$ 保证配对的积分存在。两种积分都适用时，数值相同。配对对第一个变量线性，对第二个变量共轭线性，且 $\langle g,f\rangle=\overline{\langle f,g\rangle}$。积分形式的 Cauchy–Schwarz 不等式给出 $|\langle f,g\rangle|\le\|f\|_2\|g\|_2$。将 $\|f+g\|_2^2$ 展开，用这条不等式控制交叉项，就得到三角不等式 $\|f+g\|_2\le\|f\|_2+\|g\|_2$。

在连续函数上，$\|f\|_2=0$ 蕴含 $f$ 恒为零。事实上，若 $f$ 在某一点不为零，由周期性可在 $I$ 内找到这样一点。连续性保证在它附近的一段正长度区间上，$|f|$ 至少有该点模长的一半。把平方在这段区间上积分，就得到严格正的下界。

记 $e_n(x)=e^{inx}$，其中 $n\in\mathbb Z$。第一章求 Fourier 系数时所用的三角正交关系，在复指数记号下是
$$
\langle e_n,e_m\rangle
=\frac{1}{2\pi}\int_I e^{i(n-m)x}\,dx
=\begin{cases}
1,&n=m,\\
0,&n\ne m.
\end{cases}
$$
当 $n=m$ 时，被积函数恒为 $1$；当 $n\ne m$ 时，原函数 $e^{i(n-m)x}/(i(n-m))$ 在积分两端取值相同。归一化的好处是每个 $e_n$ 的平方积分长度都恰为 $1$。

**定义 3.2（Fourier 系数与部分和）。** 对满足定义 3.1 可积条件的 $2\pi$ 周期函数 $f$，以及任意非负整数 $N$，记
$$
\widehat f(n)=\langle f,e_n\rangle\quad(n\in\mathbb Z),
\qquad
S_N f=\sum_{|n|\le N}\widehat f(n)e_n,
\qquad
\mathcal T_N=\left\{\sum_{|n|\le N}c_ne_n:\ c_n\in\mathbb C\right\}.
$$
$\mathcal T_N$ 是频率上限为 $N$ 的复三角多项式空间；其中的实值函数组成第一章的实三角多项式空间。特别地，$\mathcal T_0$ 只含常数，$S_0 f$ 就是 $f$ 在一个周期上的平均值。

## 3.2 有限投影与 Bessel 不等式

固定频率上限以后，改变拟合曲线，就是给它加上一个 $\mathcal T_N$ 中的多项式。若拟合留下的误差已经与这些改动全部正交，再作改动就只会多出一项平方误差。

**命题 3.3（有限投影的勾股式）。** 设 $f$ 是 $2\pi$ 周期复值函数，在 $I$ 上有界且 Riemann 可积，或在 $I$ 上 Lebesgue 可测且平方可积。对任意非负整数 $N$ 和任意 $P\in\mathcal T_N$，有
$$
\langle f-S_N f,P\rangle=0,\qquad
\|f-P\|_2^2=\|f-S_N f\|_2^2+\|S_N f-P\|_2^2.
$$
因此，$S_N f$ 是 $\mathcal T_N$ 中唯一使平均平方误差最小的多项式。

**证明。** 对每个 $|m|\le N$，由定义 3.2 与第 3.1 节的正交式，
$$
\langle f-S_N f,e_m\rangle
=\widehat f(m)-\sum_{|n|\le N}\widehat f(n)\langle e_n,e_m\rangle=0.
$$
将任意 $P\in\mathcal T_N$ 写成这些 $e_m$ 的线性组合，就得到 $\langle f-S_N f,P\rangle=0$。现在把 $f-P$ 拆成 $f-S_N f$ 与 $S_N f-P$。后一项属于 $\mathcal T_N$，所以展开平方积分时，两个交叉项都为零。这就得到勾股式。

同一个正交式还给出 $\|\sum_{|n|\le N}d_ne_n\|_2^2=\sum_{|n|\le N}|d_n|^2$。所以 $\|S_N f-P\|_2^2$ 只有在所有差系数都为零时才为零，也就是 $P=S_N f$。这证明了唯一性。

**命题 3.4（Bessel 不等式）。** 设 $f$ 是 $2\pi$ 周期复值函数，在 $I$ 上有界且 Riemann 可积，或在 $I$ 上 Lebesgue 可测且平方可积。则对每个非负整数 $N$，
$$
\|f-S_N f\|_2^2=\|f\|_2^2-\sum_{|n|\le N}|\widehat f(n)|^2.
$$
特别地，
$$
\sum_{n\in\mathbb Z}|\widehat f(n)|^2\le \|f\|_2^2,
$$
其中左端是非负有限和 $\sum_{|n|\le N}|\widehat f(n)|^2$ 随 $N\to\infty$ 的极限。

**证明。** 在命题 3.3 中取 $P=0$，便有 $\|f\|_2^2=\|f-S_N f\|_2^2+\|S_N f\|_2^2$。用该命题证明中的有限正交计算展开最后一项，得到残差公式。残差非负，因此系数平方的有限和有上界 $\|f\|_2^2$。这些和又随 $N$ 单调增加，取极限即得不等式。

Bessel 不等式只说明投影取走的平方长度不会超过原来的总量。它没有说明剩下的误差会不会降到零。

**反例 3.5（只增加余弦项）。** 对 $f(x)=\sin x$，若只允许用 $P(x)=c_0+\sum_{n=1}^N c_n\cos(nx)$ 拟合，无论 $N$ 多大，最小平均平方误差都是 $1/2$。因为 $P$ 是偶函数，$f\overline P$ 是奇函数，在 $I$ 上的积分为零。展开平方便得
$$
\|\sin x-P\|_2^2=\|\sin x\|_2^2+\|P\|_2^2=\tfrac12+\|P\|_2^2.
$$
取 $P=0$ 达到最小值。这里每一步都能找到最佳拟合，但缺少正弦方向，误差始终不降。

## 3.3 从一致逼近到 Parseval 恒等式

允许使用全部三角频率后，怎样排除误差停在正数的情形？不必直接估计 $S_N f$ 在各点的值。只要找到别的三角多项式，使误差任意小，最佳逼近的性质就能把这个结论交给 $S_N f$。第二章的定理 2.7 给出了所需的 Fejér 多项式。下列引理在本章的记号下重述该定理。

**引理 3.6（Fejér 一致逼近）。** 设 $f:\mathbb R\to\mathbb C$ 连续且以 $2\pi$ 为周期。对每个非负整数 $M$，令
$$
\sigma_M f=\frac{1}{M+1}\sum_{j=0}^M S_j f .
$$
则 $\sigma_M f\in\mathcal T_M$，且 $\|\sigma_M f-f\|_\infty\to0$，其中 $\|u\|_\infty=\sup_{x\in I}|u(x)|$。因而对每个 $\varepsilon>0$，都有三角多项式 $Q$ 满足 $\|f-Q\|_\infty<\varepsilon$。

**证明。** 定义 3.2 中的每个 $S_j f$ 只含 $|n|\le j$ 的频率，故其平均 $\sigma_M f$ 属于 $\mathcal T_M$。第二章 Fejér 核部分的卷积公式适用于在一个周期上 Riemann 可积的 $2\pi$ 周期函数和非负整数 $M$。在这里的归一化下，
$$
\sigma_M f(x)=\frac1{2\pi}\int_I f(x-t)F_M(t)\,dt,\qquad
F_M(t)=\frac1{M+1}\left|\sum_{j=0}^M e^{ijt}\right|^2.
$$
核非负。用第 3.1 节的正交式积分这个有限和的模平方，得到 $(2\pi)^{-1}\int_I F_M(t)\,dt=1$。另一方面，对 $0<\delta<\pi$ 和 $\delta\le |t|\le\pi$，等比求和给出
$$
F_M(t)=\frac{\sin^2((M+1)t/2)}{(M+1)\sin^2(t/2)}
\le \frac{1}{(M+1)\sin^2(\delta/2)}.
$$
在 $t=0$ 处使用有限和的定义，$F_M(0)=M+1$，不需要除以 $\sin(t/2)$。

给定 $\varepsilon>0$，把 $x$ 按周期移到 $I$。由 $f$ 在 $[-2\pi,2\pi]$ 上一致连续，可取 $0<\delta<\pi$，使 $|t|<\delta$ 时 $|f(x-t)-f(x)|<\varepsilon/2$，且此选择与 $x$ 无关。利用核的积分归一化，把 $\sigma_M f(x)-f(x)$ 写成 $f(x-t)-f(x)$ 对核的积分。在 $|t|<\delta$ 的部分用一致连续性，在其余部分用刚才的核估计，得到
$$
|\sigma_M f(x)-f(x)|
\le \frac{\varepsilon}{2}
+\frac{2\|f\|_\infty}{(M+1)\sin^2(\delta/2)}.
$$
第二项与 $x$ 无关，随 $M$ 增大趋于零，故得到一致收敛。

**定理 3.7（均方收敛与 Parseval 恒等式）。** 设 $f:\mathbb R\to\mathbb C$ 连续且以 $2\pi$ 为周期。对定义 3.2 的普通 Fourier 部分和，有
$$
\lim_{N\to\infty}\|f-S_N f\|_2=0,\qquad
\frac1{2\pi}\int_I |f(x)|^2\,dx
=\sum_{n\in\mathbb Z}|\widehat f(n)|^2.
$$

**证明。** 给定 $\varepsilon>0$，由引理 3.6 取 $Q\in\mathcal T_M$，使 $\|f-Q\|_\infty<\varepsilon$。因为积分已除以周期长度，$\|f-Q\|_2\le\|f-Q\|_\infty$。对每个 $N\ge M$，同一个 $Q$ 也属于 $\mathcal T_N$。由命题 3.3 的最佳逼近性质，
$$
\|f-S_N f\|_2\le\|f-Q\|_2<\varepsilon.
$$
这就证明了普通部分和的均方收敛。再在命题 3.4 的残差公式中令 $N\to\infty$，左边趋于零，便得到 Parseval 恒等式。这里没有把无穷级数逐项平方后积分，也不需要先证明逐点收敛。

若 $f$ 是实值连续周期函数，用实三角系数 $a_n=\pi^{-1}\int_I f(x)\cos(nx)\,dx$（$n\ge0$）和 $b_n=\pi^{-1}\int_I f(x)\sin(nx)\,dx$（$n\ge1$），则 $\widehat f(0)=a_0/2$，而 $\widehat f(\pm n)=(a_n\mp i b_n)/2$（$n\ge1$）。把正、负频率的平方项两两合并，Parseval 恒等式就写成
$$
\|f\|_2^2=\frac{a_0^2}{4}+\frac12\sum_{n=1}^\infty(a_n^2+b_n^2).
$$

**例题 3.8（用折线求一个数项级数）。** 设 $f(x)=|x|$（$x\in I$），并作 $2\pi$ 周期延拓。求 $f$ 的 Fourier 系数，并计算 $\sum_{k=0}^\infty(2k+1)^{-4}$。

**解。** 两端的函数值同为 $\pi$，因此延拓后仍连续。由偶性，积分中的正弦项为零。定义 3.2 给出
$$
\widehat f(0)=\frac1\pi\int_0^\pi x\,dx=\frac{\pi}{2}.
$$
当整数 $n\ne0$ 时，分部积分得到
$$
\widehat f(n)=\frac1\pi\int_0^\pi x\cos(nx)\,dx
=\frac1\pi\left[\frac{x\sin(nx)}n+\frac{\cos(nx)}{n^2}\right]_0^\pi
=\frac{(-1)^n-1}{\pi n^2}.
$$
非零偶频率的系数为零，奇频率的系数为 $-2/(\pi n^2)$。直接积分则有 $\|f\|_2^2=\pi^{-1}\int_0^\pi x^2\,dx=\pi^2/3$。应用定理 3.7，把正、负奇频率都计入，得到
$$
\frac{\pi^2}{3}=\frac{\pi^2}{4}
+\frac{8}{\pi^2}\sum_{k=0}^\infty\frac1{(2k+1)^4}.
$$
解得所求的和为 $\pi^4/96$。这个计算用的是同一个平均平方的两种算法，不必在某一点代入 Fourier 级数。

## 3.4 均方误差看不见的差别

**反例 3.9（均方误差为零，函数值仍可不同）。** 令 $h(x)=1$ 当 $x\in2\pi\mathbb Z$，其余各点令 $h(x)=0$。在 $I$ 内，它只在 $0$ 处非零。把 $0$ 围在任意短的区间内，区间外的被积函数为零，便知 $h^2$ 的 Riemann 积分为零。同理，$h(x)e^{-inx}$ 的积分对每个整数 $n$ 都为零。因此 $\|h\|_2=0$，且每个 $S_Nh$ 都是零函数。虽然 $\|h-S_Nh\|_2=0$，但 $S_Nh(0)$ 从不等于 $h(0)=1$，也不收敛到它。

如果要把平方积分长度用在更广的函数范围，恰当的做法不是为这个单点指定一个特殊值，而是把只在零测集上不同的函数视作同一个对象。

**定义 3.10（$L^2$ 等价类）。** $L^2(I)$ 的元素是在 $I$ 上 Lebesgue 可测且平方可积的复值函数的等价类。两个代表元等价，是指它们几乎处处相等，即不相等的点组成零测集。需要周期代表元时，可在 $[-\pi,\pi)$ 上取值再作周期延拓；端点的取值不影响等价类。

Lebesgue 积分不因改动零测集上的值而改变，所以平方积分长度和 Fourier 系数都不依赖代表元。反过来，若 $\|f-g\|_2=0$，则对每个正整数 $k$，集合 $A_k=\{x\in I:|f(x)-g(x)|\ge 1/k\}$ 必为零测集：若它有正测度，平方积分至少会收到该集合上 $1/k^2$ 的贡献。$\{f\ne g\}$ 是这些集合的可数并，仍是零测集。因此零距离恰好对应同一个等价类。

**命题 3.11（圆周上的连续与三角多项式逼近）。** 设 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$，归一化长度测度为 $dm=dx/(2\pi)$。对任意 $1\le p<\infty$，连续周期函数在 $L^p(\mathbb T)$ 中稠密，三角多项式也在其中稠密。

**证明。** 给定可测集 $E\subset\mathbb T$ 与 $\delta>0$，可取开集 $O$ 和闭集 $F$，使 $F\subset E\subset O$ 且 $m(O\setminus F)<\delta$。事实上，按长度外测度的开区间覆盖，在基本区间内可取总长度小于 $2\pi(m(E)+\delta/2)$ 的可数开区间覆盖 $E$ 的代表。将这些区间投到圆周，它们的开并为 $O$，测度至多为各区间归一化长度之和，所以 $m(O\setminus E)<\delta/2$。对 $\mathbb T\setminus E$ 作同样的外逼近，再取开并的补集为 $F$，得到 $m(E\setminus F)<\delta/2$。

当 $F$ 与 $O^c$ 都非空时，取以圆周距离定义的连续函数
$$
g(x)=\frac{d(x,O^c)}{d(x,F)+d(x,O^c)} .
$$
两闭集不交，分母处处为正。函数 $g$ 介于零和一之间，在 $F$ 上为一，在 $O^c$ 上为零。若 $F=\varnothing$，可取 $g=0$，若 $O^c=\varnothing$，也可取 $g=1$。这些选择均给出 $\|g-\mathbf1_E\|_p^p\le m(O\setminus F)<\delta$。

每个 $L^p$ 函数可以先截去模过大的部分，再将实部和虚部的有界值域各分成短区间，得到在 $L^p$ 中逼近它的简单函数。对简单函数的各项使用上述连续逼近，便得连续函数稠密。引理 3.6 再把任一连续函数一致逼近，而 $m(\mathbb T)=1$ 使一致误差也控制 $L^p$ 误差，故三角多项式稠密。

**推论 3.12（一般平方可积函数的 Parseval 恒等式）。** 对任意 $f\in L^2(\mathbb T)$，$S_Nf\to f$ 在 $L^2$ 中成立，且 $\|f\|_2^2=\sum_{n\in\mathbb Z}|\widehat f(n)|^2$。

**证明。** 给定 $\varepsilon>0$，由命题 3.11 取三角多项式 $Q\in\mathcal T_M$ 使 $\|f-Q\|_2<\varepsilon$。对每个 $N\ge M$，命题 3.3 的最佳逼近性质给出 $\|f-S_Nf\|_2\le\|f-Q\|_2<\varepsilon$，再在命题 3.4 的残差等式中取极限，即得 Parseval 恒等式。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1**　设 $f(x)=1+2\sin x-3\cos(2x)$。分别在 $\mathcal T_0$、$\mathcal T_1$、$\mathcal T_2$ 中求最佳平方逼近，并算出各自的最小平均平方误差。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2**　设 $f\in C_{\mathrm{per}}$，$N$ 是非负整数。证明
$$
\|f-S_N f\|_2^2=\sum_{|n|>N}|\widehat f(n)|^2.
$$
若所有 $|n|>N$ 的 Fourier 系数都为零，证明 $f$ 在每一点都等于 $S_N f$。去掉连续性之后，这个逐点结论还成立吗？说明理由。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3**　设 $N$ 是非负整数。证明对每个 $P\in\mathcal T_N$，
$$
|P(0)|\le\sqrt{2N+1}\,\|P\|_2,
$$
并证明常数 $\sqrt{2N+1}$ 不能减小。用达到等号的多项式构造一列均方收敛到零、但在 $0$ 处不收敛到零的三角多项式。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4**　设 $f,g\in C_{\mathrm{per}}$。证明
$$
\langle f,g\rangle
=\sum_{n\in\mathbb Z}\widehat f(n)\overline{\widehat g(n)},
$$
并证明右边的级数绝对收敛。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5**　设 $f(x)=x$ 当 $-\pi<x<\pi$，令 $f(-\pi)=f(\pi)=0$，再作 $2\pi$ 周期延拓。求其 Fourier 系数，用 Bessel 不等式给 $\sum_{n=1}^\infty n^{-2}$ 一个上界。接着，对 $0<\delta<\pi$，构造一个连续周期函数 $g_\delta$，使它在 $[-\pi+\delta,\pi-\delta]$ 上等于 $f$，在两端各用一段直线接到端点值 $0$。估计 $\|f-g_\delta\|_2$，不用一般的 $L^2$ 密度定理，证明上述上界就是该级数的和。

</div>
