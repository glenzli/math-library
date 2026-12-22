# 第七章　对真解知道多少，就能保证多快

上一章说明，选好参数以后，固定真解可以随着读数变准而逐渐恢复。但这还没有告诉我们：噪声缩小十倍，重建误差能保证缩小多少？若真实信号可以把全部能量放在任意弱的奇异方向，甚至完全准确的读数也不能让正则化偏差在整个单位球上一致下降。

要给出速度，就需要限制那些很难观测的方向上可以藏多少信号。本章把这种限制写成一个算子幂条件。它使偏差可以估计，也让我们能用两份无法区分的读数检验：所得速率是某种算法的弱点，还是数据本身就不足以给出更好的保证？

## 7.1 用源条件限制弱响应方向

沿用第六章：$A:X\to Y$ 是实 Hilbert 空间之间的紧线性算子，$(\sigma_j,v_j,u_j)$ 是定理 6.1 的正奇异系统。记 $S=A^*A$，$\lambda_j=\sigma_j^2$。对任意 $\nu>0$，定义有界算子
$$
S^\nu w=\sum_j\lambda_j^\nu\langle w,v_j\rangle v_j,
$$
并在 $\ker A$ 上取零。级数收敛，因为 $\lambda_j^\nu\le\|A\|^{2\nu}$，所以 $S^\nu$ 不增大范数超过该因子。

**定义 7.1（源条件）。** 给定 $\nu>0$ 与 $R>0$，如果真解允许写成
$$
x^\dagger=S^\nu w,\qquad \|w\|\le R, \tag{7.1}
$$
就说它满足指数 $\nu$、半径 $R$ 的源条件。这里比较的总是落在 $(\ker A)^\perp$ 的最小范数真解。对于核分量，读数原本就不能决定它。

在奇异坐标里，式（7.1）就是 $\sum_j|\langle x^\dagger,v_j\rangle|^2/\sigma_j^{4\nu}\le R^2$，并要求核分量为零：若有表示，坐标满足这一界；若坐标满足界，则取 $w=\sum_j\sigma_j^{-2\nu}\langle x^\dagger,v_j\rangle v_j$ 即给出表示。这不是给噪声的一个假设，而是约束真解在小奇异值方向上的能量。没有它，每个 $\alpha>0$ 都可取很靠后的单个 $v_j$；即使数据完全准确，$\|R_\alpha A v_j-v_j\|=\alpha/(\lambda_j+\alpha)$ 也会在无限秩下逼近 $1$。

## 7.2 Tikhonov 的速率与饱和

记 $y^\dagger=Ax^\dagger$，观测为 $y^\delta=y^\dagger+\eta$，其中 $\|\eta\|\le\delta$。噪声项和偏差项有不同的来源：前者是用同一个参数处理两份不同的数据；后者在处理准确数据时已经存在。它们通常不正交。

**定理 7.2（源条件下的 Tikhonov 上界）。** 若 $0<\nu\le1$，且 $x^\dagger$ 满足式（7.1），则对每个 $\alpha>0$，
$$
\|R_\alpha y^\delta-x^\dagger\|
\le \frac{\delta}{2\sqrt{\alpha}}+c_\nu R\alpha^\nu,\qquad
c_\nu=
\begin{cases}
\nu^\nu(1-\nu)^{1-\nu},&0<\nu<1,\\
1,&\nu=1.
\end{cases} \tag{7.2}
$$
当 $\delta>0$ 时，取 $\alpha=(\delta/R)^{2/(2\nu+1)}$，可得一致保证
$$
\|R_\alpha y^\delta-x^\dagger\|
\le(c_\nu+\tfrac12)R^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)}. \tag{7.3}
$$
若 $\nu>1$，则式（7.2）的偏差项可改为 $R\|A\|^{2(\nu-1)}\alpha$，但一般不能改为 $O(R\alpha^\nu)$。

**证明。** 首先按式（6.3），噪声项有 $\|R_\alpha\eta\|\le\delta/(2\sqrt\alpha)$。对准确数据，在第 $j$ 个右奇异坐标上，$R_\alpha A$ 乘以 $\lambda_j/(\lambda_j+\alpha)$。由式（7.1），
$$
x^\dagger-R_\alpha A x^\dagger
=\sum_j\frac{\alpha\lambda_j^\nu}{\lambda_j+\alpha}\langle w,v_j\rangle v_j.
$$
在 $0<\nu\le1$ 时，标量系数等于 $\alpha^\nu s^\nu/(1+s)$，其中 $s=\lambda_j/\alpha$。若 $0<\nu<1$，对 $s>0$ 求导可知 $s^\nu/(1+s)$ 先增后减，最大值位于 $s=\nu/(1-\nu)$，代入得到 $c_\nu$；若 $\nu=1$，上确界为 $1$。用正交坐标估计偏差范数，再与噪声相加即得式（7.2）；所给参数使两项具有式（7.3）的同一幂次。

若 $\nu>1$，则
$$
\frac{\alpha\lambda_j^\nu}{\lambda_j+\alpha}
\le\alpha\lambda_j^{\nu-1}\le\alpha\|A\|^{2(\nu-1)}.
$$
另一方面，只要 $A\ne0$，任取一个固定正奇异方向 $v_j$ 并令 $w=Rv_j$。准确数据的偏差为 $R\alpha\lambda_j^\nu/(\lambda_j+\alpha)$，除以 $\alpha$ 后趋于 $R\lambda_j^{\nu-1}>0$。这就排除了 $\nu>1$ 时的一般 $O(R\alpha^\nu)$ 偏差界。

这种更强源条件不再改善同一滤波器的偏差幂次，称为这里的**偏差饱和**。例如，当 $\nu>1$ 且 $A\ne0$，把新的 $O(\alpha)$ 偏差界同噪声项配平，只给出 $\delta^{2/3}$ 的保证（固定 $A,R$）。这没有断言所有谱上、所有参数选择下的噪声误差都恰好按这个量级发生；它指出的是该偏差项的限制。

## 7.3 硬截断不受同一饱和限制

用阈值 $\tau>0$ 只保留 $\sigma_j\ge\tau$ 的奇异方向，定义
$$
C_\tau y=\sum_{\sigma_j\ge\tau}\frac{\langle y,u_j\rangle}{\sigma_j}v_j.
$$
因为 $A$ 紧，保留项有限；如果没有项达到阈值，就取零。阈值在奇异值 $\sigma_j$ 上，而不是在平方 $\lambda_j$ 上。

**命题 7.3（谱截断的源条件上界）。** 若 $x^\dagger$ 满足式（7.1），对任意 $\nu>0$、$\tau>0$ 都有
$$
\|C_\tau y^\delta-x^\dagger\|
\le\frac{\delta}{\tau}+R\tau^{2\nu}.
$$
取 $\tau=(\delta/R)^{1/(2\nu+1)}$，右端为 $2R^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)}$，其中 $\delta>0$。

**证明。** 在保留的坐标上，噪声的放大倍数至多为 $1/\tau$；其他读数方向不进入和式，所以 $\|C_\tau\eta\|\le\delta/\tau$。而对准确数据，保留坐标没有偏差。被丢掉的解坐标是 $\sigma_j^{2\nu}\langle w,v_j\rangle$，且 $\sigma_j<\tau$；它们的平方和至多为 $\tau^{4\nu}R^2$。两界相加得结论；实际上两部分正交，也可平方相加。代入所给的阈值即得速率。

截断和软缩小的区别就在强响应方向上：一旦保留，硬截断不再动该方向的真信号；Tikhonov 即使在一个固定的大奇异值上也仍有一份 $O(\alpha)$ 的偏差。

## 7.4 什么时候这个幂次不能再快

对任何重建规则 $\mathcal R:Y\to X$，不要求它线性，定义确定噪声下的最大误差
$$
\mathfrak E_\delta(\mathcal R)
=\sup_{\substack{\|w\|\le R\\\|\eta\|\le\delta}}
\big\|\mathcal R(AS^\nu w+\eta)-S^\nu w\big\|.
$$
要证明单靠这些读数不能保证更快的速率，可找一对不同的真解，使允许的噪声都能把它们的读数变成同一份。

**定理 7.4（两点下界与谱间距）。** 对任意满足 $R\sigma_j^{2\nu+1}\le\delta$ 的正奇异值，任何重建规则都满足
$$
\mathfrak E_\delta(\mathcal R)\ge R\sigma_j^{2\nu}. \tag{7.4}
$$
若 $A$ 有无限秩，并且存在 $q\in(0,1)$ 使每一对相邻正奇异值满足 $\sigma_{j+1}\ge q\sigma_j$，则对所有 $0<\delta<R\sigma_1^{2\nu+1}$，
$$
\mathfrak E_\delta(\mathcal R)\ge q^{2\nu}R^{1/(2\nu+1)}\delta^{2\nu/(2\nu+1)}. \tag{7.5}
$$

**证明。** 取两个候选真解 $x_\pm=\pm R\sigma_j^{2\nu}v_j$，它们分别由 $w_\pm=\pm Rv_j$ 满足源条件。取扰动 $\eta_\pm=-Ax_\pm$，范数为 $R\sigma_j^{2\nu+1}\le\delta$，两次观测都为零。若 $z=\mathcal R(0)$，由三角不等式，
$$
2R\sigma_j^{2\nu}=\|x_+-x_-\|\le\|z-x_+\|+\|z-x_-\|.
$$
故至少一个误差不小于 $R\sigma_j^{2\nu}$，这给出式（7.4）。

再令 $s=(\delta/R)^{1/(2\nu+1)}$，并选第一个满足 $\sigma_j\le s$ 的下标。由于 $\sigma_j\downarrow0$，这样一个下标存在；又 $s<\sigma_1$，故 $j\ge2$，且 $\sigma_{j-1}>s$。间距条件给出 $\sigma_j\ge q\sigma_{j-1}>qs$。将这个奇异值用于式（7.4），即得式（7.5）。

因此，如果谱在每个小尺度上都能找到一个同量级的奇异值，谱截断的上界和任何规则的下界有相同的幂次。要是相邻奇异值之间出现越来越大的比例缺口，不能直接套用对**所有**噪声水平一致的下界；练习 7.5 展示了这种差别。式（7.4）仍然对每个满足条件的实际奇异值成立。

**例题 7.5（给出一次可核查的误差预算）。** 设 $\sigma_j=1/j$，$R=1$、$\nu=1$、$\delta=10^{-6}$。计算式（7.3）的上界与谱截断保留的项数，再给出一个不依赖算法的误差下界。

**解。** Tikhonov 取 $\alpha=\delta^{2/3}=10^{-4}$，上界为 $(1+\tfrac12)10^{-4}=1.5\times10^{-4}$。硬截断取 $\tau=\delta^{1/3}=10^{-2}$，因为在阈值处保留，所以恰好留下 $j=1,\ldots,100$。命题 7.3 给出误差至多 $2\times10^{-4}$。另一方面，$\sigma_{100}=10^{-2}$，对应的 $R\sigma_{100}^{2\nu+1}$ 恰为 $10^{-6}$；用式（7.4），任何规则在整个源条件类上的最大误差都至少为 $10^{-4}$。这些数字是对一类信号和允许噪声的统一保证，并非说每条记录都会达到上界。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　证明紧算子情形下 $\operatorname{ran}((A^*A)^{1/2})=\operatorname{ran}A^*$，并证明对每个 $z\in Y$，可以找到 $\|w\|\le\|z\|$ 的 $w$，使 $A^*z=(A^*A)^{1/2}w$。若 $x^\dagger=A^*z$、$z\ne0$ 且 $\delta>0$，怎样取 $\alpha$ 可保证 $\|R_\alpha y^\delta-x^\dagger\|\le\sqrt{\delta\|z\|}$？

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　设 $x^\dagger=S w$。用第六章的结果证明
$$
\frac{x^\dagger-R_\alpha A x^\dagger}{\alpha}
\longrightarrow P_{(\ker A)^\perp}w\qquad(\alpha\downarrow0)
$$
在 $X$ 范数下成立。若 $x^\dagger\ne0$，这对减小准确数据的 Tikhonov 偏差说明什么？

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　设 $\sigma_j=2^{-j}$、$\nu=1/2$，且固定 $R>0$。当 $\delta=R\,4^{-m}$、$m\ge1$ 为整数时，证明式（7.4）的下界与某个 Tikhonov 参数的最坏误差上界完全相等。给出参数和这个精确的最小最大误差。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　对固定阈值 $\tau>0$，记 $s_-$ 为所有被丢弃的正奇异值的最大值，无此方向时取 $s_-=0$。若至少有一个保留方向，记 $s_+$ 为保留奇异值中的最小值。证明
$$
\mathfrak E_\delta(C_\tau)^2=R^2s_-^{4\nu}+\delta^2/s_+^2,
$$
没有保留方向时省略第二项。说明为什么两个项的最坏情形可以同时取到。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　取 $\sigma_j=2^{-2^j}$、$j\ge1$，固定 $R,\nu>0$。令 $s_j=\sqrt{\sigma_j\sigma_{j+1}}$、$\delta_j=R\,s_j^{2\nu+1}$。选择一个恰保留前 $j$ 个方向的谱截断，证明沿这些噪声水平，其最大误差是 $o(R^{1/(2\nu+1)}\delta_j^{2\nu/(2\nu+1)})$。这说明定理 7.4 中哪一个条件不能直接去掉？

</div>
