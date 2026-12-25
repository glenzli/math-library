# 第三十八章　当谱衰减非常快，小球概率为什么改成对数的幂

高斯随机函数的协方差算子有时具有特别快速的特征值衰减。这时越来越细的坐标已经很弱，要求它们同时很小的代价和幂律谱大不相同。本章仍研究 Hilbert 范数的小球，但把协方差谱换成伸缩指数型，即对数特征值按某个正幂增长。我们计算在给定小球半径下有多少坐标真正贡献了概率代价，证明小球概率的对数不再是半径的负幂，而成为半径对数的正幂。最后比较它与有限维高斯向量的多项式小球律，避免把极快衰减的无穷谱误当成固定有限维模型。

## 38.1 对数谱的增长决定有效坐标数

继续采用第37章的 $G,X,\psi(t),\mu_t$ 和 $v_t$。设正特征值有渐近式
$$
-\log\lambda_j\sim b j^r,\qquad b>0,\quad r>0.
$$
它蕴含可和性。令 $\gamma=1+1/r>1$，记
$$
C=\frac{r}{2(r+1)b^{1/r}}.
$$

**引理 38.1（Laplace 对数首项）。** 在上述条件下，$t\to\infty$ 时
$$
\psi(t)\sim C(\log t)^\gamma,\qquad
t\mu_t=O((\log t)^{1/r}).
$$

**证明。** 先取精确的 $\lambda_j=e^{-bj^r}$。记 $L=\log(2t)$、$J=(L/b)^{1/r}$，从命题37.1得
$$
2\psi(t)=\sum_{j\ge1}\log(1+e^{L-bj^r}).
$$
对任意实数 $z$，设 $z_+=\max(z,0)$，有 $0\le \log(1+e^z)-z_+\le\log 2$。取固定 $B>1$ 满足 $B^r\ge2$，将和式在 $j\le BJ$ 与 $j>BJ$ 处分开：前半段改成正部和的绝对误差至多 $BJ\log 2=O(J)$；后半段的正部为零，且每个对数项不超过 $e^{L-bj^r}\le e^{-(L/2)(j/J)^r}$。当 $L\ge1$ 时，对这些尾项求和不超过
$$
\sum_{j\ge1}e^{-(j/J)^r/2}\le J\int_0^\infty e^{-z^r/2}\,dz=O(J),
$$
用到了单调函数的 Riemann 和上界。这两个误差都是 $o(LJ)$。所以
$$
\frac{2\psi(t)}{LJ}-
 \frac1J\sum_{j\ge1}(1-(j/J)^r)_+\longrightarrow0.
$$
后者的 Riemann 和仅在 $j\le J$ 时非零，极限为 $\int_0^1(1-z^r)\,dz=r/(r+1)$。由 $L\sim\log t$ 得第一式的常数。

同样在 $j\le BJ$ 的部分，对 $2t\mu_t$ 的每个项 $a_j=2t\lambda_j/(1+2t\lambda_j)$ 用一控制；尾部用 $a_j\le e^{L-bj^r}$ 控制。故 $2t\mu_t=O(J)$。

对渐近谱，每个 $\eta\in(0,1)$ 下的充分大 $j$ 均满足
$$
e^{-(1+\eta)bj^r}\le\lambda_j\le e^{-(1-\eta)bj^r}.
$$
两类因子均可按 $\lambda_j$ 单调夹逼；有限个前导特征值在 $2\psi(t)$ 中至多贡献 $O(\log t)=o((\log t)^\gamma)$，在 $2t\mu_t$ 中至多为常数。由精确谱的结果夹逼并令 $\eta\downarrow0$ 得一般式。证毕。

这里的有效坐标尺度是 $J$，即 $(\log(2t)/b)^{1/r}$。它不是固定的，但相较于幂律谱中的 $t^{1/b}$ 增加得慢许多。

## 38.2 不用精确中心倾斜也能确定小球首项

**定理 38.2（伸缩指数谱的对数小球渐近式）。** 在上述假设下，
$$
-\log\mathbb P(\|G\|_H\le\varepsilon)
\sim C\,[2\log(1/\varepsilon)]^{1+1/r}.
$$

**证明。** 对平方半径 $x=\varepsilon^2\downarrow0$ 先记 $s=\log(1/x)$。由 Chernoff 不等式，取 $t=1/x$，得到
$$
-\log\mathbb P(X\le x)\ge\psi(1/x)-1
\sim C s^\gamma
$$
（最后的等价式是关于右端函数的）。为反推上界，可以让倾斜后的均值远小于目标值，而不必像幂律谱那样非常精确地靠近 $x$。选取 $t=x^{-1}s^{1+1/r}$，则 $\log t=s+(1+1/r)\log s\sim s$。由引理38.1，
$$
\frac{\mu_t}{x}
= O\left(\frac{(\log t)^{1/r}}{s^{1+1/r}}\right)=O(1/s)\to0.
$$
Markov 不等式给 $\mathbb P_t(X\le x)\to1$。在恢复原律的密度中，$e^{tX-\psi(t)}\ge e^{-\psi(t)}$，因此
$$
\mathbb P(X\le x)\ge e^{-\psi(t)}\mathbb P_t(X\le x).
$$
右边的负对数为 $\psi(t)-\log\mathbb P_t(X\le x)\sim C s^\gamma$。结合上下界得到 $-\log\mathbb P(X\le x)\sim C s^\gamma$，再用 $x=\varepsilon^2$ 即得结论。证毕。

在普通指数型 $\lambda_j\asymp e^{-bj}$（即比例有固定正上下界）时，$r=1$，所以
$$
-\log\mathbb P(\|G\|_H\le\varepsilon)
\sim\frac1b[\log(1/\varepsilon)]^2.
$$
若 $\lambda_j\asymp e^{-bj^2}$，则 $r=2$，出现 $\tfrac32$ 次对数幂。这两个结论描述的是给定高斯模型的小球概率；并不意味着所有光滑随机函数都具有如此谱尾，应在相应 Hilbert 范数下先分析协方差谱。一般的光滑高斯场及张量谱有进一步的谱计数与小球理论，可参看 [Karol' 与 Nazarov 的原始研究](https://arxiv.org/abs/1009.4412)。

## 38.3 有限秩和无穷秩永远不能直接混用

**命题 38.3（有限维小球标尺）。** 若恰有 $d\ge1$ 个正特征值 $\lambda_1,\ldots,\lambda_d$，则
$$
\mathbb P(\|G\|_H\le\varepsilon)
\sim\frac{2^{-d/2}}{\Gamma(d/2+1)\prod_{j=1}^d\sqrt{\lambda_j}}\,
       \varepsilon^d.
$$

**证明。** 把 $G$ 投到其支撑的 $d$ 维正交坐标，概率是连续且在原点正的高斯密度在半径 $\varepsilon$ 欧氏球上的积分。由密度在缩小球内一致趋于原点值，概率渐近于该值 $(2\pi)^{-d/2}\prod_{j=1}^d\lambda_j^{-1/2}$ 乘单位球体积 $\pi^{d/2}/\Gamma(d/2+1)$ 和体积尺度 $\varepsilon^d$。相乘即得结论。

对比定理38.2：有限秩下负对数概率是 $d\log(1/\varepsilon)+O(1)$；任意固定有限 $r>0$ 的伸缩指数无穷谱下，负对数概率与 $\log(1/\varepsilon)$ 之比趋于无穷。实际上对任意有无穷多个正特征值的 Hilbert 高斯变量，不用假设谱尾规律也能证明这一比值趋无穷：对每个固定 $d$，其前 $d$ 个坐标的范数不可能超过整个向量的范数，所以小球概率不超过有限秩投影的小球概率。应用命题38.3，得到该比值的下极限至少为 $d$；让 $d$ 任意增大即得该命题。

截断到前 $d$ 项在均方意义下随着 $d\to\infty$ 收敛于原高斯变量，却不能在固定 $d$ 下用它的有限维小球渐近式代替原无穷维概率。如果需要观测很小的半径，截断维数必须与半径的变化相协调。这里没有给出所有谱的统一有限维截断精度，只给出了各自的概率标尺和次序问题。

## 习题

<div data-mb-exercise="ch38-ex01">

若 $\lambda_j=a^j$，$0<a<1$，求对数小球的首项。取 $a=e^{-2}$ 时，再用平方半径 $x$ 写出 $-\log\mathbb P(X\le x)$ 的首项。

</div>

<div data-mb-exercise="ch38-ex02">

若 $\lambda_j\sim 4e^{-3j^2}$，求 $\psi(t)$ 以及 $-\log\mathbb P(\|G\|_H\le\varepsilon)$ 的对数幂率首项，解释为何前导常数四不进入首要系数。

</div>

<div data-mb-exercise="ch38-ex03">

伸缩指数谱条件下，设 $x\downarrow0$、$s=\log(1/x)$。对固定 $k>1/r$，验证倾斜参数 $t=x^{-1}s^k$ 同样满足 $\mu_t/x\to0$ 及 $\psi(t)/s^\gamma\to C$，故足以替代定理38.2所用的参数。

</div>

<div data-mb-exercise="ch38-ex04">

求 $G=(Z_1,2Z_2)$ 的有限维小球概率首项，并求 $\lim_{\varepsilon\downarrow0}[-\log\mathbb P(\|G\|\le\varepsilon)]/\log(1/\varepsilon)$。

</div>

<div data-mb-exercise="ch38-ex05">

对任意无穷秩高斯级数和任一固定 $k>0$，证明 $\mathbb P(\|G\|_H\le\varepsilon)=o(\varepsilon^k)$。为什么这不与截断级数在均方意义下收敛相矛盾？

</div>
