# 习题解答

## 第一章　哪些频率决定周期方程能否求解

<div data-mb-solution="periodic-integral-01-01-answer" data-mb-for="periodic-integral-01-01">

**1.1** 常核 $k=2$ 给出的反馈为 $2\int u\,d\mu$。对等式取平均得 $\int u\,d\mu=1+2\int u\,d\mu$，故平均值为 $-1$。代回得到 $u(t)=\cos t-1$，且平均值和函数值都由方程唯一确定。若 $k=1$，平均方程要求 $\int f\,d\mu=0$。所以 $f=1+\cos t$ 时无解，而 $f=\cos t$ 时任何 $u(t)=\cos t+c$（$c\in\mathbb R$）都满足方程。因为反馈总是常数，这些是所有实解。

</div>

<div data-mb-solution="periodic-integral-01-02-answer" data-mb-for="periodic-integral-01-02">

**1.2** $k(t)=e^{2it}+e^{-2it}$，故 $\widehat k(\pm2)=1$，其余系数为零。给定右端在 $\pm2$ 处的系数各为 $1/2$，违反定理 1.1 的相容条件。去掉 $\cos(2t)$ 后，右端变为 $\sin t$，卷积在它的频率上为零，因此 $u_\perp=\sin t$。加上实共振模态，得到

$$
u(t)=\sin t+A\cos(2t)+B\sin(2t),\qquad A,B\in\mathbb R .
$$

</div>

<div data-mb-solution="periodic-integral-01-03-answer" data-mb-for="periodic-integral-01-03">

**1.3** 有 $\widehat k(0)=1$。若对某个 $n\ne0$ 有 $|\widehat k(n)|=1$，令 $\alpha=\widehat k(n)$。由 $|\alpha|=1$，展开平方可得

$$
\int_{\mathbb T}k(t)|e^{-int}-\alpha|^2\,d\mu(t)
= 2-2\operatorname{Re}(\overline\alpha\,\widehat k(n))=0 .
$$

$k$ 连续非负且积分为一，故存在非空开区间使 $k>0$。上式的连续非负被积函数若在某点严格为正，就会在附近有正积分，因而 $e^{-int}=\alpha$ 在此开区间成立。这与 $n\ne0$ 矛盾。故每个非零频率都有 $|\widehat k(n)|<1$。按定理 1.1，恰当 $\int f\,d\mu=0$ 时有解，限定 $\int u\,d\mu=0$ 后解唯一。

</div>

<div data-mb-solution="periodic-integral-01-04-answer" data-mb-for="periodic-integral-01-04">

**1.4** 令 $w=u_\perp-v$，它在共振频率的系数为零，并且 $(I-K)w=r$。对每个非共振 $n$ 有 $|\widehat w(n)|\le\delta^{-1}|\widehat r(n)|$。平方求和再用 Parseval 即得 $\|w\|_2\le\delta^{-1}\|r\|_2$。若 $v=u_N$，则 $\widehat r(n)=0$ 对 $|n|\le N$ 成立，因为保留的系数精确满足方程。对 $|n|>N$，$\widehat v(n)=0$，故 $\widehat r(n)=\widehat f(n)$。这也覆盖共振频率，因为假设给出了 $\widehat f$ 在它们处为零。

</div>

<div data-mb-solution="periodic-integral-01-05-answer" data-mb-for="periodic-integral-01-05">

**1.5** 当 $0<\varepsilon<1$，两个频率 $\pm1$ 上的乘子为 $1-\varepsilon$，其余全为零，所以没有共振。$\cos t$ 的两个非零系数都须除以 $\varepsilon$，因此 $u_\varepsilon=\varepsilon^{-1}\cos t$。由 $\int|\cos t|^2\,d\mu(t)=1/2$，其范数为 $1/(\sqrt2\,\varepsilon)$。当 $\varepsilon=0$，频率 $\pm1$ 都要求右端系数为零，但给出的系数为 $1/2$，所以极限方程无解。

</div>

## 第二章　周期非线性反馈何时给出多条解

<div data-mb-solution="periodic-integral-02-01-answer" data-mb-for="periodic-integral-02-01">

**2.1** $1+\cos t$ 非负且平均为一，所以 $\|k\|_1=1$。$\phi(z)=z$ 的 Lipschitz 常数为一，得 $q=1/3$。有效核 $\lambda k$ 在频率 $0$ 处的系数为 $1/3$，在 $\pm1$ 处为 $1/6$，其余为零。右端的常项系数乘以 $1/(1-1/3)=3/2$，余弦项乘以 $1/(1-1/6)=6/5$，故唯一解为 $u(t)=3/2+(6/5)\cos t$。

</div>

<div data-mb-solution="periodic-integral-02-02-answer" data-mb-for="periodic-integral-02-02">

**2.2** $\|k\|_1=1$，$\tanh$ 的 Lipschitz 常数为一，因此 $q=1/4$。由 $u_1=1+(1/4)\tanh(0)=1$ 得 $\|u_1-u_0\|_\infty=1$。定理 2.1 给 $\|u_3-u_*\|_\infty\le(1/4)^3/(1-1/4)=1/48$。第一步结果的残差为常值 $\tanh(1)/4$，故 $\|u_1-u_*\|_\infty\le\frac{\tanh(1)}{3}$。

</div>

<div data-mb-solution="periodic-integral-02-03-answer" data-mb-for="periodic-integral-02-03">

**2.3** 常值初始数据的迭代仍为常值，数值满足 $c_{n+1}=\tanh c_n$。从 $c_0>0$ 出发，每次都有 $0<\tanh c_n<c_n$，所以 $c_n$ 递减，存在非负极限 $c$。连续性给 $c=\tanh c$，命题 2.2 说明此式只有零根。另一方面，$\lambda=1$、$\|k\|_1=1$ 且 $\tanh$ 在零点的导数等于一，故最小全局 Lipschitz 常数也是一，定理 2.1 的 $q<1$ 不成立。这里利用的是严格的标量单调关系。

</div>

<div data-mb-solution="periodic-integral-02-04-answer" data-mb-for="periodic-integral-02-04">

**2.4** $f(t+\pi)=-f(t)$，所以 $\tanh f$ 也在半周期平移时反号，平均为零。式 (2.2) 对 $c=0$ 成立，故 $u=f$ 是解。又 $\cosh|f(t)|\le\cosh(\log2)=5/4$，所以 $F'(0)\ge32/25>1$。由命题 2.3 存在另两个根 $c_+>0$ 和 $-c_+$，对应解为 $f+c_+$ 与 $f-c_+$。$f$ 本身平均为零，故所求平均值就是 $\pm c_+$。由 $|\tanh z|<1$ 及根的等式，有 $0<c_+<2$，负平均值落在 $(-2,0)$。

</div>

<div data-mb-solution="periodic-integral-02-05-answer" data-mb-for="periodic-integral-02-05">

**2.5** 写 $F(c)=\lambda\tanh c$。正根 $c_*$ 位于命题 2.2 中 $F(c)-c$ 的严格下降段，其导数在那里严格小于零，所以 $0\le F'(c_*)<1$。取一个以 $c_*$ 为中心的闭区间，使其中 $|F'(c)|\le q_0<1$。由均值定理与 $F(c_*)=c_*$，区间在 $F$ 下保持，且 $|F(c)-c_*|\le q_0|c-c_*|$。迭代误差因而趋于零。在原点则有 $F'(0)=\lambda>1$，可取一个原点邻域使 $F'(c)>1$。从其中任意非零 $c$ 出发，均值定理给 $|F(c)|>|c|$，故第一步离零更远。

</div>
