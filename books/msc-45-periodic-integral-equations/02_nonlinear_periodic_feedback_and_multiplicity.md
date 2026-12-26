# 第二章　周期非线性反馈何时给出多条解

若一次反馈先把每个瞬时读数压到有限范围内，再对整段波形取加权平均，输出仍然是周期函数。只要这两次处理合在一起会缩小任意两个输入之间的差，逐次代入就能逼近同一条解。当平均反馈足够强时，常值偏移本身也可能自洽。同一条有起伏的周期输入，便可能在不同的整体水平上得到几条解。

## 2.1 小反馈下的逐次代入

沿用[第一章](01_fourier_modes_and_periodic_compatibility.md)的圆周与归一化测度。本章考虑实数值函数，设 $k\in L^1(\mathbb T;\mathbb R)$，$f\in X=C(\mathbb T;\mathbb R)$，$\lambda\in\mathbb R$。令 $\phi:\mathbb R\to\mathbb R$ 为全局 Lipschitz 函数，常数记为 $L$，研究

$$
u(t)=f(t)+\lambda\int_{\mathbb T} k(s)\phi(u(t-s))\,d\mu(s). \tag{2.1}
$$

在 $X$ 上用上确界范数，连续函数的一致极限仍连续，因而 $X$ 完备。令 $\mathcal T_f u=f+\lambda K(\phi\circ u)$，其中 $K$ 是第一章的卷积。$\phi\circ u$ 连续且在圆周上一致连续，因此改变 $t$ 时它在积分中一致小幅变化，误差至多乘 $\|k\|_1$，从而 $\mathcal T_f u\in X$。

**定理 2.1（小反馈的唯一解和误差）。** 设 $q=|\lambda|L\|k\|_1<1$。则 (2.1) 存在唯一连续周期解 $u_*$。从任何 $u_0\in X$ 开始令 $u_{n+1}=\mathcal T_f u_n$，对 $n\ge0$ 有

$$
\|u_n-u_*\|_\infty
\le\frac{q^n}{1-q}\|u_1-u_0\|_\infty .
$$

对任意候选 $v\in X$，另有

$$
\|v-u_*\|_\infty\le\frac{\|\mathcal T_f v-v\|_\infty}{1-q}.
$$

若只更改右端，从 $f$ 到 $\widetilde f$，两解的距离至多为 $\|f-\widetilde f\|_\infty/(1-q)$。

**证明。** 由 $\phi$ 的 Lipschitz 性和绝对值积分，有 $\|\mathcal T_f u-\mathcal T_f v\|_\infty\le q\|u-v\|_\infty$。反复应用，得 $\|u_{n+1}-u_n\|_\infty\le q^n\|u_1-u_0\|_\infty$。这里 $n=0$ 的因子为一，即使 $q=0$ 也是如此。对后续差值求几何级数和，序列 Cauchy，故有连续极限 $u_*$。$\mathcal T_f$ 连续，令迭代等式取极限，得到不动点。若有两个不动点，它们的距离至多为该距离的 $q$ 倍，所以相等。差值级数的尾和给出第一条误差界。

对任意 $v$，由 $\mathcal T_f u_*=u_*$，有 $\|v-u_*\|_\infty\le\|v-\mathcal T_f v\|_\infty+q\|v-u_*\|_\infty$，移项得到残差界。比较更换右端后的两个不动点时，多出的项是 $f-\widetilde f$。同样移项即得最后的估计。$\square$

## 2.2 常核怎样把整条曲线化成一个偏移量

取常核 $k(t)=1$、$\lambda\ge0$ 和 $\phi(z)=\tanh z$。由于圆周的平移不变性，$K(\phi\circ u)$ 是常数。于是每个解必须为 $u=f+c$，其中 $c$ 是一个实际待求的实数，并且

$$
c=F(c),\qquad F(c)=\lambda\int_{\mathbb T}\tanh(f(t)+c)\,d\mu(t). \tag{2.2}
$$

反过来任一满足 (2.2) 的 $c$ 都给出一条解。$F$ 连续，因 $\tanh$ 的导数不超过一，有 $|F(c)-F(d)|\le\lambda|c-d|$。当 $\lambda>0$，还因 $|\tanh z|<1$ 有 $F(-\lambda)>-\lambda$、$F(\lambda)<\lambda$。中间值定理给出至少一个根，所有根都落在 $(-\lambda,\lambda)$ 内。若 $\lambda=0$，则 $c=0$。

**命题 2.2（零输入时的精确阈值）。** 当 $f=0$，若 $0\le\lambda\le1$，则唯一解为 $u=0$。若 $\lambda>1$，则恰有三个解，分别为三个常值 $0,c_*,-c_*$，其中 $c_*>0$。

**证明。** 此时 $F(c)=\lambda\tanh c$，所以只需求 $F(c)-c$ 的零点。对 $c>0$，因 $\tanh0=0$ 且在正半轴 $(\tanh c)'<1$，有 $\tanh c<c$。这排除了 $\lambda\le1$ 的正根，由奇性也排除负根。若 $\lambda>1$，令 $H(c)=\lambda\tanh c-c$。其导数 $\lambda/\cosh^2c-1$ 在正半轴严格递减，从 $\lambda-1>0$ 降到 $-1$。因此 $H$ 先严格上升、再严格下降。$H(0)=0$ 且 $H(\lambda)<0$，故下降段有且仅有一个正根 $c_*$。由奇性恰有一个负根，此外还有零根。$\square$

## 2.3 有起伏的输入仍可产生多个整体水平

**命题 2.3（半周期反号数据的多解）。** 在式 (2.2) 中，若 $f(t+\pi)=-f(t)$ 且

$$
\lambda\int_{\mathbb T}\frac{1}{\cosh^2 f(t)}\,d\mu(t)>1,
$$

则存在至少三条连续周期解，任取其中两条，其差为非零常数。

**证明。** 在 $F(-c)$ 中令 $t\mapsto t+\pi$，再用 $\tanh$ 的奇性，得 $F(-c)=-F(c)$。因而 $c=0$ 总是根。对常数 $c$ 的差商可直接在积分内取极限，差商绝对值同由 $\tanh$ 的 Lipschitz 常数一控制，故

$$
F'(0)=\lambda\int_{\mathbb T}\frac{1}{\cosh^2 f(t)}\,d\mu(t).
$$

由 $F'(0)>1$，$F(c)-c$ 对充分小的正 $c$ 严格为正。条件也保证 $\lambda>0$，而 $F(\lambda)-\lambda<0$。中间值定理得到某个正根 $c_0$，奇性给出负根 $-c_0$。这三种偏移量不同，所以 $f,f+c_0,f-c_0$ 是三条不同的解。$\square$

例如 $\lambda=2$，$f(t)=a\cos t$，其中 $0<|a|\le\log 2$。由于 $\cosh(\log 2)=5/4$，式中的导数至少为 $2/(5/4)^2=32/25>1$。所以即使输入与解都随时间真实变化，这个反馈方程仍至少有三种不同的平均水平。

## 习题

<div data-mb-exercise="periodic-integral-02-01">

**2.1** 取 $k(t)=1+\cos t$、$\lambda=1/3$、$\phi(z)=z$、$f(t)=1+\cos t$。计算定理 2.1 的 $q$，并用第一章的频率公式求唯一解。

</div>

<div data-mb-exercise="periodic-integral-02-02">

**2.2** 取 $k=1$、$\lambda=1/4$、$\phi=\tanh$、$f=1$，从常函数 $u_0=0$ 开始迭代。给出第三次迭代的误差上界，并用残差界估计第一步结果的误差。

</div>

<div data-mb-exercise="periodic-integral-02-03">

**2.3** 在命题 2.2 中取 $\lambda=1$。从任意常值 $u_0>0$ 开始证明迭代仍趋于零，说明此处定理 2.1 的小反馈条件为何没有成立。

</div>

<div data-mb-exercise="periodic-integral-02-04">

**2.4** 取 $k=1$、$\lambda=2$、$\phi=\tanh$ 和 $f(t)=(\log 2)\sin t$。证明 $u=f$ 是解，且存在另外两条具有相反非零平均值的周期解。给出这些非零平均值的有界区间。

</div>

<div data-mb-exercise="periodic-integral-02-05">

**2.5** 对命题 2.2 中的 $\lambda>1$，证明标量迭代 $c_{n+1}=\lambda\tanh c_n$ 从足够接近 $c_*$ 的初值出发趋于 $c_*$，并证明每个充分小的非零初值第一步都会离零更远。

</div>
