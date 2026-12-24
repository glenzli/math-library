# 第五十六章　Hölder 正则性与 Fourier 系数的绝对可和性

连续性本身保证 Fejér 平均一致收敛，却不能直接保证原级数的所有 Fourier 系数绝对可和。如果函数具有定量的 Hölder 正则性，便可以利用平移时函数值变化很小这一事实，对一整段频率同时估计。得到的关键指数为二分之一：超过该阈值的正则性足以保证绝对可和，并给出频率尾和的量级。

## 56.1 平移差的能量记录一个频率窗口

设 $f$ 是 $2\pi$ 周期连续复值函数，采用 $\mu(dt)=dt/(2\pi)$ 及系数约定 $\widehat f(n)=\int_{\mathbb T}f(t)e^{-int}\,d\mu(t)$。记一致连续模量

$$
\omega_f(h)=\sup_{|\delta|\le h}\|f(\cdot+\delta)-f(\cdot)\|_\infty,\qquad h\ge0.
$$

由于平移的 Fourier 系数为 $e^{in\delta}\widehat f(n)$，由 [第三章](03_l2_parseval_and_projections.md) 的 Parseval 等式，

$$
\sum_{n\in\mathbb Z}|e^{in\delta}-1|^2|\widehat f(n)|^2
=\|f(\cdot+\delta)-f\|_2^2\le\omega_f(|\delta|)^2.
$$

这个估计同时约束全部频率，但为从中读取某一个频带，应选择适当的 $\delta$。令 $B_j=\{n\in\mathbb Z:2^j\le|n|<2^{j+1}\}$，$j\ge0$，取 $\delta_j=\pi/2^{j+1}$。当 $n\in B_j$ 时，$|n\delta_j|\in[\pi/2,\pi)$，故 $|e^{in\delta_j}-1|\ge\sqrt2$。因此得到

$$
\sum_{n\in B_j}|\widehat f(n)|^2\le\tfrac12\omega_f(\delta_j)^2.
$$

与逐个频率做估计相比，这里通过正交平方和保留了频率区块的整体能量。

## 56.2 从平方和到绝对和付出一个平方根频数

区块 $B_j$ 含 $2^{j+1}$ 个频率，故 Cauchy–Schwarz 给

$$
\sum_{n\in B_j}|\widehat f(n)|
\le\sqrt{2^{j+1}}\left(\sum_{n\in B_j}|\widehat f(n)|^2\right)^{1/2}
\le2^{j/2}\omega_f(\pi/2^{j+1}).
$$

如果 $f$ 是 Hölder-$\alpha$ 函数，即 $|f(t+h)-f(t)|\le L|h|^\alpha$ 对 $0<|h|\le\pi$ 成立，其中 $0<\alpha\le1$，则

$$
\sum_{n\in B_j}|\widehat f(n)|
\le L(\pi/2)^\alpha 2^{-j(\alpha-1/2)}.
$$

当 $\alpha>1/2$，这些上界级数可和。因此 $\sum_n|\widehat f(n)|<\infty$。绝对可和还保证 Fourier 级数在整条圆周绝对一致收敛，因为各项指数模长为一；其和的 Fourier 系数与 $f$ 一致，由 [第五章](05_fejer_sums_and_uniform_convergence.md) 的唯一性即知其和恰为 $f$。

进一步对 $J\ge0$，尾和满足

$$
\sum_{|n|\ge2^J}|\widehat f(n)|
\le\frac{L(\pi/2)^\alpha}{1-2^{-(\alpha-1/2)}}\,2^{-J(\alpha-1/2)}.
$$

故同样的上界也控制相应原 Fourier 部分和的一致误差。它不需要用 Fejér 平均改变系数。

## 56.3 在临界指数处需要更细的模量

实际上本证明只用了模量的二进累加，所以更一般的充分条件为

$$
\sum_{j=0}^\infty2^{j/2}\omega_f(\pi/2^{j+1})<\infty.
$$

若小 $h$ 时 $\omega_f(h)\le L h^{1/2}/(\log(e/h))^{1+\eta}$，其中 $\eta>0$，则充分靠后的项被常数乘 $j^{-1-\eta}$ 控制，仍保证绝对可和。这里对临界的 Hölder 幂次加一个对数改善，就可以恢复整个二进区块的可求和性。

若只知道 $\omega_f(h)\le Lh^{1/2}$，上述求和论证给每块有界而不能把无穷多块相加。下一章将构造一个临界 Hölder 函数，使每个二进区块的绝对系数和实际都等于同一个正常数，从而证明这种失效不是估计技巧的偶然损失。

## 56.4 与逐个系数估计的区别

如果只针对单个 $n\ne0$ 选择 $\delta=\pi/|n|$，则 $|e^{in\delta}-1|=2$。从平移差的 Fourier 系数读出

$$
|\widehat f(n)|\le\tfrac12\omega_f(\pi/|n|).
$$

这对 Hölder-$\alpha$ 只给单个系数 $O(|n|^{-\alpha})$，直接把它逐项相加要求 $\alpha>1$，在通常的 Hölder 范围内几乎没有帮助。区块平方和的证明利用了所有高频不能在每个频率上都同时达到这种单项上界。因此绝对可和性的二分之一阈值来自从正交能量到绝对和时付出的频数平方根，而不是某个单项衰减公式。

## 56.5 习题

<div data-mb-exercise="ch56-ex01">

从平移后的 Fourier 系数重新推导能量等式，并验证 $\delta_j=\pi/2^{j+1}$ 在整个正负频率区块 $B_j$ 上都给出同样的模长下界。

</div>

<div data-mb-exercise="ch56-ex02">

详细推导 Hölder-$3/4$ 函数的二进频率尾绝对和界，并写成一般截止频率 $N$ 的幂次误差界（常数不要求最优）。

</div>

<div data-mb-exercise="ch56-ex03">

若 $\omega_f(h)\le Lh^{1/2}(\log(e/h))^{-2}$ 当 $h$ 足够小时成立，证明其 Fourier 系数绝对可和，并给出大 $J$ 的二进尾和估计。

</div>

<div data-mb-exercise="ch56-ex04">

从单频率的平移差中得 $|\widehat f(n)|$ 的模量上界；说明为什么该上界一般不足以推出 Hölder-$3/4$ 函数的 Fourier 系数绝对可和。

</div>

<div data-mb-exercise="ch56-ex05">

若 $f$ 连续且 $\sum_n|\widehat f(n)|<\infty$，证明原 Fourier 级数一致收敛到 $f$，而不是仅证明收敛到某个未知函数。

</div>

[本章习题解答](SOLUTIONS.md#第五十六章)
