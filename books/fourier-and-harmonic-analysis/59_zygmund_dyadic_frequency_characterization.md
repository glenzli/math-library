# 第五十九章　Zygmund 类的二进频带刻画

上一章只用实际平移差分就刻画了一类临界连续函数。但是如果从频率去观察同样的正则性，需要知道究竟应该将一个频带的范数乘以什么尺度，才能与原来的二阶差分条件等价。这里的关键是使用偶对称、零平均的光滑频带核，使其卷积自动变成二阶差分的平均，然后反向利用低频块二阶导数的上界及高频块的幅度上界。这个证明展示了普通 Hölder 条件在一阶位置为何自然由 Zygmund 条件补齐。

## 59.1 光滑截断与核的第一矩

选实偶的 $\chi\in C_c^\infty(\mathbb R)$，满足 $\chi(\xi)=1$ 当 $|\xi|\le1$，$\chi(\xi)=0$ 当 $|\xi|\ge2$。定义 $\psi(\xi)=\chi(\xi)-\chi(2\xi)$。它是实偶光滑函数，支撑于 $1/2\le|\xi|\le2$。对连续周期函数 $f$，定义三角多项式频带块

$$
P_0 f(x)=\sum_{n\in\mathbb Z}\chi(n)\widehat f(n)e^{inx},
\qquad
P_j f(x)=\sum_{n\in\mathbb Z}\psi(2^{-j}n)\widehat f(n)e^{inx}\quad(j\ge1).
$$

取 $K_j(t)=\sum_n\psi(2^{-j}n)e^{int}$，则 $P_j f$ 是 $f$ 与 $K_j$ 的圆周卷积（测度 $dt/(2\pi)$）。为估计核，令

$$
k(s)=\frac1{2\pi}\int_{\mathbb R}\psi(\xi)e^{is\xi}\,d\xi.
$$

由反复分部积分，$k$ 快速衰减，尤其 $\int(1+|s|)|k(s)|\,ds<\infty$。周期化给

$$
K_j(t)=2\pi\,2^j\sum_{\ell\in\mathbb Z} k(2^j(t+2\pi\ell)).
$$

因为右端级数一致收敛，计算其第 $n$ 个 Fourier 系数并用实线 Fourier 反演可得 $\psi(2^{-j}n)$，与左端相同，故等式成立。这与前面 Poisson 求和的机制一致。

对 $-\pi\le t\le\pi$、任何整数 $\ell$，有 $|t|\le|t+2\pi\ell|$。所以把各周期区间重新接起来，

$$
\int_{-\pi}^{\pi}|K_j(t)|\frac{dt}{2\pi}\le\int_{\mathbb R}|k(s)|\,ds,\qquad
\int_{-\pi}^{\pi}|t||K_j(t)|\frac{dt}{2\pi}\le2^{-j}\int_{\mathbb R}|s||k(s)|\,ds.
$$

第一式还可用同样方式对低频块（以 $\chi$ 代替 $\psi$）建立一致的核范数界。

## 59.2 正向：二阶差分控制频带幅度

因为 $\psi(0)=0$，核 $K_j$ 的圆周平均为零；由于 $\psi$ 偶，$K_j$ 也是偶函数。故

$$
P_j f(x)=\frac12\int_{-\pi}^{\pi}K_j(t)
\bigl(f(x+t)+f(x-t)-2f(x)\bigr)\frac{dt}{2\pi}.
$$

当 $A=[f]_{\Lambda_1}<\infty$ 时，利用第一矩估计直接得

$$
\|P_j f\|_\infty
\le \frac A2\,2^{-j}\int_{\mathbb R}|s||k(s)|\,ds.
$$

所以 $B=\sup_{j\ge1}2^j\|P_j f\|_\infty$ 有限，并被常数倍 $A$ 控制。这一步依赖核的零平均和偶性，后者让原本的一阶差分变成二阶差分；若只利用普通 Lipschitz 连续模，得到的界可能带额外的尺度因子。

## 59.3 反向：低频用导数，高频用幅度

现在假设 $B<\infty$，仍以连续周期函数 $f$ 为对象。则 $\sum_{j\ge1}P_j f$ 在一致范数中绝对收敛。由截断定义望远镜求和，

$$
\widehat{P_0 f+\cdots+P_J f}(n)=\chi(2^{-J}n)\widehat f(n).
$$

对每个 $n$，乘子最终等于一。取一致极限，其 Fourier 系数与 $f$ 相同；由 Fejér 和的一致逼近（连续函数的 Fourier 唯一性），有 $f=\sum_{j\ge0}P_j f$。

对频率不超过 $2^{j+1}$ 的三角多项式 $g$，需要一个常数不依赖 $j$ 的估计

$$
\|g''\|_\infty\le C2^{2j}\|g\|_\infty.
$$

取 $\theta\in C_c^\infty(\mathbb R)$ 等于一于 $[-2,2]$，由乘子 $-n^2\theta(2^{-j}n)$ 作用于 $g$ 恰得 $g''$。该乘子为 $2^{2j}$ 乘以 $\zeta(2^{-j}n)$，其中 $\zeta(\xi)=-\xi^2\theta(\xi)$。59.1 的核范数估计同样适用于 $\zeta$，所以此不等式成立，对 $j=0$ 也成立。由对中心二阶差分使用两次积分基本定理，

$$
\|D_h^2g\|_\infty\le\min\{4\|g\|_\infty,\ |h|^2\|g''\|_\infty\}.
$$

因此对 $P_j f$，$j\ge1$，可得 $B\min\{4\cdot2^{-j},C|h|^2 2^j\}$ 的差分上界。

当 $0<|h|\le1/2$，取 $J$ 为满足 $2^J|h|\le1$ 的最大整数。对 $1\le j\le J$ 用第二项，其和不超过 $2CB|h|$；对 $j>J$ 用第一项，其和不超过 $8B|h|$。低频块 $P_0 f$ 的贡献不超过 $C_0 |h|^2\|f\|_\infty$，用的是低频核范数和上面的导数估计。当 $1/2<|h|\le\pi$，直接利用 $\|D_h^2 f\|_\infty\le4\|f\|_\infty\le8|h|\|f\|_\infty$。综上得

$$
[f]_{\Lambda_1}\le C_1(\|f\|_\infty+B).
$$

结合 59.2，证明了与选择的光滑截断有关的常数下的范数等价：

$$
\|f\|_\infty+[f]_{\Lambda_1}
\asymp\|f\|_\infty+\sup_{j\ge1}2^j\|P_j f\|_\infty.
$$

这是 Zygmund 类的频带整体刻画，常记为非齐次 Besov 空间 $B_{\infty,\infty}^1$。这里的等价是双边常数控制，不是两个数值完全相等。

## 59.4 间隙级数怎样落在频带刻画里

对上一章的 $f(x)=\sum_{k\ge0}2^{-k}\sin(2^k x)$，因为 $\psi(1)=1$、$\psi(1/2)=\psi(2)=0$ 且窗函数支撑于 $[1/2,2]$ 的绝对值区间，对 $j\ge1$ 有

$$
P_j f(x)=2^{-j}\sin(2^j x),\qquad P_0 f(x)=\sin x.
$$

所以 $B=\sup_{j\ge1}2^j\|P_j f\|_\infty=1$，从频带角度再次说明它在 Zygmund 类中。若希望推出 Lipschitz 性，可以加强成 $\sum_{j\ge1}2^j\|P_j f\|_\infty<\infty$：由使用光滑截断的一阶导数估计，$\sum_j(P_j f)'$ 一致收敛，再用基本定理得 $f$ 连续可微，当然 Lipschitz。上一章的例子中各权重项恒为一，和发散，所以这个更强的充分条件并不成立。

## 59.5 习题

<div data-mb-exercise="ch59-ex01">

计算 59.1 的周期化核的第 $n$ 个 Fourier 系数，明确规范因子 $2\pi$ 和 $2^j$ 的来源，并验证第一矩上界。

</div>

<div data-mb-exercise="ch59-ex02">

从偶性和零平均精确推导 59.2 的卷积二阶差分公式。写出 $B$ 关于 $[f]_{\Lambda_1}$ 的一个明确常数界。

</div>

<div data-mb-exercise="ch59-ex03">

对二次可微的周期函数 $g$，由实积分证明 $\|D_h^2 g\|_\infty\le |h|^2\|g''\|_\infty$，再与幅度上界组合得到低频和高频估计。

</div>

<div data-mb-exercise="ch59-ex04">

证明若 $B=\sup_{j\ge1}2^j\|P_j f\|_\infty<\infty$，则这些块一致重建 $f$；独立计算 59.3 在固定步长下的两个几何和。

</div>

<div data-mb-exercise="ch59-ex05">

核对 59.4 的间隙级数的精确频带块。再考察 $f_\alpha(x)=\sum_{k\ge0}2^{-(1+\alpha)k}\sin(2^k x)$（$\alpha>0$），计算其频带幅度的加权总和，证明它连续可微。

</div>

[本章习题解答](SOLUTIONS.md#第五十九章)
