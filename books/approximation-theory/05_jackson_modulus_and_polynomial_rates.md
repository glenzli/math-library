# 第五章　Jackson 定理与逼近速度

用次数不超过 $n$ 的多项式逼近 $f(x)=|x|$，整条曲线离尖点能有多近？[第四章](04_stone_weierstrass_theorem.md)保证误差可以任意小，但没有说明把误差减半时大概要增加多少次数。[第一章的练习 1.3](01_bernstein_polynomials_and_uniform_approximation.md#mb-exercise-ch01-ex03)给过 Bernstein 多项式的一致误差界：对 Lipschitz 函数，保证的尺度是 $n^{-1/2}$。这是一种构造的保证，不是所有多项式都过不了的一道门槛。换一种局部平均，保证的尺度可以缩小到 $n^{-1}$。

本章先用连续模量出函数短距离内的最大变化，再用集中的非负权重作平均。一个有限和的四次幂会把权重集中在角度 $t=0$ 附近，并且保留有限的频率。最后用第三章的余弦表示把频率换回多项式次数。

## 5.1 用连续模描述误差

**定义 5.1（最佳误差与连续模）。** 设 $f\in C([-1,1],\mathbb R)$。对非负整数 $n$，记 $\mathcal P_n$ 为次数不超过 $n$ 的实多项式空间（包括零多项式），并记
$$
E_n(f)=\inf_{p\in\mathcal P_n}\|f-p\|_\infty,\qquad
\|h\|_\infty=\max_{x\in[-1,1]}|h(x)|.
$$
[第二章](02_best_polynomial_approximation.md)说明了这个下确界能够取到。对 $r\ge0$，记
$$
\omega_f(r)=\max_{\substack{x,y\in[-1,1]\\|x-y|\le r}} |f(x)-f(y)|.
$$
这个最大值取在非空紧集上。$\omega_f$ 随 $r$ 单调不减，$\omega_f(0)=0$，由一致连续性有 $\omega_f(r)\to0$（$r\downarrow0$）。若 $|f(x)-f(y)|\le L|x-y|$ 对全区间成立，则 $\omega_f(r)\le Lr$。

**引理 5.2（大跨度拆成短段）。** 给定 $\delta>0$、$r>0$，有
$$
\omega_f(r)\le \left\lceil\frac r\delta\right\rceil\,\omega_f(\delta)
              \le (1+r/\delta)\,\omega_f(\delta).
$$

**证明。** 对任意一对相距不超过 $r$ 的点，把连接它们的线段等分成 $\lceil r/\delta\rceil$ 段。每段长度不超过 $\delta$，且段端点仍在 $[-1,1]$ 中。对相邻端点逐段使用 $\omega_f(\delta)$ 并相加，再取最大，得到第一个不等式。第二个只是向上取整的上界。对 $r=0$，第二个不等式仍成立。证毕。

若某个平均大部分取自近处，少数权重来自较远处，不能直接把所有点都按短距离处理。引理 5.2 给了另一个办法：远处按距离加罚。如果权重下的平均距离也是 $\delta$ 的量级，整项误差仍能由 $\omega_f(\delta)$ 控制。

## 5.2 把权重集中到零点

用 $d\mu(t)=dt/(2\pi)$ 表示一整周期 $[-\pi,\pi]$ 上的归一化积分。对正整数 $m$，定义
$$
S_m(t)=\sum_{j=0}^{m-1}e^{ijt},\qquad
Z_m=\int_{-\pi}^{\pi}|S_m(t)|^4\,d\mu(t),\qquad
J_m(t)=\frac{|S_m(t)|^4}{Z_m}.
$$
$S_m(0)=m>0$，所以 $Z_m>0$。$J_m$ 是偶的、非负的、$2\pi$ 周期的实值函数，且积分为 $1$。这个正权重称为 **Jackson 核**。

**引理 5.3（次数、归一化与平均距离）。** $J_m$ 是频率至多 $2m-2$ 的三角多项式，并且
$$
Z_m=\frac{2m^3+m}{3},\qquad
\int_{-\pi}^{\pi}|t|J_m(t)\,d\mu(t)\le \frac{3\pi}{2m}.
$$

**证明。** 在 $S_m(t)\overline{S_m(t)}$ 中，同一个频率 $k$ 来自所有满足 $j-\ell=k$ 的指标对。因此
$$
|S_m(t)|^2=\sum_{k=-(m-1)}^{m-1}(m-|k|)e^{ikt}.
$$
平方后的频率最大是 $2m-2$。一整周期上，非零整数频率的平均为零，由 $e^{ikt}$ 的原函数可直接验证。故平方的平均只剩指标互为相反数的项，有
$$
Z_m=m^2+2\sum_{j=1}^{m-1}j^2
=\frac{2m^3+m}{3}\ge\frac23m^3.
$$

由有限和的三角不等式，$|S_m(t)|\le m$。对 $0<|t|\le\pi$，用等比和公式得
$$
|S_m(t)|=\left|\frac{\sin(mt/2)}{\sin(t/2)}\right|
\le \frac{\pi}{|t|}.
$$
最后一步用到 $\sin v\ge2v/\pi$（$0\le v\le\pi/2$），即正弦在此区间上位于端点连线之上。两条上界在 $|t|=\pi/m$ 相交。按此位置拆开积分，
$$
\begin{aligned}
\int_{-\pi}^{\pi}|t||S_m(t)|^4\,d\mu(t)
&\le \frac1\pi\left(
  \int_0^{\pi/m} t m^4\,dt+
  \int_{\pi/m}^{\pi} \pi^4 t^{-3}\,dt\right)\\
&=\frac{\pi}{2}(2m^2-1)\le\pi m^2.
\end{aligned}
$$
除以 $Z_m\ge 2m^3/3$ 就得到平均距离的上界。$m=1$ 时第二段积分为零，公式仍适用。证毕。

为什么要把平方再平方？若只取 $|S_m|^2$，由前面的系数可知归一化因子是 $m$，而同样的分段估计在远处要积分 $t^{-1}$，只给出平均距离上界 $\pi(1/2+\log m)/m$。取四次幂后积分的是 $t^{-3}$，这里的对数不再出现。这是在比较上述估计，并非声称用平方核作平均时，每个函数都一定产生带对数的误差。

## 5.3 从有限频率回到多项式

给定 $f\in C([-1,1],\mathbb R)$，令 $g(\theta)=f(\cos\theta)$。它是连续的偶函数，且以 $2\pi$ 为周期。对 $g$ 作平均，定义
$$
Q_m(\theta)=\int_{-\pi}^{\pi} g(\theta-t)J_m(t)\,d\mu(t).
$$
换元 $s=\theta-t$，再利用被积函数的周期性把积分区间移回 $[-\pi,\pi]$，得到
$$
Q_m(\theta)=\int_{-\pi}^{\pi} g(s)J_m(\theta-s)\,d\mu(s).
$$
由于 $J_m$ 是实偶三角多项式，可以将它写成常数与 $\cos(kt)$（$1\le k\le 2m-2$）的有限线性组合。把 $\cos(k(\theta-s))$ 展开后，含 $\sin(ks)$ 的积分为零，因为 $g$ 偶、$\sin(ks)$ 奇。于是 $Q_m$ 是 $\cos(k\theta)$（$0\le k\le 2m-2$）的实线性组合。由[第三章](03_chebyshev_extremal_monic_polynomials.md)命题 3.4 的 $T_k(\cos\theta)=\cos(k\theta)$，存在唯一的多项式 $P_m[f]\in\mathcal P_{2m-2}$，使
$$
P_m[f](\cos\theta)=Q_m(\theta)\qquad(\theta\in\mathbb R).
$$
存在性来自将每个余弦替换成相应的 $T_k$；唯一性则因为 $\cos\theta$ 遍历 $[-1,1]$，两个多项式若在整段上相等便是同一个多项式。这一步只用有限项运算，不需要假定 $g$ 的 Fourier 级数收敛。

**定理 5.4（Jackson 一致逼近，直接上界）。** 对任意 $f\in C([-1,1],\mathbb R)$ 和整数 $m\ge1$，上述多项式满足
$$
\|P_m[f]-f\|_\infty
\le (1+3\pi/2)\,\omega_f(1/m).
$$
因此对所有整数 $n\ge1$，
$$
E_n(f)\le(2+3\pi)\,\omega_f\!\left(\frac1{n+1}\right).
$$

**证明。** 由中值定理，$|\cos(\theta-t)-\cos\theta|\le |t|$，这对所有 $\theta,t$ 成立。由引理 5.2，
$$
|g(\theta-t)-g(\theta)|\le\omega_f(|t|)
\le (1+m|t|)\,\omega_f(1/m).
$$
由于 $J_m$ 非负、积分为 $1$，把差写进同一个积分可得
$$
\begin{aligned}
|Q_m(\theta)-g(\theta)|
&\le \int_{-\pi}^{\pi}|g(\theta-t)-g(\theta)|J_m(t)\,d\mu(t)\\
&\le \omega_f(1/m)\left(1+m\int_{-\pi}^{\pi}|t|J_m(t)\,d\mu(t)\right).
\end{aligned}
$$
引理 5.3 完成第一条估计，且 $\theta$ 的取值不受限制，故得到 $[-1,1]$ 上的一致范数结论。

对给定次数上限 $n$，取 $m=\lfloor n/2\rfloor+1$。此时 $2m-2\le n$，$1/m\le 2/(n+1)$。在引理 5.2 中用 $\delta=1/(n+1)$ 和 $r=2\delta$，得到 $\omega_f(1/m)\le 2\omega_f(1/(n+1))$，从而得到第二条估计。证毕。

**例 5.5（尖点仍然有定量保证）。** $f(x)=|x|$ 是 $1$-Lipschitz 函数。因此 $E_n(f)\le (2+3\pi)/(n+1)$，尽管 $f$ 在零点不可导。若一般地 $|f(x)-f(y)|\le H|x-y|^\alpha$，其中 $H\ge0$、$0<\alpha\le1$，则
$$
E_n(f)\le(2+3\pi)H(n+1)^{-\alpha}.
$$
这里给出的是一类函数的统一充分上界，不声称每个个体都只能达到这个数量级，也不声称构造的 $P_m[f]$ 是最佳多项式。截断误差可以由局部振荡保证，多项式怎样取才最优仍是另一个问题。

## 5.4 一整类函数能否统一做得更快

要检验 $1/n$ 是不是只因上界估计太松，可以反过来，让目标函数在有限个等距节点间反复换正负。误差若小到把每个节点的符号都保住，就得让低次多项式也完成这些往返。

**命题 5.6（Lipschitz 类的下界）。** 对每个整数 $n\ge1$，存在 $1$-Lipschitz 的连续实函数 $f_n$，使 $E_n(f_n)=1/(n+1)$。所以在全体 $1$-Lipschitz 函数上，最佳一致误差的最坏情形量级确为 $(n+1)^{-1}$。

**证明。** 令 $a=1/(n+1)$，$x_j=-1+2ja$（$j=0,\ldots,n+1$）。让 $f_n$ 在各段上为直线，满足 $f_n(x_j)=(-1)^j a$。相邻节点相距 $2a$，函数值也相差 $2a$，故每段的斜率绝对值为 $1$；跨越多个段时逐段相加，知全区间上仍是 $1$-Lipschitz。零多项式给出 $E_n(f_n)\le a$。

若某个 $p\in\mathcal P_n$ 满足 $\|p-f_n\|_\infty<a$，则 $p(x_j)$ 与 $f_n(x_j)$ 同号，且都非零。介值定理在 $n+1$ 个不相交的开区间 $(x_j,x_{j+1})$ 各给出一个零点。非零 $n$ 次或更低次的实多项式不能有这么多不同零点，矛盾。所以 $E_n(f_n)=a$。最坏情形的上界则由定理 5.4 应用于 $\omega_f(r)\le r$ 给出。

这里每个次数允许一个不同的 $f_n$。它给出的是统一上界不能整体提速的证据，不是对某一个固定尖点函数的下界。若要认出固定函数的最佳逼近，可以继续研究误差的交错节点，而不仅比较两种平均核有多集中。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（从一个小核算出近似式）。** 计算 $J_2(t)$ 的余弦展开。对 $f(x)=x^2$，算出 $P_2[f](x)$ 与它的一致误差，并与 $E_2(f)$ 比较。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（局部平坦与远处的权重）。** 设 $0<\rho\le\pi$，证明
$$
\int_{\rho\le |t|\le\pi} J_m(t)\,d\mu(t)
\le\min\!\left\{1,\frac{\pi^3}{2m^3\rho^3}\right\}.
$$
令 $g$ 为连续实值 $2\pi$ 周期函数，设 $g(\theta_0-t)=g(\theta_0)$ 对 $|t|<\rho$ 成立。给定 $\rho$ 和 $\|g\|_\infty=\max_{[-\pi,\pi]} |g|$，估计上文的平均算式 $Q_m(\theta_0)$ 与 $g(\theta_0)$ 的误差。这里不要求 $g$ 是偶函数。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（Hölder 类的最坏情形）。** 固定 $0<\alpha\le1$。在满足 $|f(x)-f(y)|\le |x-y|^\alpha$ 的连续实函数中，证明当 $n\ge1$ 时存在 $f_n$ 满足
$$
E_n(f_n)=\frac12\left(\frac2{n+1}\right)^\alpha.
$$
结合定理 5.4 写出这类函数最坏情形的上下界。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（固定尖点：两套方法的速度）。** 在 $[0,1]$ 上取 $f(t)=|t-\tfrac12|$。对 $n\ge1$，证明
$$
\frac{1}{2\sqrt{3n}}\le\|B_nf-f\|_\infty\le\frac{1}{2\sqrt n}.
$$
提示：写出 $(B_nf)(1/2)$ 与 $n$ 个独立均匀正负号之和的关系，算它的二阶和四阶矩。再用本章说明存在次数不超过 $n$ 的多项式，在 $[0,1]$ 上误差至多为 $(2+3\pi)/(2(n+1))$。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（一次函数会被保留吗）。** 对 $f(x)=x$ 和一般 $m\ge1$，证明
$$
P_m[f](x)=\left(1-\frac3{2m^2+1}\right)x.
$$
提示：令 $b_j=\max(m-|j|,0)$（$j\in\mathbb Z$），把 $|S_m|^4$ 的零次和一次指数系数之差写成 $\frac12\sum_{j\in\mathbb Z}(b_j-b_{j-1})^2$。据此说明当 $m\ge2$ 时，虽然 $P_m$ 保持常函数、是正的线性收缩，却不是投影到 $\mathcal P_{2m-2}$ 的算子。

</div>
