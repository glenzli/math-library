# 习题解答

## 第一章　把积分换成有限次读数

<div data-mb-solution="sol-nystrom-01-linear-kernel" data-mb-for="nystrom-01-linear-kernel">

**1.1** 连续积分给出

$$
(Ku)(x)=\int_0^1(x+y)y\,dy=x/2+1/3 .
$$

中点平均 $\frac1N\sum_j\tau_j=1/2$，因为节点按 $\tau_j+\tau_{N+1-j}=1$ 成对。在第 $j$ 个区间写 $y=\tau_j+r$，则

$$
\int_{-1/(2N)}^{1/(2N)}(\tau_j+r)^2\,dr
=\frac{\tau_j^2}{N}+\frac{1}{12N^3}.
$$

求和得 $\frac1N\sum_j\tau_j^2=\frac13-\frac1{12N^2}$。于是 $(K_Nu)(x)=x/2+1/3-1/(12N^2)$，一致误差为 $1/(12N^2)$。

</div>

<div data-mb-solution="sol-nystrom-01-exponential-kernel" data-mb-for="nystrom-01-exponential-kernel">

**1.2** 当 $\|u\|_\infty\le1$，有 $|Ku(x)|\le\int_0^1 e^{xy}\,dy\le\int_0^1 e^y\,dy=e-1$。取 $u=1,x=1$ 就达到此界。同样，$\|K_N\|=N^{-1}\sum_j e^{\tau_j}$，因为每一项在 $x\in[0,1]$ 上都不减，且同一个输入和输出点达到所有项的上界。

用中值定理，$|e^{xy}-e^{x'y}|\le e y|x-x'|$。连续积分给 $|Ku(x)-Ku(x')|\le (e/2)|x-x'|$。中点求和时，以 $\frac1N\sum_j\tau_j=1/2$ 代替 $\int_0^1 y\,dy$，得到同样的 Lipschitz 界。

</div>

<div data-mb-solution="sol-nystrom-01-nonuniform-mesh" data-mb-for="nystrom-01-nonuniform-mesh">

**1.3** 写区间的长度为 $w_j$，节点为 $\xi_j$，最大区间长度为 $\eta$。在每个小区间，节点距任一点都至多 $\eta$，因此用定理 1.2 的 $\omega_u$，逐区间误差估计为 $w_j\omega_u(\eta)$。因 $\sum_jw_j=1$，总误差至多 $\omega_u(\eta)\to0$。

若 $\|u\|_\infty\le1$，每个求积输出的范数至多 $M$，它在两个输出点 $x,x'$ 的差仍由 $\sup_y |k(x,y)-k(x',y)|$ 控制，因为权重非负且总和为一。这样像之并依然一致有界、等度连续。第一章的取子列论证适用，故集体紧性仍成立。

</div>

<div data-mb-solution="sol-nystrom-01-constant-kernel-equation" data-mb-for="nystrom-01-constant-kernel-equation">

**1.4** 令 $m=\int_0^1 u(y)\,dy$。连续方程给 $u(x)=x+\lambda m$，积分以后 $m=1/2+\lambda m$。若 $\lambda\ne1$，得到 $m=1/[2(1-\lambda)]$ 以及

$$
u(x)=x+\frac{\lambda}{2(1-\lambda)}.
$$

离散方程令 $m_N=N^{-1}\sum_j u_N(\tau_j)$，则 $u_N(x)=x+\lambda m_N$。在节点平均，由 $\frac1N\sum_j\tau_j=1/2$ 得同一个标量方程，故 $u_N=u$。当 $\lambda=1$，两个标量方程分别要求 $m=m+1/2$ 或 $m_N=m_N+1/2$，因此均无解。

</div>

<div data-mb-solution="sol-nystrom-01-compact-inputs" data-mb-for="nystrom-01-compact-inputs">

**1.5** $K_N-K$ 的算子范数统一不超过 $2M$。给定误差 $\varepsilon>0$，取 $A$ 中的有限细网，使每个 $u\in A$ 与某个网点 $u_i$ 的距离小于 $\varepsilon/(4\max\{1,M\})$。由固定输入收敛，对充分大的 $N$，所有网点都有 $\|(K_N-K)u_i\|_\infty<\varepsilon/2$。于是

$$
\|(K_N-K)u\|_\infty
\le 2M\|u-u_i\|_\infty+\|(K_N-K)u_i\|_\infty<\varepsilon .
$$

第一章的范数反例在整个单位球上取上确界。这个球不紧，例如其中的函数 $y\mapsto y^m$ 逐点趋于一个在 $1$ 不连续的函数，所以没有一致收敛子列。紧输入集提供的有限细网因此不能用于那个单位球。

</div>

## 第二章　节点加密以后怎样保证解也靠近

<div data-mb-solution="sol-nystrom-02-neumann-bound" data-mb-for="nystrom-02-neumann-bound">

**2.1** 令 $A=\lambda K_N$，则 $\|A^j\|\le(|\lambda|M)^j$。所以对每个 $w\in X$，$\sum_{j=0}^\infty A^j w$ 在完备空间 $X$ 中收敛，定义一个线性算子 $R_N$，且

$$
\|R_N\|\le\sum_{j=0}^\infty (|\lambda|M)^j
=\frac{1}{1-|\lambda|M}.
$$

把有限和左乘或右乘 $\mathrm{Id}-A$，均得到 $\mathrm{Id}-A^{m+1}$，随 $m\to\infty$ 趋于恒等算子。因此 $R_N$ 是双侧逆，所给上界对所有 $N$ 有效。

</div>

<div data-mb-solution="sol-nystrom-02-near-singular" data-mb-for="nystrom-02-near-singular">

**2.2** $K$ 及每个 $K_N$ 都将函数送到常数，并且在常函数上等于恒等，所以它们都是投影，范数均为 $1$。以 $P$ 代表其中任一个，有

$$
(\mathrm{Id}-\lambda P)^{-1}=\mathrm{Id}+\frac{\lambda}{1-\lambda}P .
$$

直接相乘并用 $P^2=P$ 即可验证。因 $\lambda\in[0,1)$，该逆的范数至多 $1+\lambda/(1-\lambda)=1/(1-\lambda)$。输入常函数 $1$ 达到这个值，故两个逆的准确范数都为 $1/(1-\lambda)$。当 $\lambda=1$，任意常函数都是齐次解，而齐次解必须属于 $P$ 的值域，所以核恰好是常函数组成的一维空间。

</div>

<div data-mb-solution="sol-nystrom-02-residual" data-mb-for="nystrom-02-residual">

**2.3** 对 $N\ge N_0$，设 $r_N=(\mathrm{Id}-\lambda K_N)\widetilde u_N-\widetilde g_N$。由连续方程，

$$
(\mathrm{Id}-\lambda K_N)(\widetilde u_N-u)
=r_N+(\widetilde g_N-g)+\lambda(K_N-K)u .
$$

应用逆范数上界 $C$，得到

$$
\|\widetilde u_N-u\|_\infty\le
C\bigl(\varepsilon_N+\|\widetilde g_N-g\|_\infty+
|\lambda|\|(K_N-K)u\|_\infty\bigr).
$$

定理 2.1 的稳定性同时控制这三种误差。

</div>

<div data-mb-solution="sol-nystrom-02-lipschitz-solution" data-mb-for="nystrom-02-lipschitz-solution">

**2.4** 在 $u=g+\lambda Ku$ 中比较 $x,x'$，积分项的差至多 $L_x\|u\|_\infty|x-x'|$。所以 $u$ 的 Lipschitz 常数可取 $L_u=L_g+|\lambda|L_x\|u\|_\infty$。再分开改变两个乘积因子：

$$
|\Phi_x(y)-\Phi_x(z)|
\le M|u(y)-u(z)|+L_y\|u\|_\infty|y-z|
\le (M L_u+L_y\|u\|_\infty)|y-z|.
$$

故由命题 2.2 与 (2.1)，

$$
\|u_N-u\|_\infty
\le \frac{C|\lambda|}{4N}\bigl(M L_u+L_y\|u\|_\infty\bigr).
$$

若需只用数据作上界，可再用定理 2.1 的 $\|u\|_\infty\le C\|g\|_\infty$。

</div>

<div data-mb-solution="sol-nystrom-02-compactness-counterexample" data-mb-for="nystrom-02-compactness-counterexample">

**2.5** 每个 $\psi_N$ 的范数为一，因此 $\|A_Nu\|_\infty\le2\|u\|_\infty$。对固定 $u$，由 $x_N\to0$ 及 $u$ 连续，$u(x_N)-u(0)\to0$，从而 $A_Nu\to0$ 于一致范数。但 $\psi_N(x_N)=1$、$\psi_N(0)=0$，所以 $A_N\psi_N=\psi_N$。这给出 $\mathrm{Id}-A_N$ 的非零核元。

$\psi_N$ 本身位于 $A_N$ 对单位球的像中。对于每个固定 $x>0$，当 $N$ 足够大，$\psi_N$ 的支撑已缩到小于 $x$ 的区域，故 $\psi_N(x)$ 最终为零。在 $0$ 的取值也一直为零，因此任何一致收敛子列都只能趋于零。这与每项范数均为一矛盾，故像之并不具有紧闭包。

</div>
