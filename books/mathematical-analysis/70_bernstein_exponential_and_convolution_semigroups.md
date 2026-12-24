# 第七十章　Bernstein 指数函数与卷积测度半群

前一章说明 Bernstein 函数是常数、线性项与正指数增量的混合。把这样的函数再放进负指数中，会获得另一重要性质：对每一个非负的时间参数，它都是一个完全单调函数，因而有有限正测度的 Laplace 表示。不同时间参数对应的测度可以通过卷积相加，构成一族在时间上连续的测度。本章先从有限 Lévy 测度的指数级数直接构造这种测度，再通过截断与差分处理无穷总质量的情形，从而避免在还没有证明测度存在时提前使用随机过程。

## 70.1 有限 Lévy 测度的指数展开

设 $\psi$ 为 Bernstein 函数，沿用第69章表示

$$
\psi(\lambda)=a+b\lambda+\int_{(0,\infty)}(1-e^{-\lambda s})\,d\nu(s),
\qquad a,b\ge0.
$$

先假设 $\nu$ 的总质量 $M=\nu((0,\infty))$ 有限。对非负时间参数 $t$，有

$$
e^{-t\psi(\lambda)}
=e^{-ta-tM}e^{-tb\lambda}
\exp\left(t\int e^{-\lambda s}\,d\nu(s)\right).
$$

对半轴上的有限正测度 $\mu,\rho$，其卷积定义为乘积测度通过加法 $(x,y)\mapsto x+y$ 的推前，故由 Tonelli，卷积的 Laplace 变换为两变换的乘积。记 $\nu^{*k}$ 为卷积 $k$ 次的测度，约定 $\nu^{*0}=\delta_0$。因此定义

$$
\mu_t=e^{-ta-tM}\delta_{bt}*
\sum_{k=0}^{\infty}\frac{t^k}{k!}\nu^{*k}.
$$

因为 $\nu^{*k}$ 的总质量为 $M^k$，正测度级数的总质量是有限的指数级数 $\sum_k (tM)^k/k!=e^{tM}$，所以确实定义了有限测度。各项 Laplace 变换非负，故可逐项积分，得到

$$
\int_{[0,\infty)}e^{-\lambda s}\,d\mu_t(s)=e^{-t\psi(\lambda)}
\qquad(\lambda\ge0),
\quad
\mu_t([0,\infty))=e^{-ta}.
$$

若 $a=b=0$ 且 $M>0$，这是复合 Poisson 分布：以参数 $tM$ 按 Poisson 权重选择跳跃次数，每次跳跃采用概率分布 $\nu/M$，对其和的分布加权。这里由测度卷积直接定义，不需要事先构造随机变量族。$M=0$ 时则仅剩 $e^{-ta}\delta_{bt}$。

## 70.2 无穷 Lévy 测度与完全单调性

一般只保证 $\int\min\{1,s\}\,d\nu(s)<\infty$。可取 $\nu_n=\nu|_{[1/n,n]}$，它们都是有限正测度并单调增加到 $\nu$。令

$$
\psi_n(\lambda)=a+b\lambda+\int(1-e^{-\lambda s})\,d\nu_n(s).
$$

对每个 $\lambda\ge0$，由单调收敛 $\psi_n(\lambda)\to\psi(\lambda)$（在零点令 $\psi(0)=a$）。因此 $F_{t,n}(\lambda)=e^{-t\psi_n(\lambda)}$ 逐点趋向 $F_t=e^{-t\psi}$. 对任意正步长 $h$ 和非负整数 $k$，有限测度表示给

$$
\nabla_h^k F_{t,n}(\lambda)\ge0\qquad(\lambda>0).
$$

因为差分是有限个函数值的线性组合，取 $n\to\infty$ 后仍有 $\nabla_h^kF_t(\lambda)\ge0$。$F_t$ 在正轴光滑，因此对 $k\ge1$ 除以 $h^k$ 并令 $h\downarrow0$，由第68章差分积分表达式得 $(-1)^k F_t^{(k)}(\lambda)\ge0$。零阶非负显然。因此 $F_t$ 完全单调，并且在零点有有限连续延拓 $F_t(0)=e^{-ta}$。

由 Bernstein–Widder 定理，对每个 $t\ge0$ 存在唯一有限正测度 $\mu_t$ 于 $[0,\infty)$，其 Laplace 变换为 $e^{-t\psi(\lambda)}$。它的总质量恒为 $e^{-ta}$，$t=0$ 时对应 $\delta_0$。有限截断的指数表示告诉我们这种性质的来源，而差分和表示定理完成了无穷测度的扩张。

## 70.3 卷积半群及时间连续性

对于时间 $t,u\ge0$，卷积的 Laplace 变换满足

$$
\mathcal L(\mu_t*\mu_u)(\lambda)
=e^{-t\psi(\lambda)}e^{-u\psi(\lambda)}
=e^{-(t+u)\psi(\lambda)}.
$$

由有限正测度的 Laplace 唯一性，得到

$$
\mu_t*\mu_u=\mu_{t+u},\qquad\mu_0=\delta_0.
$$

若 $a=0$，各 $\mu_t$ 都是概率测度；若 $a>0$，其总质量随着时间按因子 $e^{-ta}$ 衰减，称为次概率测度（总质量不超过一）。以上性质称为卷积半群。

进一步证明它随时间弱连续。设 $t_j\to t\ge0$。依映射 $v=e^{-s}$ 把 $\mu_{t_j}$、$\mu_t$ 推前为单位区间上的有限测度 $\rho_j,\rho$。对每个整数 $k\ge0$，

$$
\int v^k\,d\rho_j=e^{-t_j\psi(k)}
\longrightarrow e^{-t\psi(k)}=\int v^k\,d\rho.
$$

这些测度总质量都不超过一，所以利用多项式一致逼近，推广至对所有连续函数的积分收敛，即 $\rho_j$ 弱收敛于 $\rho$。此外它们来自有限的 $s$，故 $\rho(\{0\})=0$。

给定半轴上的有界连续函数 $\phi$，其对应 $\phi(-\log v)$ 不一定在 $v=0$ 连续。为处理这个端点，取小的 $\delta>0$ 以及连续截断 $\chi_\delta$，使它在 $[0,\delta]$ 为零、在 $[2\delta,1]$ 为一、介于零一之间。乘积 $\chi_\delta(v)\phi(-\log v)$ 延拓为零点处等于零的连续函数，其积分因上述弱收敛而收敛。余项的绝对值至多 $\|\phi\|_\infty\rho_j([0,2\delta])$。可用一个连续上界函数支撑于 $[0,4\delta]$ 且在 $[0,2\delta]$ 为一，利用弱收敛及 $\rho(\{0\})=0$，使这些质量的上极限任意小。对 $\rho$ 的余项同样如此。故 $\int\phi\,d\mu_{t_j}\to\int\phi\,d\mu_t$，即半轴上的弱连续性，其中也包括 $t\downarrow0$。

## 70.4 逆向指数判据

这个性质还可反过来刻画 Bernstein 函数。设 $\psi\ge0$ 在 $(0,\infty)$ 光滑。若对每个 $t>0$，$e^{-t\psi}$ 完全单调，则对 $k\ge1$、$h>0$，

$$
\nabla_h^k(e^{-t\psi})(\lambda)\ge0.
$$

因为 $\nabla_h^k1=0$，将不等式除以 $t$ 并令 $t\downarrow0$，在每一个有限差分点利用 $(e^{-t\psi}-1)/t\to-\psi$，得 $-\nabla_h^k\psi(\lambda)\ge0$。再除以 $h^k$、令 $h\downarrow0$，得到

$$
(-1)^{k+1}\psi^{(k)}(\lambda)\ge0\qquad(k\ge1).
$$

这正是 $\psi'$ 完全单调的所有阶数条件。结合 $\psi\ge0$，证明它是一种 Bernstein 函数。因此一个非负光滑函数是 Bernstein 函数，当且仅当它的任意正时间负指数是完全单调函数。

## 70.5 习题

<div data-mb-exercise="ch70-ex01">

对 $\psi(\lambda)=a+b\lambda+c(1-e^{-r\lambda})$（$a,b,c\ge0,r>0$），写出 $\mu_t$ 的显式离散测度及总质量，验证其 Laplace 变换。

</div>

<div data-mb-exercise="ch70-ex02">

在一般 Lévy 测度情形，证明限制 $\nu_n$ 有限且单调趋于 $\nu$；使用有限差分极限导出 $e^{-t\psi}$ 的完全单调性。

</div>

<div data-mb-exercise="ch70-ex03">

利用卷积测度的定义及 Laplace 变换唯一性证明半群性质。当 $\psi(\lambda)=b\lambda$ 时直接核对对应的测度。

</div>

<div data-mb-exercise="ch70-ex04">

证明时间趋于零时 $\mu_t$ 弱收敛至 $\delta_0$。可使用 $\mathcal L(\mu_t)(\lambda)=e^{-t\psi(\lambda)}$ 及正函数 $1-e^{-\lambda s}$，直接估计离零点的质量。

</div>

<div data-mb-exercise="ch70-ex05">

若非负光滑 $\psi$ 的 $e^{-t\psi}$ 对每个 $t>0$ 都完全单调，独立证明 $\psi'$ 完全单调。解释为何使用 $k\ge1$ 的差分，而非直接除去常数项的零阶差分。

</div>

[本章习题解答](SOLUTIONS.md#第七十章)
