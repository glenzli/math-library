# 第七十章　Bernstein 函数的指数变换与卷积半群

设 $\psi$ 为 Bernstein 函数，则对每个非负参数 $t$，$e^{-t\psi}$ 是具有有限正测度表示的完全单调函数。不同参数对应的测度满足卷积半群关系，并关于参数弱连续。本章由有限 Lévy 测度的指数展开构造半群，再利用截断测度与有限差分推广至一般情形，最后建立 Bernstein 函数的反向指数判据。

## 70.1　有限 Lévy 测度的指数展开

设 $\psi$ 为 Bernstein 函数，沿用第69章表示

$$
\psi(\lambda)=a+b\lambda+\int_{(0,\infty)}(1-e^{-\lambda s})\,d\nu(s),
\qquad a,b\ge0.
$$

约定 $\psi(0)=\psi(0+)=a$（由 69.3），并将 $(0,\infty)$ 上的 $\nu$ 按在零点无质量的方式延拓至半轴。先假设 $\nu$ 的总质量 $M=\nu((0,\infty))$ 有限。对时间参数 $t\ge0$，有

$$
e^{-t\psi(\lambda)}
=e^{-ta-tM}e^{-tb\lambda}
\exp\left(t\int e^{-\lambda s}\,d\nu(s)\right).
$$

对半轴上的有限正测度 $\mu,\rho$，其卷积定义为乘积测度通过加法 $(x,y)\mapsto x+y$ 的推前，故由 Tonelli，卷积的 Laplace 变换为两变换的乘积。记 $\nu^{*k}$ 为卷积 $k$ 次的测度，约定 $\nu^{*0}=\delta_0$，所有零次幂系数为一（包括 $t=0$ 或 $M=0$ 的情形）。因此定义

$$
\mu_t=e^{-ta-tM}\delta_{bt}*
\sum_{k=0}^{\infty}\frac{t^k}{k!}\nu^{*k}.
$$

由 $\nu^{*k}$ 的总质量为 $M^k$，正测度级数的总质量是有限的指数级数 $\sum_k (tM)^k/k!=e^{tM}$，故该级数定义有限正测度。各项 Laplace 变换非负，故可逐项积分，得到

$$
\int_{[0,\infty)}e^{-\lambda s}\,d\mu_t(s)=e^{-t\psi(\lambda)}
\qquad(\lambda\ge0),
\quad
\mu_t([0,\infty))=e^{-ta}.
$$

若 $a=b=0$ 且 $M>0$，这是复合 Poisson 分布：跳跃次数服从参数为 $tM$ 的 Poisson 分布，条件于次数 $k$，取 $k$ 个独立跳跃，其共同分布为 $\nu/M$，对其和的分布加权。上述分布通过测度卷积直接定义，无须预先构造随机变量族。$M=0$ 时则仅剩 $e^{-ta}\delta_{bt}$。

## 70.2　一般 Lévy 测度的指数变换

一般情形仅假定 $\int\min\{1,s\}\,d\nu(s)<\infty$。取 $\nu_n=\nu|_{[1/n,n]}$（$n\ge1$）。因为 $\min\{1,s\}\ge1/n$ 于该区间，故 $\nu_n([1/n,n])\le n\int\min\{1,s\}\,d\nu(s)<\infty$。这些区间递增且并为 $(0,\infty)$，故限制测度递增到 $\nu$。令

$$
\psi_n(\lambda)=a+b\lambda+\int(1-e^{-\lambda s})\,d\nu_n(s).
$$

对每个 $\lambda\ge0$，由单调收敛 $\psi_n(\lambda)\to\psi(\lambda)$（在零点令 $\psi(0)=a$）。因此 $F_{t,n}(\lambda)=e^{-t\psi_n(\lambda)}$ 逐点收敛到 $F_t=e^{-t\psi}$。对任意正步长 $h$ 和非负整数 $k$，由有限测度表示得到

$$
\nabla_h^k F_{t,n}(\lambda)\ge0\qquad(\lambda>0).
$$

因为差分是有限个函数值的线性组合，令 $n\to\infty$ 得 $\nabla_h^kF_t(\lambda)\ge0$。$F_t$ 在正实半轴上光滑，因此对 $k\ge1$ 除以 $h^k$ 并令 $h\downarrow0$，由 68.1 对任意光滑函数成立的多重积分恒等式（此处只用恒等式，不假设完全单调性）及导数连续性，得 $(-1)^k F_t^{(k)}(\lambda)\ge0$。零阶条件由非负性得到。因此 $F_t$ 完全单调，并且由 $\psi(0+)=a$，在零点有有限连续延拓 $F_t(0)=e^{-ta}$。

由 Bernstein–Widder 定理，对每个 $t\ge0$ 存在唯一有限正测度 $\mu_t$ 于 $[0,\infty)$，其 Laplace 变换为 $e^{-t\psi(\lambda)}$。该测度的总质量为 $e^{-ta}$，$t=0$ 时对应 $\delta_0$。由有限 Lévy 测度情形及有限差分极限，即建立了无穷 Lévy 测度情形的表示。

## 70.3　卷积半群及弱连续性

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

若 $a=0$，各 $\mu_t$ 都是概率测度；若 $a>0$，其总质量随着时间按因子 $e^{-ta}$ 衰减，各有限测度均为次概率测度（总质量不超过一）。以上性质称为卷积半群。

以下证明半群关于时间参数弱连续。设 $t_j\ge0$ 且 $t_j\to t\ge0$。通过映射 $v=e^{-s}$ 将 $\mu_{t_j}$、$\mu_t$ 推前为单位区间上的有限测度 $\rho_j,\rho$。对每个整数 $k\ge0$，

$$
\int v^k\,d\rho_j=e^{-t_j\psi(k)}
\longrightarrow e^{-t\psi(k)}=\int v^k\,d\rho.
$$

这些测度总质量都不超过一，所以利用多项式一致逼近，得到对所有连续函数的积分收敛，即 $\rho_j$ 弱收敛于 $\rho$。此外该变换的像位于 $(0,1]$，故 $\rho(\{0\})=0$。

给定半轴上的有界连续函数 $\phi$，其对应 $\phi(-\log v)$ 不一定在 $v=0$ 连续。为处理这个端点，取 $0<\delta<1/4$ 以及连续截断 $\chi_\delta$，使它在 $[0,\delta]$ 为零、在 $[2\delta,1]$ 为一、取值介于零与一之间。乘积 $\chi_\delta(v)\phi(-\log v)$ 在 $v=0$ 处取零后成为连续函数，其积分因上述弱收敛而收敛。余项的绝对值至多 $\|\phi\|_\infty\rho_j([0,2\delta])$。可用一个连续上界函数支撑于 $[0,4\delta]$ 且在 $[0,2\delta]$ 为一，由弱收敛得到 $\limsup_j\rho_j([0,2\delta])\le\rho([0,4\delta])$，而 $\delta\downarrow0$ 时右端趋于 $\rho(\{0\})=0$，故这些质量的上极限可以任意小。对 $\rho$ 的余项同样如此。故 $\int\phi\,d\mu_{t_j}\to\int\phi\,d\mu_t$，即半轴上的弱连续性，其中也包括 $t\downarrow0$。

## 70.4　Bernstein 函数的逆向指数判据

上述指数性质还可用于刻画 Bernstein 函数。设 $\psi\ge0$ 在 $(0,\infty)$ 光滑。若对每个 $t>0$，$e^{-t\psi}$ 完全单调，则对 $k\ge1$、$h>0$，

$$
\nabla_h^k(e^{-t\psi})(\lambda)\ge0.
$$

因为 $\nabla_h^k1=0$，将不等式除以 $t$ 并令 $t\downarrow0$，在差分式涉及的每个参数点利用 $(e^{-t\psi}-1)/t\to-\psi$，得 $-\nabla_h^k\psi(\lambda)\ge0$。再除以 $h^k$、令 $h\downarrow0$，得到

$$
(-1)^{k+1}\psi^{(k)}(\lambda)\ge0\qquad(k\ge1).
$$

这正是 $\psi'$ 完全单调的所有阶数条件。结合 $\psi\ge0$，证明 $\psi$ 是 Bernstein 函数。因此一个非负光滑函数是 Bernstein 函数，当且仅当它的任意正参数的负指数函数是完全单调函数。

## 70.5 习题

<div data-mb-exercise="ch70-ex01">

**习题 70.1（复合 Poisson 型离散半群）。** 对 $\psi(\lambda)=a+b\lambda+c(1-e^{-r\lambda})$（$a,b,c\ge0,r>0$），写出 $\mu_t$ 的显式离散测度及总质量，验证其 Laplace 变换。

</div>

<div data-mb-exercise="ch70-ex02">

**习题 70.2（截断测度与完全单调性）。** 在一般 Lévy 测度情形，证明限制 $\nu_n$ 有限且单调趋于 $\nu$；使用有限差分极限导出 $e^{-t\psi}$ 的完全单调性。

</div>

<div data-mb-exercise="ch70-ex03">

**习题 70.3（卷积半群的性质）。** 利用卷积测度的定义及 Laplace 变换唯一性证明半群性质。当 $\psi(\lambda)=b\lambda$ 时验证对应的测度。

</div>

<div data-mb-exercise="ch70-ex04">

**习题 70.4（零时间的弱连续性）。** 证明时间趋于零时 $\mu_t$ 弱收敛至 $\delta_0$。可使用 $\mathcal L(\mu_t)(\lambda)=e^{-t\psi(\lambda)}$ 及正函数 $1-e^{-\lambda s}$，直接估计离零点的质量。

</div>

<div data-mb-exercise="ch70-ex05">

**习题 70.5（指数判据的逆向证明）。** 若非负光滑 $\psi$ 的 $e^{-t\psi}$ 对每个 $t>0$ 都完全单调，独立证明 $\psi'$ 完全单调。解释为何使用 $k\ge1$ 的差分，以及零阶差分为何不能直接消去常数项。

</div>

[本章习题解答](SOLUTIONS.md#第七十章)
