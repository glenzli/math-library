# 第四十六章　Dirichlet 角色在 Fourier 变换下，怎样恢复同一个 L 函数

上一章把分圆扩张里的未分歧 Frobenius 与 Dirichlet 级数的局部 Euler 因子逐个对齐。现在要分析这个经典 L 级数的整体解析结构：为什么乘上一个 Gamma 因子以及模数相关的幂以后，它会满足将 $s$ 变成 $1-s$ 的函数方程？这里真正起决定作用的是本原角色在有限 Fourier 变换下仍为一个角色，以及一个明确的复数 Gauss 和。我们先证明有限和的全部消失及模长关系，再用带角色的高斯 theta 级数作 Mellin 变换，直接得到完备 L 函数的整延拓和精确的相位因子。

## 46.1 本原性与有限 Fourier 变换

设 $N\ge2$，$\chi$ 为模 $N$ 的 Dirichlet 角色，即单位群上的一维复角色，在非单位剩余类上置零。若 $\chi$ 不能经任何真因子 $D\mid N$ 的约化映射 $(\mathbb Z/N\mathbb Z)^\times\to(\mathbb Z/D\mathbb Z)^\times$ 分解，称为**本原角色**。约定模一单位群为平凡群。特别地，当 $N>1$，本原角色非平凡；否则会经模一分解。

对 $D\mid N$，上述单位群约化是满射。确实，给定一个与 $D$ 互素的代表 $a$，只需选择整数 $u\equiv a\bmod D$，并对每个整除 $N$ 而不整除 $D$ 的素数 $p$ 加上 $u\equiv1\bmod p$；这些约束模数彼此互素，故中国剩余定理给出解。它与 $N$ 的每个素因子均互素，给出所需提升。由群同态的商性质，本原性等价于 $\chi$ 在每个真因子的约化核上都不恒为一。

记 $e_N(r)=e^{2\pi\mathrm i r/N}$，定义
$$
\tau_k(\chi)=\sum_{r\bmod N}\chi(r)e_N(kr),\qquad
\tau(\chi)=\tau_1(\chi).
$$

**定理 46.1（本原 Gauss 和的变换及模长）。** 对本原 $\chi$，任意整数 $k$ 均有
$$
\tau_k(\chi)=\overline{\chi(k)}\,\tau(\chi),\qquad
|\tau(\chi)|=\sqrt N .
\tag{46.1}
$$
并且 $\tau(\overline\chi)=\chi(-1)\overline{\tau(\chi)}$。

**证明。** 若 $\gcd(k,N)=1$，以 $r'=kr$ 换元遍历全部剩余类，借角色乘法得 $\chi(r)=\chi(k^{-1})\chi(r')=\overline{\chi(k)}\chi(r')$（单位群有限，其角色值模为一）。故第一式立刻成立。

若 $\gcd(k,N)>1$，令 $D=N/\gcd(k,N)$，是真因子。由本原性及上面的约化核证明，存在单位 $u\equiv1\bmod D$ 使 $\chi(u)\ne1$。于是 $N\mid k(u-1)$，且剩余类乘 $u$ 从全体到全体双射，给
$$
\tau_k(\chi)=\sum_r\chi(ur)e_N(kur)
=\chi(u)\sum_r\chi(r)e_N(kr)=\chi(u)\tau_k(\chi).
$$
因 $\chi(u)\ne1$，得到 $\tau_k(\chi)=0$，这正是 $\overline{\chi(k)}=0$ 所要求的情形。

再直接展开有限 Fourier 平方和，使用 $\sum_{k\bmod N}e_N(k(r-r'))$ 在 $r=r'$ 模 $N$ 时为 $N$，否则为零（有限几何级数），得到
$$
\sum_{k\bmod N}|\tau_k(\chi)|^2=N\sum_{r\bmod N}|\chi(r)|^2=N\varphi(N).
$$
而第一式说明左边是 $\varphi(N)|\tau(\chi)|^2$，故模长为 $\sqrt N$。最后对 $\tau(\chi)$ 取共轭，再将 $r$ 换为 $-r$：
$$
\overline{\tau(\chi)}
=\sum_r\overline{\chi(r)}e_N(-r)
=\overline{\chi(-1)}\tau(\overline\chi)
=\chi(-1)\tau(\overline\chi).
$$
由于 $\chi(-1)\in\{1,-1\}$，整理即得最后一式。

这一步强调了本原性真正被用于非单位频率的消失。如果仅选随意的周期角色，单位频率的换元仍有效，但不能自动得到全部式（46.1）及这个模长。

令 $\epsilon\in\{0,1\}$ 由 $\chi(-1)=(-1)^\epsilon$ 唯一确定。它记录角色的奇偶性。后面出现的 Gamma 函数参数及相位与这一个离散选择直接相关。

## 46.2 带角色的 theta 级数如何变换

对 $t>0$ 定义
$$
\theta_\chi(t)=\sum_{m\in\mathbb Z}\chi(m)m^\epsilon e^{-\pi m^2 t/N}.
\tag{46.2}
$$
$m=0$ 的项规定为零（因 $\chi(0)=0$）。绝对收敛来自高斯衰减。因 $\chi(-m)(-m)^\epsilon=\chi(m)m^\epsilon$，故实数轴两侧的非零项是相同的，并不是奇角色导致整个 theta 级数相消。

采用 Fourier 变换约定 $\widehat f(\xi)=\int_{\mathbb R} f(x)e^{-2\pi\mathrm i x\xi}\,dx$。对
$$
f_t(x)=x^\epsilon e^{-\pi t x^2/N},
$$
有
$$
\widehat f_t(\xi)=(-\mathrm i)^\epsilon
(N/t)^{1/2+\epsilon}\xi^\epsilon e^{-\pi N\xi^2/t}.
\tag{46.3}
$$
$\epsilon=0$ 为标准 Gaussian Fourier 变换，可由平方积分归一化和微分求出；$\epsilon=1$ 时对 $\epsilon=0$ 的变换求 $\xi$ 导数，利用 $\frac{d}{d\xi}\widehat f(\xi)=-2\pi\mathrm i\,\widehat{xf}(\xi)$ 即得。所有函数为 Schwartz 函数，微分积分交换不产生边界困难。

**定理 46.2（Dirichlet theta 变换）。** 令
$$
W(\chi)=\frac{\tau(\chi)}{\mathrm i^\epsilon\sqrt N}.
$$
则
$$
\theta_\chi(t)=W(\chi)t^{-1/2-\epsilon}\theta_{\overline\chi}(1/t),
\qquad |W(\chi)|=1.
\tag{46.4}
$$

**证明。** 使用 Schwartz 函数的 Poisson 求和公式（第十二章 theta 变换中已有使用）。在每个模 $N$ 的剩余类上，
$$
\sum_{m\equiv r\bmod N} f_t(m)=
\frac1N\sum_{k\in\mathbb Z}e_N(kr)\widehat f_t(k/N).
$$
可以直接由对 $x\mapsto f_t(Nx+r)$ 使用 Poisson 公式及变量替换得到右侧的尺度与符号。把这式乘 $\chi(r)$ 后对两个有限、无限求和分别求和，得
$$
\theta_\chi(t)=\frac1N\sum_{k\in\mathbb Z}
\tau_k(\chi)\widehat f_t(k/N).
$$
绝对收敛由（46.3）的多项式乘高斯衰减保证。代入（46.1）和（46.3），将 $N^{-1}N^{1/2+\epsilon}N^{-\epsilon}$ 合并为 $N^{-1/2}$，得到
$$
\theta_\chi(t)=
\frac{\tau(\chi)}{\mathrm i^\epsilon\sqrt N}
t^{-1/2-\epsilon}
\sum_{k\in\mathbb Z}\overline{\chi(k)}k^\epsilon
e^{-\pi k^2/(Nt)}.
$$
这就是（46.4），常数模长由定理 46.1 得出。共轭角色的奇偶性仍为 $\epsilon$。

## 46.3 Mellin 变换与函数方程

定义
$$
\Lambda(s,\chi)=
(N/\pi)^{(s+\epsilon)/2}\Gamma((s+\epsilon)/2)L(s,\chi),
\qquad \operatorname{Re}s>1 .
\tag{46.5}
$$
正实底数的复幂用实对数定义。$\Lambda$ 是包含 Gamma 因子和模数幂的完备 L 函数，$L$ 本身并没有这两个归一化因子。

**定理 46.3（本原非平凡角色的完备 L 函数）。** 公式（46.5）的 $\Lambda(s,\chi)$ 整延拓到整个复平面，并满足
$$
\Lambda(s,\chi)=W(\chi)\Lambda(1-s,\overline\chi).
\tag{46.6}
$$

**证明。** 对 $\operatorname{Re}s>1$，利用（46.2）的正负项对称性和 Gamma 积分，
$$
\begin{aligned}
\frac12\int_0^\infty\theta_\chi(t)t^{(s+\epsilon)/2-1}\,dt
&=\sum_{m\ge1}\chi(m)m^\epsilon
\int_0^\infty e^{-\pi m^2 t/N}t^{(s+\epsilon)/2-1}\,dt\\
&=(N/\pi)^{(s+\epsilon)/2}
\Gamma((s+\epsilon)/2)\sum_{m\ge1}\frac{\chi(m)}{m^s}.
\end{aligned}
\tag{46.7}
$$
这里逐项积分绝对合法：设 $\sigma=\operatorname{Re}s>1$，对每个积分取绝对值，换元后上界为常数乘 $m^{-\sigma}$，求和收敛。故右侧即（46.5）。

现在检验右端积分能否对所有复 $s$ 使用。因 $\chi(0)=0$，$t\ge1$ 时 $\theta_\chi(t)$ 由 $C e^{-ct}$ 支配（$c>0$），可由抽出高斯衰减的一半、余下对全部整数求和得到。不论 $\theta_{\bar\chi}$ 还是 $\theta_\chi$ 都有这项大时间界。利用（46.4），在 $0<t\le1$ 时有
$$
|\theta_\chi(t)|\le C t^{-1/2-\epsilon}e^{-c/t}.
$$
对于任何复 $s$ 的紧集，积分核绝对值在两个端点均被某个实幂乘指数衰减函数支配；对 $s$ 求导引入的 $\log t$ 的任意有限幂也不会破坏可积性。因此（46.7）左边在整个复平面上定义整函数，并在原绝对收敛半平面与 $\Lambda$ 相同，这提供了整延拓。

最后在（46.7）左边用（46.4）代换，
$$
\Lambda(s,\chi)=\frac{W(\chi)}2
\int_0^\infty\theta_{\overline\chi}(1/t)
t^{(s+\epsilon)/2-1-1/2-\epsilon}\,dt .
$$
令 $u=1/t$，调整积分方向，幂指数变为 $(1-s+\epsilon)/2-1$，积分正是 $\Lambda(1-s,\overline\chi)$。由两个端点的绝对收敛界，此换元对全部 $s$ 成立，证明函数方程。

从定理 46.1 还知 $W(\chi)W(\overline\chi)=1$，因为分子为 $\chi(-1)|\tau(\chi)|^2=(-1)^\epsilon N$，分母为 $\mathrm i^{2\epsilon}N=(-1)^\epsilon N$。所以把（46.6）连续施加两次确实还原原函数，没有不一致的相位。本章不包括平凡角色的极点分析，也不将非本原角色未经修正地代入这条本原函数方程。

## 46.4 两个最小的角色例子

模三的非平凡角色 $\chi_3$ 满足 $\chi_3(1)=1,\chi_3(2)=-1$，其原始性来自模三唯一真因子为一且角色非平凡。$\chi_3(-1)=-1$，故 $\epsilon=1$。直接算
$$
\tau(\chi_3)=e^{2\pi\mathrm i/3}-e^{4\pi\mathrm i/3}
=\mathrm i\sqrt3,\quad W(\chi_3)=1.
$$
$\chi_3=\bar\chi_3$，所以完备函数具有 $\Lambda(s,\chi_3)=\Lambda(1-s,\chi_3)$。Gamma 因子参数是 $(s+1)/2$，不是 $s/2$。

模五由二生成单位群，令 $\chi_5(2)=-1$ 的非平凡二次角色，它取值 $1,-1,-1,1$。其奇偶性为偶（$\chi_5(-1)=1$）。将 Gauss 和的共轭配对合并得到
$$
\tau(\chi_5)=2\cos(2\pi/5)-2\cos(4\pi/5).
$$
它为正实数，且已知模长 $\sqrt5$，所以值为 $\sqrt5$，$W(\chi_5)=1$。这一次 Gamma 参数是 $s/2$。两个实际算出的相位均为一，但一般复角色的 $W(\chi)$ 不必为一。

可参考 [Gamma 函数与 Dirichlet 角色的 Fourier–theta 变换讲义](https://mathweb.ucsd.edu/~ebelmont/gamma-notes.pdf)。以上对本原角色的 Gauss 和、theta 变换和完备函数方程均已直接证明；与第四十五章的局部 Euler 因子一起构成经典一维情形的解析与算术桥梁。它没有把这些一维计算当作一般自守表示存在性、互反律或高秩函数方程的证明。

## 习题

<div data-mb-exercise="ch46-ex01">

模四角色 $\chi(1)=1,\chi(3)=-1$，其余剩余类为零。证明本原性，并计算 $\epsilon,\tau(\chi),W(\chi)$。写出完备函数的函数方程。

</div>

<div data-mb-exercise="ch46-ex02">

考虑模六的非平凡角色 $\chi(1)=1,\chi(5)=-1$，其余剩余类为零。说明它为何非本原，显式计算 $\tau(\chi)$ 和 $\tau_2(\chi)$，验证不能不加条件地使用（46.1）。

</div>

<div data-mb-exercise="ch46-ex03">

在 $\epsilon=1$ 时，从普通 Gaussian Fourier 变换逐步推出（46.3）。特别核对符号 $\mathrm i^{-1}$ 及 $N/t$ 的幂次。

</div>

<div data-mb-exercise="ch46-ex04">

用（46.7）的积分表达式直接证明，对模三非平凡角色，$\Lambda'(1/2,\chi_3)=0$。是否需要假设其 $\Lambda(1/2,\chi_3)$ 非零？说明理由。

</div>

<div data-mb-exercise="ch46-ex05">

对任意奇的本原角色，在 theta 变换经 Mellin 积分后详细写出换元 $u=1/t$ 的幂指数，并说明若改用 $\Gamma(s/2)$ 作为 Gamma 因子，为什么原来的推导不再直接给同一个对称函数方程。

</div>
