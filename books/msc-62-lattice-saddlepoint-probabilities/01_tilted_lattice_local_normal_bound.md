# 第一章　把罕见的格点搬到新分布的中心

掷许多次有偏硬币，要算恰好一半为正面的概率，可以先找出概率随次数衰减的指数速度。不过，“一半附近”与“恰好一半”还差着一个尺度。把硬币的概率重新加权，使一半成为新分布的平均值，就可以把这个罕见格点变成一个中心格点。接下来需要估计中心周围每一个格点的概率，并查明支撑集合为何会改变近似中的常数。

## 1.1　指数倾斜与目标均值

设 $X$ 的支撑 $\mathcal A\subset\mathbb Z$ 有限且至少有两个点，$p(x)>0$ 对 $x\in\mathcal A$。本章假设整数差 $\{x-y:x,y\in\mathcal A\}$ 的最大公因数为 $1$，称支撑的跨度为一。记 $x_-=\min\mathcal A$、$x_+=\max\mathcal A$，并令 $S_n=X_1+\cdots+X_n$，其中各 $X_i$ 独立同分布。对 $t\in\mathbb R$ 定义

$$
M(t)=\sum_{x\in\mathcal A}p(x)e^{tx},\qquad
\kappa(t)=\log M(t),\qquad
p_t(x)=p(x)e^{tx-\kappa(t)}.
$$

以 $\mathbb P_t$ 表示各读数独立、单项服从 $p_t$ 的乘积律。$p_t$ 总和为一，且保留原支撑。有限求和的求导给出

$$
m(t)=\kappa'(t)=\mathbb E_t X,\qquad
v(t)=\kappa''(t)=\mathbb E_t(X-m(t))^2>0.
$$

均值函数严格递增。在 $t\to\infty$ 时，将分子和分母同时除以 $e^{t x_+}$，支撑里的其他项全趋于零，所以 $m(t)\to x_+$。同理 $t\to-\infty$ 时 $m(t)\to x_-$。因此对任意 $a\in(x_-,x_+)$，唯一的 $t=t(a)$ 满足 $m(t)=a$。记

$$
I(a)=t(a)a-\kappa(t(a)).
$$

这个值也等于 $\sup_{s\in\mathbb R}(sa-\kappa(s))$，因为括号中的函数导数是 $a-m(s)$，在唯一的零点前正后负。由 $m'(t)=v(t)>0$，逆函数可微，且 $I'(a)=t(a)$、$I''(a)=1/v(t(a))$。

对每个整数 $k$，在事件 $S_n=k$ 上，原概率与倾斜概率的逐配置比例相同。对这些配置求和，得到

$$
\mathbb P(S_n=k)=e^{-tk+n\kappa(t)}\,\mathbb P_t(S_n=k).
$$

若取 $t=t(k/n)$，就把待估格点搬到了倾斜均值 $nm(t)=k$。这是等式。剩下的问题是控制倾斜后的单点概率和误差。

## 1.2　Fourier 反演中的小弧与大弧

令 $u\in\mathbb R$，定义中心化特征函数 $\psi_t(u)=\mathbb E_t e^{iu(X-m(t))}$，其中 $i^2=-1$。对整数 $k$，

$$
\mathbb P_t(S_n=k)=\frac1{2\pi}\int_{-\pi}^{\pi}
     e^{-iu(k-nm(t))}\psi_t(u)^n\,du.
$$

为证此式，可先把相因子并回 $e^{iu(S_n-k)}$，利用独立性把和的特征函数写成幂。对整数 $\ell$，$(2\pi)^{-1}\int_{-\pi}^{\pi}e^{iu\ell}\,du$ 在 $\ell=0$ 时为一，其余为零。在有限个可能的 $S_n$ 上换序，即得到反演式。

若 $|\psi_t(u)|=1$，单位圆上的各 $e^{iux}$ 必须相同，因为每个 $p_t(x)>0$，而严格不同的单位复数作正权平均时模长小于一。于是对全部支撑差 $x-y$，都有 $u(x-y)\in2\pi\mathbb Z$。跨度为一意味着某个整数线性组合的支撑差等于 $1$，故 $u$ 是 $2\pi$ 的整数倍。特别地，在 $[-\pi,\pi]$ 内只有 $u=0$ 会让模长达到一。

固定非空紧区间 $K\subset\mathbb R$ 作为倾斜参数的范围，置 $D=x_+-x_-\ge1$、$\delta=1/D$、$v_*=\min_{t\in K}v(t)>0$。大弧上取

$$
\rho=\max_{\substack{t\in K\\\delta\le |u|\le\pi}}|\psi_t(u)|<1.
$$

严格不等式来自前述跨度判据与连续函数在紧集上取最大值。小弧上，令 $X'$ 是 $X$ 在 $\mathbb P_t$ 下的独立拷贝。则 $|\psi_t(u)|^2=\mathbb E_t\cos(u(X-X'))$。当 $|u|\le\delta$，有 $|u(X-X')|\le1$。由余弦展开，$1-\cos w\ge w^2/4$ 对 $|w|\le1$ 成立。因此

$$
1-|\psi_t(u)|^2\ge \tfrac14 u^2\mathbb E_t(X-X')^2
=\tfrac12 v(t)u^2,\qquad
|\psi_t(u)|\le e^{-v_*u^2/4}.
$$

这里取平方根并使用 $1-z\le e^{-z}$，所以衰减界对整个紧倾斜区间有效。

## 1.3　所有格点上的有限样本误差

**定理（均匀局部正态近似）。** 按上一节的记号，设 $b=v_*/8$ 与 $B_D=7D^3/24$，并取

$$
C_K=\frac{B_D}{2\pi b^2}+\frac{\rho}{(1-\rho)^2}+\frac{1}{\pi v_*\delta}.
$$

则对所有 $n\ge2$、$t\in K$ 和 $k\in\mathbb Z$，有

$$
\left|\mathbb P_t(S_n=k)
-\frac{1}{\sqrt{2\pi n v(t)}}
    \exp\!\left(-\frac{(k-nm(t))^2}{2n v(t)}\right)\right|
\le\frac{C_K}{n}.
$$

**证明。** 令 $g_t(u)=e^{-v(t)u^2/2}$。对实 $y$，$e^{iy}$ 的二阶展开余项至多为 $|y|^3/6$，因为沿实线的三阶导数模长为一。把 $y=u(X-m(t))$ 代入并取期望，线性项为零，且 $|X-m(t)|\le D$，于是

$$
|\psi_t(u)-1+v(t)u^2/2|\le D^3|u|^3/6.
$$

对 $g_t$ 使用 $|e^{-z}-1+z|\le z^2/2$（$z\ge0$），并由 $v(t)\le D^2$ 与 $|u|\le1/D$，得 $|g_t(u)-1+v(t)u^2/2|\le D^3|u|^3/8$。因此在小弧上，$|\psi_t-g_t|\le B_D|u|^3$。两者的模都至多为 $e^{-v_*u^2/4}$。展开两幂之差为 $n$ 项，利用 $n-1\ge n/2$，得到

$$
|\psi_t(u)^n-g_t(u)^n|\le n B_D |u|^3 e^{-bn u^2}.
$$

对整条实线积分，这个上界的积分是 $B_D/(b^2n)$，由 $u^2$ 换元即可算出。在大弧上，原反演的剩余绝对值至多为 $2\pi\rho^n$。乘上 $1/(2\pi)$ 后，用 $n\rho^n\le\sum_{j\ge1}j\rho^j=\rho/(1-\rho)^2$，得到定理常数的第二项。高斯积分在 $|u|>\delta$ 的尾部可用

$$
2\int_\delta^\infty e^{-n v_* u^2/2}\,du
\le \frac{2}{n v_*\delta}\,e^{-n v_*\delta^2/2}
$$

控制，方法是在被积式中乘上 $u/\delta\ge1$ 后积分。原相因子模长为一，所以这些界均与 $k$ 无关。

最后，在整条实线上反演 $e^{-n v(t)u^2/2}$ 得到定理中的高斯项。确切地说，对 $F(y)=\int_{\mathbb R}e^{-w^2/2}e^{-iyw}\,dw$，可在可积界 $|w|e^{-w^2/2}$ 下求导，再分部积分得到 $F'(y)=-yF(y)$。由高斯积分 $F(0)=\sqrt{2\pi}$ 得 $F(y)=\sqrt{2\pi}e^{-y^2/2}$。用 $w=u\sqrt{nv(t)}$ 换元即得所需反演。三段误差相加后乘 $1/(2\pi)$，归并为 $C_K/n$。$\square$

## 1.4　代回原分布

令整数 $k_n$ 满足 $a_n=k_n/n$ 落在 $(x_-,x_+)$ 的一个紧区间内。取 $t_n=t(a_n)$，参数也落在紧区间。此时局部近似的指数恰为零，倾斜点概率为 $(2\pi n v(t_n))^{-1/2}+O(n^{-1})$。由于 $v(t_n)$ 有正的下界与有限上界，代回换测度得到一致的相对近似

$$
\mathbb P(S_n=k_n)=
\frac{e^{-n I(a_n)}}{\sqrt{2\pi n v(t_n)}}\bigl(1+O(n^{-1/2})\bigr).
$$

例如在 $-1,0,1$ 三点分别赋权 $1/4,1/2,1/4$。在 $t=\log3$ 时，$M(t)=4/3$，倾斜概率为 $1/16,6/16,9/16$，均值为 $1/2$、方差为 $3/8$。对偶数 $n$，公式给出

$$
\mathbb P(S_n=n/2)=
\frac{\exp[-n(\tfrac12\log3-\log(4/3))]}{\sqrt{3\pi n/4}}
\bigl(1+O(n^{-1/2})\bigr).
$$

这给出了一个特定格点的质量。要求从此格点起的整个右尾时，还要计入后续格点。下一章用同一个均匀误差界处理这些邻点，再把它们的权重求和。

## 习题

<div data-mb-exercise="saddle-ch01-ex01">

**习题 1.1（跨度取决于差的公因数）**　比较支撑 $\{1,4,6\}$ 与 $\{1,4,7\}$，每个点均赋正概率。求两者跨度，求各特征函数在 $[-\pi,\pi]$ 内模长等于一的位置。说明第二个模型中哪些 $S_n$ 的整数值即使位于最小值与最大值之间也必然不可取。

</div>

<div data-mb-exercise="saddle-ch01-ex02">

**习题 1.2（把三分之一的硬币倾到一半）**　令 $X$ 服从参数 $1/3$ 的 Bernoulli 分布。求倾斜均值 $a=1/2$ 所对应的 $t,v,I(a)$。对偶数 $n$ 写出原概率 $\mathbb P(S_n=n/2)$ 的局部近似，并用二项分布的精确式核对换测度因子。

</div>

<div data-mb-exercise="saddle-ch01-ex03">

**习题 1.3（大弧常数也可以算出来）**　令原分布是公平 Bernoulli，$K=[-\log3,\log3]$。求 $D,\delta,v_*$，化简 $|\psi_t(u)|^2$，并给出本例大弧的精确最大模长 $\rho$。

</div>

<div data-mb-exercise="saddle-ch01-ex04">

**习题 1.4（相差一个根号尺度的局部质量）**　取 $t_n\to t$ 与固定实数 $c$。令 $k_n=\lfloor n m(t_n)+c\sqrt n\rfloor$ 和 $\ell_n=\lfloor n m(t_n)\rfloor$。求 $\sqrt n\,\mathbb P_{t_n}(S_n=k_n)$ 及 $\mathbb P_{t_n}(S_n=k_n)/\mathbb P_{t_n}(S_n=\ell_n)$ 的极限。

</div>

<div data-mb-exercise="saddle-ch01-ex05">

**习题 1.5（逼近端点时倾斜不再紧）**　令 $X$ 服从参数 $p\in(0,1)$ 的 Bernoulli 分布。对 $n\ge2$ 用倾斜令均值为 $a_n=(n-1)/n$。求 $t_n$ 和倾斜后恰有 $n-1$ 次成功的概率极限。将其与把高斯中心项机械延伸到该处所得的极限比较。

</div>
