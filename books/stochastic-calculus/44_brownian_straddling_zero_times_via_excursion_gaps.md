# 第四十四章　看着一段没碰零的布朗路径，前后两个零点在哪里

在一个固定时刻看布朗运动，几乎必然恰好落在两次碰零之间。但这段空隙不是等概率从所有离零游程里抽来：大的游程更容易罩住指定时刻。直接推向前与向后看似困难，换用局部时刻度后，每个离零空隙是一跳；只要找出跨过指定时刻的那一跳，就能一起算出它的左端与右端。

## 44.1　零集以外的空隙是逆局部时的跳

令 $B$ 是从零开始的标准布朗运动，以 Tanaka 公式约定在零点的局部时 $L$。设 $T_\ell=\inf\{s\ge0:L_s>\ell\}$。由[第二十三章](23_inverse_brownian_local_time_and_stable_subordinator.md)，$T$ 是由 Poisson 跳组成的非减过程，其跳强度为

$$
d\ell\,\nu(dx),\qquad \nu(dx)=\frac{dx}{\sqrt{2\pi}\,x^{3/2}},\quad x>0.
$$

为了把跳与零集对应起来，不只需要知道 $L$ 只在零点增长，还要知道每个零点都在 $dL$ 的支撑内。对任意有理端点开区间，若从左端首次碰零严格早于右端，则强 Markov 性使之后在任一确定正长的区间上局部时增量几乎必然正：从零开始的局部时在正时间内与布朗最大值同分布，后者为零的概率是零。取可数多个有理时间长度，再取可数多个有理区间，得每个含零点的开区间都真有局部时增长。原点可由正时间趋近处理。故 $L$ 的非平凡平段内部恰是零集补集的各开游程区间，跳的两端 $T_{\ell-},T_\ell$ 对应一段游程的前、后零点。

固定 $t>0$，写

$$
G_t=\sup\{s\le t:B_s=0\},\qquad D_t=\inf\{s\ge t:B_s=0\}.
$$

因为 $B_t$ 有连续高斯密度，$B_t\ne0$ 几乎处处；因布朗运动常返，$D_t$ 有限。于是几乎处处存在唯一一跳使 $T_{\ell-}<t<T_\ell$，它的两端就是 $(G_t,D_t)$。

## 44.2　跨过 $t$ 的一跳，强度取决于左端曾经走过哪里

定义逆时钟的势测度 $U(dg)=\int_0^\infty\Pr(T_\ell\in dg)\,d\ell$。固定 $\ell>0$ 时，$T_\ell$ 同布朗首次到达 $\ell$ 的时间分布。反射原理给 $\Pr(T_\ell\le g)=2[1-\Phi(\ell/\sqrt g)]$，对 $g$ 求导再对 $\ell$ 积分，得到

$$
U(dg)=\left[\int_0^\infty
\frac{\ell}{\sqrt{2\pi}\,g^{3/2}}e^{-\ell^2/(2g)}\,d\ell\right]dg
=\frac{dg}{\sqrt{2\pi g}}.
$$

对任意非负可测函数 $f(g,d)$，将 $f(G_t,D_t)$ 写成对所有跳的求和，每个跳只在自己跨过 $t$ 时贡献。Poisson 补偿公式用到的被积函数依赖跳前 $T_{\ell-}$ 与候选跳长 $x$，于是

$$
\mathbb E f(G_t,D_t)
=\int_0^t U(dg)\int_{x>t-g} f(g,g+x)\,\nu(dx).
$$

在按 $d\ell$ 对期望积分时，$T_{\ell-}$ 和 $T_\ell$ 对固定 $\ell$ 几乎处处相同。换元 $d=g+x$ 后得到联合密度

$$
\Pr(G_t\in dg,\ D_t\in dd)
=\frac{1}{2\pi\sqrt g\,(d-g)^{3/2}}\,dg\,dd,\qquad 0<g<t<d.
$$

不是每个跳都用同一个概率入样，而是跳长必须越过剩下的缺口 $t-g$。这个截断正是固定时钟观察对较长游程的选择效应。

## 44.3　最后零点的弧正弦律，与下一零点长尾同时出现

对 $d$ 从 $t$ 积到无穷，得

$$
p_{G_t}(g)=\frac{1}{\pi\sqrt{g(t-g)}},\qquad0<g<t.
$$

因此 $G_t/t$ 是 $\operatorname{Beta}(1/2,1/2)$，累计概率为 $(2/\pi)\arcsin\sqrt{x}$，$0\le x\le1$。这条弧正弦律说的是最后碰零的那一刻；[正半轴占用时长](26_brownian_positive_occupation_and_arcsine_law.md)恰好同分布，却是另一个路径函数，不可把两个随机变量逐路径等同。

已知最后零点 $g$，记年龄 $a=t-g$，余下等待 $R=D_t-t$。联合密度除以 $G_t$ 的边缘，或直接把跳长律截在 $x>a$，给出

$$
\Pr(R>r\mid G_t=g)=\sqrt{\frac{a}{a+r}},\qquad r\ge0.
$$

即便当前这段游程的年龄明确，下一次碰零的条件均值仍为无穷。正、反两个方向的等待并不对称：年龄受从零开始的固定观察时刻界定，而余量还可向以后无界延伸。

## 习题

<div data-mb-exercise="ch44-ex01">

用 $T_\ell$ 的 Laplace 指数 $\sqrt{2s}$ 计算势测度 $U$ 的 Laplace 变换，并检查第 44.2 节算出的密度确实拥有这个变换。

</div>

<div data-mb-exercise="ch44-ex02">

由 $G_t/t$ 的弧正弦密度计算 $\mathbb E G_t$ 与 $\operatorname{Var}(G_t)$，并求 $\Pr(G_t\le t/4)$。

</div>

<div data-mb-exercise="ch44-ex03">

将联合密度按照 $g$ 积掉，求 $D_t$ 的边缘密度，并说明 $t/D_t$ 服从什么分布。

</div>

<div data-mb-exercise="ch44-ex04">

求 $\Pr(D_t>t+h)$，其中 $h>0$，写成弧正弦函数；计算其随 $h\to\infty$ 的首项，检查与余量均值发散是否一致。

</div>

<div data-mb-exercise="ch44-ex05">

求比例 $(t-G_t)/(D_t-G_t)$ 的分布及期望。这个比例与 $G_t$ 是否独立？

</div>
