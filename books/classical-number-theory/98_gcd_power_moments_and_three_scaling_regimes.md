# 第九十八章　最大公约数的幂平均：一阶为什么正好长出对数

从 $1$ 到 $N$ 独立选两个整数，互素的概率随 $N$ 增大趋于一个正常数。但这并不意味着最大公约数的期望保持有界：较少出现的大公约数可以承担很大权重。让权重变成 $g^t$ 时，$t=1$ 恰是一个转折点。要分辨三个尺度，先把乘积看成公共除数的贡献，在高阶情形再改为按互素方向计数。

## 98.1 公共除数与可绝对重排的级数

对整数 $N\ge1$ 和实数 $t>0$，记
$$
 T_t(N)=\sum_{1\le a,b\le N}\gcd(a,b)^t,
 \qquad M_t(N)=\frac{T_t(N)}{N^2}.
$$
由[上一章](97_gcd_matrices_and_divisor_incidence.md)的 (97.3)，$g^t=\sum_{d\mid g}J_t(d)$。同一 $d$ 可以整除 $\lfloor N/d\rfloor$ 个输入，故交换有限求和有
$$
 T_t(N)=\sum_{d\le N}J_t(d)\left\lfloor\frac Nd\right\rfloor^2.
 \tag{98.1}
$$
后面会用到如下级数恒等式：若 $t>0$、$\alpha>1+t$，则
$$
 \sum_{d\ge1}\frac{J_t(d)}{d^\alpha}
 =\frac{\zeta(\alpha-t)}{\zeta(\alpha)}.
 \tag{98.2}
$$
确切地说，将 $J_t(d)=\sum_{uv=d}u^t\mu(v)$ 展开，绝对值级数由 $\zeta(\alpha-t)\zeta(\alpha)$ 控制，于是原式是 $\zeta(\alpha-t)\sum_{v\ge1}\mu(v)/v^\alpha$。后者的第二因子为 $1/\zeta(\alpha)$，因为乘以 $\zeta(\alpha)$ 后的绝对重排给出系数 $\sum_{v\mid n}\mu(v)$，只在 $n=1$ 时为一。这里 $\zeta(u)=\sum_{n\ge1}n^{-u}$ 对 $u>1$ 定义。

## 98.2 低阶幂平均与临界幂平均

**定理 98.1（低阶和临界阶）。** 若 $0<t<1$，则
$$
 M_t(N)\longrightarrow\frac{\zeta(2-t)}{\zeta(2)}.
 \tag{98.3}
$$
对 $t=1$，则有
$$
 M_1(N)=\frac1{\zeta(2)}\log N+O(1)
 \qquad(N\to\infty),
 \tag{98.4}
$$
其中对数为自然对数。

**证明。** 在 (98.1) 中除以 $N^2$。对固定 $d$，其项趋向 $J_t(d)/d^2$；所有 $N$ 的项均介于零与此上界之间（把 $d>N$ 时的项记为零）。当 $0<t<1$，(98.2) 在 $\alpha=2$ 给出这个上界级数的收敛及其值，所以由统一尾项控制可逐项取极限。

当 $t=1$，$J_1=\varphi$。利用对 $x\ge0$ 有 $0\le x^2-\lfloor x\rfloor^2\le 2x$，得
$$
 M_1(N)=\sum_{d\le N}\frac{\varphi(d)}{d^2}+O(1),
$$
因为误差至多 $\frac{2}{N}\sum_{d\le N}\varphi(d)/d\le2$。由 $\varphi(d)=\sum_{uv=d}u\mu(v)$，令 $H_j=\sum_{a=1}^j1/a$，
$$
 \sum_{d\le N}\frac{\varphi(d)}{d^2}
 =\sum_{v\le N}\frac{\mu(v)}{v^2}H_{\lfloor N/v\rfloor}.
$$
积分比较给 $H_{\lfloor x\rfloor}=\log x+O(1)$，对 $x\ge1$ 的误差有统一界（$\lfloor x\rfloor\ge x/2$）。代入后，$-\log v$ 和 $O(1)$ 部分的绝对值之和被 $\sum_v(1+\log v)/v^2$ 控制；$\log N$ 的系数可由截断扩成全和，因为尾部误差至多 $(\log N)\sum_{v>N}v^{-2}\le\log N/N$。该系数为 $1/\zeta(2)$，于是得到 (98.4)。证毕。

关键是模数 $d$ 增加时的累积误差。正好在 $t=1$，除数权重平均留下一个调和和；而取整所贡献的误差仍只在常数量级。

## 98.3 高阶幂平均：按互素方向计数

**定理 98.2（高阶尺度）。** 对每个固定实数 $t>1$，
$$
 \frac{T_t(N)}{N^{t+1}}\longrightarrow
 \frac1{t+1}\left(2\frac{\zeta(t)}{\zeta(t+1)}-1\right).
 \tag{98.5}
$$

**证明。** 把 $(a,b)$ 唯一写成 $(gu,gv)$，其中 $g=\gcd(a,b)$、$\gcd(u,v)=1$。若 $j=\max(u,v)$，则 $1\le g\le \lfloor N/j\rfloor$。记 $U_j$ 为最大坐标为 $j$ 的正互素整数对个数。$U_1=1$；若 $j\ge2$，有第一坐标或第二坐标为 $j$ 两种互斥情况，每种恰有 $\varphi(j)$ 个（两坐标同为 $j$ 时不互素）。因此
$$
 T_t(N)=\sum_{j\le N}U_j\sum_{g\le N/j}g^t,
 \qquad U_j=2\varphi(j)\quad(j\ge2).
$$
由单调函数的积分比较，$x^{-t-1}\sum_{g\le x}g^t\to 1/(t+1)$ 当 $x\to\infty$：取 $m=\lfloor x\rfloor$，上下用从零到 $m$、从一到 $m+1$ 的 $y^t$ 积分夹逼，再用 $m/x\to1$。而任意 $x\ge0$ 时，$\sum_{g\le x}g^t\le x^{t+1}$（$x<1$ 时为空和）。所以除以 $N^{t+1}$ 后，第 $j$ 项由 $U_j/j^{t+1}$ 控制，固定 $j$ 时趋于 $U_j/[(t+1)j^{t+1}]$。因 $U_j\le2j$，该控制级数对 $t>1$ 可求和，故可逐项取极限。

最后由 (98.2) 用 $J_1=\varphi$ 并取 $\alpha=t+1$，得到 $\sum_{j\ge1}\varphi(j)/j^{t+1}=\zeta(t)/\zeta(t+1)$。在 $j=1$ 处，$U_1=1$ 比 $2\varphi(1)$ 少一，故常数中须减一。证毕。

例如 $t=2$ 时，$T_2(N)/N^3$ 趋于 $(2\zeta(2)/\zeta(3)-1)/3$。只取对角线 $a=b$ 时，$N^{-3}\sum_{a\le N}a^2\to1/3$。因为 $\zeta(2)>\zeta(3)$，全部极限大于 $1/3$：大公约数主导了这个尺度，但对角线不是唯一贡献，较短的非对角互素方向也要计入。

## 习题

<div data-mb-exercise="ch98-ex01">

用 (98.1) 算出 $T_1(4)$，然后数出 $1\le a,b\le4$ 的各个最大公约数出现几次，做一次不经 Jordan 权重的核对。

</div>

<div data-mb-exercise="ch98-ex02">

设 $g\ge1$ 为固定整数。证明在前 $N$ 个正整数中均匀独立选取一对时，最大公约数等于 $g$ 的概率趋于 $1/(\zeta(2)g^2)$。提示：对两个缩小后的数，用 $\sum_{d\mid\gcd(a,b)}\mu(d)$ 作为互素指示。

</div>

<div data-mb-exercise="ch98-ex03">

用上一题重证对所有实数 $t<1$（含 $t=0$ 和负值），最大公约数的 $t$ 次幂平均趋于 $\zeta(2-t)/\zeta(2)$。要求写出尾项的统一控制，并解释为何同一个控制无法用于 $t=1$。

</div>

<div data-mb-exercise="ch98-ex04">

对固定 $t>1$，只保留互素方向满足 $\max(u,v)=1$ 或二的项，计算它们对 $T_t(N)/N^{t+1}$ 的共同极限。严格证明它大于仅用对角线得到的极限，又小于 (98.5) 的完整极限。

</div>

<div data-mb-exercise="ch98-ex05">

固定正整数 $D$。对 $t=1$，证明仅统计 $\gcd(a,b)>D$ 的加权平均仍有同一个对数主项。对 $t>1$，证明相同截法下、用 $N^{t+1}$ 归一化时，极限仍为 (98.5)。说明固定阈值不能捕捉高阶矩的主贡献。

</div>
