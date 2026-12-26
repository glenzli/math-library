# 第三章　怎样从平均值恢复部分和

把几何折扣放缓时，仍有许多位置的权重很小。就算折扣平均已经稳定，原部分和也可能在相邻位置来回跳，使两种读数给出不同的信息。反过来，如果在平均主要读取的那段位置里，累积的改变可以逐步控制，就能用平均值估计某一个实际的部分和。本章给出两种精确的恢复条件。对 Abel 求和，用逐项小到 $o(1/n)$ 的级数项控制折扣前后的误差。对等权平均，只要部分和每一步的下降有统一的速度约束，就可以通过前后两个窗口把单点读数夹出来。

## 把折扣参数同截断位置配对

沿用第二章的记号 $s_N=\sum_{n=0}^N b_n$ 与 $F(r)=\sum_{n\ge0}b_n r^n$，其中 $b_n$ 为实数。

<a id="tauber-abel-recovery"></a>

**定理 3.1（Tauber 恢复）。** 设 $\sum_{n\ge0}b_n$ Abel 可和为 $L\in\mathbb R$。若 $n|b_n|\to0$，则部分和 $s_N\to L$。

**证明。** 对 $N\ge1$，令 $r_N=e^{-1/N}$。指数因子此时在 $N$ 的尺度上发生实质变化。比较 $s_N$ 和 $F(r_N)$，得到

$$
s_N-F(r_N)=\sum_{n=0}^N b_n(1-e^{-n/N})-\sum_{n>N} b_n e^{-n/N}.
\tag{3.1}
$$

右边的无限和绝对收敛。事实上，$n|b_n|\to0$ 使 $(b_n)$ 有界，而 $r_N<1$。给定 $\epsilon>0$，取 $K\ge1$ 使 $n|b_n|\le\epsilon$ 对 $n\ge K$ 成立。对 $K\le n\le N$，有 $1-e^{-n/N}\le n/N$，所以第一和中的这段至多贡献 $\epsilon$。其中 $0\le n<K$ 的有限项之和趋于零。

对 $n>N$ 使用同一项估计，并利用 $t\mapsto e^{-t/N}/t$ 对 $t>0$ 递减。对 $N\ge K$，

$$
\sum_{n>N}|b_n| e^{-n/N}
\le \epsilon\int_N^\infty\frac{e^{-t/N}}{t}\,dt
=\epsilon\int_1^\infty\frac{e^{-u}}{u}\,du
\le \epsilon e^{-1}.
$$

所以 $\limsup_N|s_N-F(r_N)|\le(1+e^{-1})\epsilon$。让 $\epsilon\downarrow0$，再应用 $F(r_N)\to L$ 即得 $s_N\to L$。

## 用前后两个窗口控制单点

对 Cesàro 方法可以直接比较有限窗口。写 $\sigma_N=(N+1)^{-1}\sum_{k=0}^N s_k$。若 $\sigma_N\to L$，那么从 $s_{n+1}$ 到 $s_{\lfloor\lambda n\rfloor}$ 的平均也趋于 $L$，其中比例 $\lambda>1$ 固定。原因是该窗口的和由两个初段和相减，而窗口长度同 $n$ 成固定比例。前置窗口也有相同性质。

<a id="cesaro-one-sided-recovery"></a>

**定理 3.2（Cesàro 可和的单侧恢复）。** 设 $\sigma_N\to L$，且存在 $C\ge0$，使 $n b_n\ge-C$ 对所有 $n\ge1$ 成立。则 $s_N\to L$。

**证明。** 固定 $\lambda>1$，对充分大的 $n$ 令 $m=\lfloor\lambda n\rfloor>n$ 及 $\ell=\lfloor n/\lambda\rfloor<n$。两个窗口的平均为

$$
U_n=\frac{(m+1)\sigma_m-(n+1)\sigma_n}{m-n},
\qquad
V_n=\frac{(n+1)\sigma_n-(\ell+1)\sigma_\ell}{n-\ell}.
$$

两式中系数之差均为一，每个系数在固定 $\lambda$ 下有界，故 $U_n,V_n$ 都趋于 $L$。

对 $n<k\le m$，逐步相加 $b_j\ge -C/j$，再用 $\sum_{j=n+1}^k 1/j\le\log(k/n)$，得到 $s_k\ge s_n-C\log\lambda$。取后置窗口平均即得 $s_n\le U_n+C\log\lambda$。对 $\ell<k\le n$，从 $k$ 加到 $n$ 得 $s_n\ge s_k-C\log\lambda$，其中用到 $k>n/\lambda$。取前置窗口平均，得到

$$
V_n-C\log\lambda\le s_n\le U_n+C\log\lambda .
$$

取上下极限，然后让 $\lambda\downarrow1$，得到 $s_n\to L$。

**例题 3.3（一项下滑约束能带来什么）。** 若 $n b_n\ge-3$ 且 $(C,1)$ 和为 $2$，取 $\lambda=11/10$。上述窗口估计给出

$$
2-3\log(11/10)\le\liminf_n s_n
\le\limsup_n s_n\le 2+3\log(11/10).
$$

这里 $3\log(11/10)<3/10$。把比例进一步取到接近一，误差界就可以任意缩小。这个论证允许某些单步增加大于下降上界。

**反例 3.4（跳变可以绕过两种恢复）。** 若 $s_n=(-1)^n$，则等权平均趋于零，由第二章的包含关系 Abel 和也是零，原部分和始终交替。对 $n\ge1$，$b_n=2(-1)^n$，因此 $n|b_n|$ 不趋于零，且 $n b_n$ 在奇数位置上没有下界。这组明确的失败条件让两条恢复定理都不会给出错误的收敛判断。

## 习题

<div data-mb-exercise="ch03-ex01">

**3.1** 从 $F(r)=(1-r)\log(1-r)$ 的幂级数展开读出 $b_0,b_1$ 及 $n\ge2$ 的一般项。求 Abel 和，用定理 3.1 恢复通常和，再用裂项求和核对。

</div>

<div data-mb-exercise="ch03-ex02">

**3.2** 给定 $K\ge1$ 和 $\epsilon>0$，若 $n|b_n|\le\epsilon$ 对 $n\ge K$ 成立，用 (3.1) 证明对 $N\ge K$ 有

$$
|s_N-F(e^{-1/N})|
\le \frac{1}{N}\sum_{1\le n<K} n|b_n|+(1+e^{-1})\epsilon.
$$

指出右端两部分分别来自哪些项。

</div>

<div data-mb-exercise="ch03-ex03">

**3.3** 设 $s_n=L+(-1)^n/(n+1)^\alpha$，其中 $L\in\mathbb R,\ \alpha>0$，并取 $b_0=s_0$、$b_n=s_n-s_{n-1}$ 当 $n\ge1$。判断何时满足定理 3.1 的小项假设，何时满足定理 3.2 的单侧下界。求两种平均的极限。

</div>

<div data-mb-exercise="ch03-ex04">

**3.4** 把定理 3.2 的条件改为存在 $C\ge0$ 使所有 $n\ge1$ 满足 $n b_n\le C$。其余条件不变。证明仍有 $s_n\to L$。

</div>

<div data-mb-exercise="ch03-ex05">

**3.5** 证明对每个 $N\ge0$ 都有

$$
s_N-\sigma_N=\frac{1}{N+1}\sum_{n=1}^N n b_n.
$$

由此证明当 $n b_n\to d\in\mathbb R$ 时，若 $\sigma_N$ 有有限极限 $L$，则 $s_N$ 收敛并且事实上 $d=0$。

</div>
