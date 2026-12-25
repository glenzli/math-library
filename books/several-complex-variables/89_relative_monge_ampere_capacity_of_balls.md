# 第八十九章　相对 Monge–Ampère 容量与同心球公式

普通体积只计算集合占据多少实空间，并不区分多重次调和函数在其上能够集中多少曲率。利用连续势的 Monge–Ampère 测度，可以定义一个依赖于外部域的容量：将所有允许的势限制在同一值域，比较它们在给定集合上产生的最大质量。对于同心球，这一定义有一条精确的对数公式，和欧式体积的幂律非常不同。下面用一个在内球保持常数、外侧按对数上升的势精确求得这条公式。

## 89.1　连续势定义的相对容量

设 $D\subset\mathbb C^n$ 有界，$\mathcal P(D)$ 是在 $D$ 内连续且取值于 $[-1,0]$ 的 psh 函数族。对 Borel 集 $E\subset D$ 定义
$$
        C_D(E)=\sup_{v\in\mathcal P(D)}\mathrm{MA}(v)(E).
\tag{89.1}
$$
这里始终采用 (84.1) 的归一化，且只取连续势作为测试函数。通常的 Bedford–Taylor 容量可用不要求连续的有界 psh 测试势定义；本章只研究 (89.1)，不需要预设两种定义在任意 Borel 集上的等价性。

由非负测度的性质，$C_D(\varnothing)=0$，且 $E\subset F$ 时 $C_D(E)\le C_D(F)$。可数次可加性的弱化即次可加性：
$$
                 C_D\Big(\bigcup_j E_j\Big)\le\sum_j C_D(E_j).
$$
这是对每个允许的 $v$ 使用测度的次可加性，再取上确界。若 $D'\subset D$ 是域、$E\subset D'$，每个 $D$ 上的测试势限制到 $D'$ 后仍合格，故 $C_D(E)\le C_{D'}(E)$；测度限制的相容性来自定理 87.1（限制同一局部光滑逼近）。

若 $K\Subset D$ 紧，(86.5) 与连续逼近表明 $C_D(K)$ 有限：对 $K$ 的固定相对紧邻域取非负紧支撑截断，等于 $1$ 于 $K$，以局部质量估计控制其测试积分。卷积保持 $-1\le v^\epsilon\le0$，所以这一上界与 $v$ 无关。若 $D\subset B(a,R)$，令 $v=\|z-a\|^2/R^2-1$，这是合格测试势，且 $\mathrm{MA}(v)=R^{-2n}\beta^n$，故
$$
                C_D(E)\ge\frac{n!}{\pi^n R^{2n}}\operatorname{Vol}(E).
\tag{89.2}
$$
特别地，正体积的集合一定具有正容量。

## 89.2　截平对数势的全部质量在内球面

取 $D=B(0,R)$，$0<r<R$。记正数 $c=[2\log(R/r)]^{-1}$，定义
$$
 h(z)=\max\{-1,\ c\log(\|z\|^2/R^2)\},
\tag{89.3}
$$
在 $z=0$ 处取值 $-1$。于是 $h=-1$ 于闭球 $\overline B(0,r)$，在外环域趋向边界值零。对数范数为 psh，有限最大值也 psh（次平均不等式对逐点较大者成立），故 $h$ 是连续 psh 测试势。

为计算 $\mathrm{MA}(h)$，记 $x=\log(t/R^2)$（$t=\|z\|^2>0$），$x_r=\log(r^2/R^2)$。将实变量凸函数 $\gamma(x)=\max\{-1,cx\}$ 用支撑在 $[-\epsilon,\epsilon]$ 的非负偶光滑核卷积，积分归一为 $1$，得到 $\gamma_\epsilon$。它仍凸且非减，且因核为偶函数、均值零，在 $x\le x_r-\epsilon$ 处恰为 $-1$，在 $x\ge x_r+\epsilon$ 处恰为 $cx$。取
$$
 f_\epsilon(t)=\gamma_\epsilon(\log(t/R^2)),\qquad
 h_\epsilon(z)=f_\epsilon(\|z\|^2),
$$
在原点附近补为常数 $-1$。它是光滑 psh：对 $t>0$，
$$
    f_\epsilon'(t)=\frac{\gamma_\epsilon'(x)}{t}\ge0,\qquad
    f_\epsilon'(t)+t f_\epsilon''(t)
                       =\frac{\gamma_\epsilon''(x)}{t}\ge0.
$$
又因 $\gamma$ 为 $c$-Lipschitz，$\sup|\gamma_\epsilon-\gamma|\le c\epsilon$，故 $h_\epsilon\to h$ 一致。定理 87.1 使 $\mathrm{MA}(h_\epsilon)$ 弱收敛到 $\mathrm{MA}(h)$。

在内侧区域 $x<x_r-\epsilon$，所有导数为零；在外侧 $x>x_r+\epsilon$，径向特征值为零。因此这些光滑测度支撑在壳层 $r e^{-\epsilon/2}\le\|z\|\le r e^{\epsilon/2}$。对固定 $r<r_1<R$ 和足够小的 $\epsilon$，(85.2) 给
$$
                 \mu_\epsilon(B(0,r_1))=c^n .
$$
壳层最终包含在 $B(0,r_1)$ 内，所以所有质量均已计入。任意支撑避开球面 $\|z\|=r$ 的紧支撑测试函数最终积分为零；弱极限遂支撑于该球面。又取紧支撑测试函数等于 $1$ 于球面的固定邻域，利用壳层质量等于 $c^n$ 及弱收敛，可知极限的全部质量仍等于 $c^n$。结论是
$$
             \mathrm{MA}(h)(\overline B(0,r))=c^n,
                    \qquad\mathrm{MA}(h)(D)=c^n .
\tag{89.4}
$$

## 89.3　容量的精确公式

**命题 89.1。** 对 $0<r<R$，有
$$
 C_{B(0,R)}(B(0,r))=C_{B(0,R)}(\overline B(0,r))
                         =\frac1{(2\log(R/r))^n}.
\tag{89.5}
$$

**证明。** (89.3) 的 $h$ 是一个合格测试势，由 (89.4) 得闭球容量至少为 $c^n$。反向估计：任取 $v\in\mathcal P(D)$，$\delta>0$，设 $u=(1+\delta)h$。在闭内球上 $u=-1-\delta<-1\le v$，故闭内球包含在比较集 $\{u<v\}$ 中。边界处 $u\to0$，$v\le0$，所以 (88.1) 成立。由定理 88.1 的比较不等式，
$$
 \mathrm{MA}(v)(\overline B(0,r))
    \le\mathrm{MA}(v)(\{u<v\})
    \le\mathrm{MA}(u)(\{u<v\})
    \le(1+\delta)^n c^n .
$$
其中最后一项利用齐次性与 (89.4)。令 $\delta\downarrow0$，再取测试势的上确界，即得闭球的上界。

开球容量由包含关系不超过同半径闭球；对于任意 $r'<r$，它又至少为半径 $r'$ 的闭球容量。令 $r'\uparrow r$，即得 (89.5)。证毕。

当 $r\downarrow0$，该容量按对数的负 $n$ 次幂趋零，而体积按 $r^{2n}$ 趋零。这里容量测量的是受统一值域约束的多重次调和势能够产生的局部质量，而不只是集合的欧式大小。

## 习题

<div data-mb-exercise="ch89-ex01">

**练习 89.1。** 对任意有界域 $D$ 与任意点 $a\in D$，证明 $C_D(\{a\})=0$。进一步证明每个可数子集的容量均为零。

</div>

<div data-mb-exercise="ch89-ex02">

**练习 89.2。** 固定 $0<r<R$ 和 $n$，写出 $C_{B(0,R)}(\overline B(0,r))$ 对 $r$ 及 $R$ 的单调性，并与域单调性核对。

</div>

<div data-mb-exercise="ch89-ex03">

**练习 89.3。** 证明 (89.3) 的势 $h$ 在内球和外环域上分别为最大 psh 函数，但不是整个 $B(0,R)$ 上的最大 psh。后一结论须构造一个与最大性定义冲突的比较函数。

</div>

<div data-mb-exercise="ch89-ex04">

**练习 89.4。** 证明对固定 $R>0$，容量 $C_{B(0,R)}(B(0,r))$ 与 $r^{2n}$ 之比在 $r\downarrow0$ 时趋于无穷。

</div>

<div data-mb-exercise="ch89-ex05">

**练习 89.5。** 设 $E\subset D$ 为 Borel 集，$a>0$、$b\in\mathbb C^n$。令 $s(z)=az+b$。证明 $C_{s(D)}(s(E))=C_D(E)$，注意 Monge–Ampère 是顶次形式而非只取行列式密度。

</div>

[本章习题解答](SOLUTIONS.md#第八十九章)
