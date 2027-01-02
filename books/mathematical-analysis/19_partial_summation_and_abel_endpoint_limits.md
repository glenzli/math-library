# 第十九章　走到收敛区间边缘，抵消还能不能留下来

在 $|x|<1$ 内，$(1+x)^{-1}$ 的幂级数展开为 $1-x+x^2-\cdots$。当 $x\uparrow1$ 时，和函数趋于 $1/2$，但在端点 $x=1$，原级数的部分和在 $1$ 与 $0$ 之间交替，因而不收敛。交错调和级数则在端点收敛，且其和等于内点和函数的端点极限。本章利用部分求和建立一致收敛判据及幂级数的端点定理。

## 19.1　把差分从一列移到另一列

对整数 $m\le n$，若 $S_k^{(m)}=\sum_{j=m}^k a_j$（$m\le k\le n$），并令 $S_{m-1}^{(m)}=0$，则
$$
\sum_{k=m}^n a_k b_k
= S_n^{(m)}b_n+\sum_{k=m}^{n-1}S_k^{(m)}(b_k-b_{k+1}).
\tag{19.1}
$$
此恒等式称为部分求和公式（或阿贝尔变换）。把 $a_k=S_k^{(m)}-S_{k-1}^{(m)}$ 代入左侧并平移第二个和式的下标即得等式；其中最后一项为 $S_n^{(m)}b_n$。如果 $b_k\ge0$ 且随 $k$ 单调不增，右边所有系数 $b_n,b_k-b_{k+1}$ 都非负，它们的总和恰为 $b_m$。因此
$$
\left|\sum_{k=m}^n a_k b_k\right|
\le b_m\max_{m\le k\le n}|S_k^{(m)}|.
\tag{19.2}
$$

**定理 19.1（一致 Dirichlet 判据）。** 对定义在同一非空集合 $E$ 上的两列实函数 $a_k(x),b_k(x)$，假设从 $k=1$ 开始的所有部分和 $\sum_{k=1}^n a_k(x)$ 关于 $n,x$ 一致有界，绝对值均不超过 $C$。若对每个 $x\in E$ 均有 $b_k(x)\ge b_{k+1}(x)\ge0$，并且 $\sup_{x\in E}b_k(x)\to0$，则 $\sum_{k\ge1}a_kb_k$ 在 $E$ 上一致收敛。

**证明。** 记 $A_k(x)=\sum_{j=1}^k a_j(x)$，并置 $A_0(x)=0$。从第 $m$ 项起的任一部分和为 $A_k(x)-A_{m-1}(x)$，绝对值至多 $2C$。逐点应用 (19.2)，任意尾段的绝对值至多 $2C\sup_E b_m$，此界与 $n\ge m$ 无关，且当 $m\to\infty$ 时趋于零。由[一致柯西判据](09_uniform_convergence_of_functions.md)，得到一致收敛。若仅知 $b_m(x)$ 逐点趋于零，同样给出逐点收敛，却未必能控制整个集合上的尾段。

**例 19.2（离开零角之后的三角级数）。** 恒等式
$$
2\sin(\theta/2)\cos(k\theta)=
\sin((k+\tfrac12)\theta)-\sin((k-\tfrac12)\theta)
$$
可用于计算余弦数列的有限部分和。在 $\theta\in[\delta,2\pi-\delta]$ 且 $0<\delta<\pi$ 时，分母 $\sin(\theta/2)$ 的下界为 $\sin(\delta/2)>0$；将上述恒等式对 $1\le k\le n$ 求和，分子为两个正弦值之差，故部分和的绝对值至多 $1/\sin(\delta/2)$。取 $a_k(\theta)=\cos(k\theta)$、$b_k=1/k$，由定理 19.1 得 $\sum_{k\ge1}\cos(k\theta)/k$ 在该闭区间上一致收敛；而 $\theta=0$ 的级数是调和级数。下节将计算该余弦级数的和。

## 19.2　边界自己的部分和若收敛，里面就接得过去

**定理 19.3（Abel 端点定理）。** 若 $\sum_{n\ge0} a_n=S$ 按原顺序收敛，则 $\sum_{n\ge0}a_n r^n$ 在 $r\in[0,1]$ 上一致收敛，因而
$$
\lim_{r\uparrow1}\sum_{n\ge0}a_n r^n=S.
\tag{19.3}
$$
对正半径 $R<\infty$ 的幂级数，若 $\sum a_nR^n$ 收敛，可令 $x=Rr$ 应用本定理；在负端点则令 $x=-Rr$，以 $a_n(-R)^n$ 作为要检验的系数。两个端点必须分别检查。

**证明。** 给定 $\varepsilon>0$，收敛级数的柯西判据给出一个 $M$，使 $k\ge m\ge M$ 时 $|S_k^{(m)}|\le\varepsilon$。对任意 $r\in[0,1]$，$b_k=r^k$ 都非负且单调不增（约定 $r^0=1$），所以 (19.2) 给出同时的界
$$
\left|\sum_{k=m}^n a_k r^k\right|\le\varepsilon r^m\le\varepsilon.
$$
于是级数在闭区间一致收敛。和函数为连续多项式列的一致极限，故在 $1$ 连续，且端点处的函数值为 $S$。此证明不要求 $r^m$ 在整个闭区间上一致趋于零，而是利用端点数项级数的柯西条件控制尾和。

**另一种读法。** 若完整的部分和 $S_n=\sum_{k=0}^n a_k$ 有界，则 (19.1) 在 $0\le r<1$ 处取极限给出
$$
\sum_{n\ge0}a_n r^n=(1-r)\sum_{n\ge0}S_n r^n.
\tag{19.4}
$$
由于 $a_0=S_0$ 且 $a_n=S_n-S_{n-1}$（$n\ge1$），$a_n$ 有界，故左侧绝对收敛，右侧按几何界也绝对收敛，有限和里的端项 $S_Nr^N\to0$。右侧是对 $S_n$ 的加权平均，权重总和为一；当 $r\uparrow1$ 时，固定有限前段的权重趋于零。即使原级数发散，这一加权平均也可能存在有限极限。例如 $a_n=(-1)^n$ 时，左侧为 $1/(1+r)$，趋于 $1/2$，但原来的部分和不收敛。如果径向级数对 $0\le r<1$ 收敛，且在 $r\uparrow1$ 时存在有限极限，则称这一极限为原级数的阿贝尔和。阿贝尔和存在并不蕴涵普通级数收敛。

**例 19.4（算出余弦级数的和）。** 固定 $0<\theta<2\pi$，设
$$
F_\theta(r)=\sum_{n\ge1}\frac{r^n}{n}\cos(n\theta),\qquad |r|<1.
$$
由于 $|\cos(n\theta)/n|\le1$，该幂级数在 $|r|<1$ 内绝对收敛，收敛半径至少为 $1$。由[上一章](18_real_power_series_and_interior_calculus.md)可逐项求导。记 $c=\cos\theta$；递推 $\cos((n+1)\theta)-2c\cos(n\theta)+\cos((n-1)\theta)=0$ 给
$$
(1-2cr+r^2)\sum_{n\ge0}r^n\cos(n\theta)=1-cr .
$$
由此直接得到 $(1-2cr+r^2)F_\theta'(r)=c-r$：其常数项是 $c$，一次项是 $-r$，其余由递推相消。由 $F_\theta(0)=0$ 积分可得 $F_\theta(r)=-\frac12\log(1-2cr+r^2)$；对 $|r|<1$，有 $1-2cr+r^2=(r-c)^2+\sin^2\theta>0$：若 $\sin\theta=0$，则在所给角度范围内 $\theta=\pi$、$c=-1$，而 $r\ne-1$。例 19.2 已证给定 $\theta$ 的边界级数收敛，故可应用 (19.3)：
$$
\sum_{n\ge1}\frac{\cos(n\theta)}n
=-\tfrac12\log(2-2\cos\theta)
=-\log(2\sin(\theta/2)).
$$
一致狄利克雷判据保证端点级数收敛；内点和函数的计算与阿贝尔端点定理则确定其和。

## 习题

<div data-mb-exercise="ch19-ex01">

**习题 19.1。** 对 $r\ne1$ 求有限和 $\sum_{k=1}^N k r^k$。要求先利用相邻项相减求 $(1-r)$ 倍的有限和，再确定端项；最后说明 $r=1$ 的值。

</div>

<div data-mb-exercise="ch19-ex02">

**习题 19.2。** 证明 $\sum_{k\ge1}\sin(k\theta)/k$ 在任意 $[\delta,2\pi-\delta]$（$0<\delta<\pi$）上一致收敛，但在整个 $(0,2\pi)$ 上不一致收敛。提示：考察 $\theta=\pi/(4N)$ 处的 $k=N+1,\ldots,2N$ 段。

</div>

<div data-mb-exercise="ch19-ex03">

**习题 19.3。** 用幂级数内点积分与阿贝尔端点定理证明 $\sum_{n\ge0}(-1)^n/(2n+1)=\pi/4$。两处用到的收敛条件各是什么？

</div>

<div data-mb-exercise="ch19-ex04">

**习题 19.4。** 求发散级数 $1-2+3-4+\cdots$ 的阿贝尔和；并判断 $1+2+3+4+\cdots$ 是否有有限的阿贝尔和。请把径向级数明确写出，并区别于原部分和。

</div>

<div data-mb-exercise="ch19-ex05">

**习题 19.5。** 若 $S_n=\sum_{k=0}^n a_k$ 满足 $|S_n-S|\le C/(n+1)$，用 (19.4) 对 $0<r<1$ 求 $\left|\sum a_n r^n-S\right|$ 的一个显式上界，并核对它在 $r\uparrow1$ 时趋于零。

</div>

[本章习题解答](SOLUTIONS.md#第十九章)
