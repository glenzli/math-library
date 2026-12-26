# 习题题解

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**1.1 题解。** 每一行非负，和为一，包括第零行。固定 $k$ 后，当 $n>k$ 时第 $k$ 列在第 $n$ 行已经为零。三个条件都成立，所以方法正则。若 $n\ge1$ 且 $n\le k\le 2n-1$，则 $1/(2n)\le1/(k+1)\le1/(n+1)$。取等权平均可得 $1/(2n)\le W_n(x)-1\le1/(n+1)$。第零行直接有 $W_0(x)-1=1$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**1.2 题解。** 第 $n$ 行在第 $n$ 列、第 $n+1$ 列分别为 $2,-1$，故行和是一，绝对值和是三。固定列 $k$ 只可能出现在第 $k$ 行与第 $k-1$ 行，因此逐列趋零，矩阵正则。取 $x_0=1$、其余项为零，则 $(Bx)_0=2$，超过输入区间的上端。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**1.3 题解。** $C$ 的每行只在第零列有一，行和及绝对值和都是一，但固定的第零列一直为一。取 $x_0=1$、其余项为零，输入极限为零，输出恒为一。$D$ 的每行在对角列有 $1/2$，行绝对值和是 $1/2$，固定列最终消失，但行和不趋于一。取 $x_k=1$ 对所有 $k$ 成立，输出恒为 $1/2$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**1.4 题解。** $x_k\to0$。对 $n\ge1$ 用积分表示相邻差，

$$
0\le x_{2n}-x_{2n+1}
=\frac12\int_{2n+1}^{2n+2}t^{-3/2}\,dt
\le\frac{1}{2(2n+1)^{3/2}}.
$$

乘 $n$ 之后上界仍趋于零，所以 $(Ax)_n=x_n+n(x_{2n}-x_{2n+1})\to0$。这一个输入的相邻差特别小。定理检验的是所有收敛数列，反例 1.4 中偶数项为 $1/(2n)$、奇数项为零的输入足以推翻正则性。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**1.5 题解。** 记 $M_A=\sup_j\sum_k |a_{jk}|$。固定 $n$ 时，

$$
\sum_k\sum_j |b_{nj}a_{jk}|
\le M_A\sum_j |b_{nj}|<\infty.
$$

从而 $c_{nk}$ 定义良好、逐行绝对可和，而且对有界 $x$ 可以交换两次求和，得到 $Cx=B(Ax)$。若 $x$ 收敛到 $L$，先用 $A$ 的正则性得 $Ax\to L$，再用 $B$ 的正则性得 $Cx\to L$，故 $C$ 正则。算术平均叠加时，第 $2$ 行等于对 $(s_0)$、$(s_0+s_1)/2$、$(s_0+s_1+s_2)/3$ 这三个已有平均再取三项平均。前三项权重分别为 $11/18,5/18,1/9$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**2.1 题解。** 偶数位的部分和是 $1$，奇数位为零，所以通常不收敛。$\sigma_{2m}=(m+1)/(2m+1)$，$\sigma_{2m+1}=1/2$，故 $(C,1)$ 和为 $1/2$。对 $0\le r<1$ 用几何级数得到 $F(r)=1/(1+r)$，随 $r\uparrow1$ 趋于 $1/2$，这也是 Abel 和。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**2.2 题解。** $s_k=k+1$，所以 $\sigma_N=(N+2)/2$。幂级数 $F(r)=1/(1-r)$ 对每个 $r<1$ 收敛。让 $r\uparrow1$ 时它无界，因此按定义没有有限的 Abel 和。算术平均同样发散。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**2.3 题解。** 幂级数来自两个公比 $-r$ 的几何级数乘积，故 $F(r)=(1+r)^{-2}\to1/4$。对有限和配对得 $s_{2m}=m+1$，$s_{2m+1}=-(m+1)$。因此前 $2m+2$ 个部分和两两抵消，$\sigma_{2m+1}=0$。前 $2m+1$ 个部分和净余 $m+1$，所以 $\sigma_{2m}=(m+1)/(2m+1)\to1/2$。算术平均发散。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**2.4 题解。** (2.2) 的权重之和为一。将每一项换成 $\sigma_k-L$ 后取绝对值，得到

$$
|F(r)-L|
\le (1-r)^2\sum_{k\ge0}(k+1)r^k\frac{C}{k+1}
=C(1-r).
$$

因此在这个输入条件下，折扣参数距一的距离直接控制误差。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**2.5 题解。** 对 $0\le r<1$，(2.1) 按 $m$ 个同余类分组，给

$$
F(r)=\frac{(1-r)\sum_{j=0}^{m-1} c_j r^j}{1-r^m}
=\frac{\sum_{j=0}^{m-1}c_j r^j}{1+r+\cdots+r^{m-1}}.
$$

令 $r\uparrow1$，得到周期平均 $m^{-1}\sum_j c_j$。等权平均里每个完整周期也是这个平均值，尾部至多 $m-1$ 项，除以 $N+1$ 后误差趋于零。指定例子的折扣平均为 $(2+6r+4r^3)/(1+r+r^2+r^3)$，两种和均为 $12/4=3$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**3.1 题解。** 在 $[0,r]$ 上积分几何级数，得到 $\log(1-r)=-\sum_{n\ge1}r^n/n$。乘以 $1-r$ 后有 $b_0=0$、$b_1=-1$，而 $n\ge2$ 时 $b_n=1/(n-1)-1/n=1/[n(n-1)]$。当 $r\uparrow1$，$(1-r)\log(1-r)\to0$，故 Abel 和为零。由于 $n|b_n|=1/(n-1)\to0$，定理 3.1 给通常和同样为零。直接保留至第 $N$ 项时，裂项后为 $s_N=-1/N$（$N\ge1$），验证了结论。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**3.2 题解。** (3.1) 中第零项的因子为零。对 $1\le n<K$ 用 $1-e^{-n/N}\le n/N$，得到右端的有限和部分。对 $K\le n\le N$，每项绝对值至多是 $\epsilon/N$，总计至多 $\epsilon$。对 $n>N$，仍用 $|b_n|\le\epsilon/n$。按定理 3.1 的递减函数积分界，这个尾部至多贡献 $\epsilon e^{-1}$。三段合并即得所求。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**3.3 题解。** 对 $n\ge1$，

$$
n b_n=(-1)^n n\left((n+1)^{-\alpha}+n^{-\alpha}\right).
$$

括号乘 $n$ 后同 $2n^{1-\alpha}$ 渐近相等。故小项假设当且仅当 $\alpha>1$，单侧下界当且仅当 $\alpha\ge1$。当 $0<\alpha<1$ 时，奇数位趋于负无穷，排除了有限下界。另一方面，对每个 $\alpha>0$，原部分和已经趋于 $L$。第二章命题 2.2 因此给出两种平均均趋于 $L$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**3.4 题解。** 对新级数 $\widetilde b_n=-b_n$，其部分和及等权平均分别是 $-s_n$ 与 $-\sigma_N$。假设给出 $n\widetilde b_n\ge-C$，且 $-\sigma_N\to-L$。应用定理 3.2 得 $-s_N\to-L$，于是 $s_N\to L$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**3.5 题解。** 把 $s_N-s_k$ 写成 $\sum_{n=k+1}^N b_n$ 并对 $k=0,\ldots,N$ 求和。每个 $b_n$ 恰出现 $n$ 次，所以除以 $N+1$ 得到等式。若 $n b_n\to d$，则这些项的算术平均趋于 $d$，从而 $s_N\to L+d$。普通收敛的全部部分和的算术平均也应趋于 $L+d$。但已给出同一算术平均趋于 $L$，故 $d=0$，且 $s_N\to L$。

</div>
