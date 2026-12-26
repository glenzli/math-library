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

## 第四章　当两个求和上限各自变大

<div data-mb-solution="sol-sum-04-geometric-rectangle" data-mb-for="sum-04-geometric-rectangle">

**4.1** 任意起点矩形上的绝对值和可写成两个非负几何部分和的积，由 $1/[(1-|r|)(1-|s|)]$ 统一控制。取上确界知数组绝对可和，于是命题 4.2 与定理 4.1 保证三个极限一致。直接用有号几何和，

$$
S(m,n)=\frac{1-r^m}{1-r}\frac{1-s^n}{1-s}
\longrightarrow \frac1{(1-r)(1-s)} .
$$

若 $r=0$，约定 $r^0=1$，只有第一行可能非零，结论就退为 $s$ 的几何级数。$s=0$ 的情形只需读第一列，两者同为零时只剩 $a_{11}=1$。

</div>

<div data-mb-solution="sol-sum-04-alternating-diagonal" data-mb-for="sum-04-alternating-diagonal">

**4.2** 一个尾矩形只能读到对角线上从 $\max(p,q)$ 到 $\min(P,Q)$ 的一段。若这一段非空，它是交错调和和的一段，绝对值至多为 $1/\max(p,q)$，所以正则收敛。对角线绝对值和是调和级数，故数组不绝对可和。

当两个上限均变大，矩形和趋于 $\sum_{i\ge1}(-1)^{i-1}/i$。有限几何和 $\sum_{i=1}^{M}(-1)^{i-1}x^{i-1}=(1-(-x)^M)/(1+x)$ 在 $[0,1]$ 上积分，给出这份交错部分和。它与 $\int_0^1(1+x)^{-1}\,dx=\log2$ 的差的绝对值至多 $\int_0^1 x^M\,dx=1/(M+1)$。故共同极限是 $\log2$。

</div>

<div data-mb-solution="sol-sum-04-cancelled-blocks" data-mb-for="sum-04-cancelled-blocks">

**4.3** 每一行和每一列至多有两项，而且一正一负相消，因此两个迭代和都为零。在任一个块内，若有一个方向的两条指标线被全部包含，每个对应局部行和或列和都为零。唯一可能留下非零贡献的是两个上限同时停在同一块的第一行和第一列，即 $m=n=2k-1$。此时 $S(m,n)=b_k$，其余 $m,n$ 有 $S(m,n)=0$。

若矩形极限存在，沿 $m=n=2k$ 它只能是零，再沿 $m=n=2k-1$ 得 $b_k\to0$。反之若 $b_k\to0$，上面的公式说明矩形极限是零。各行与各列都已收敛，故定理 4.1 说明正则收敛同样恰在 $b_k\to0$ 时成立。

</div>

<div data-mb-solution="sol-sum-04-column-control" data-mb-for="sum-04-column-control">

**4.4** 对任意 $m,n$，有 $\sum_{i=1}^m\sum_{j=1}^n|a_{ij}|\le\sum_{i=1}^m b_i\le\sum_{i\ge1}b_i<\infty$。绝对值和的定义允许对这些起点矩形取上确界，所以数组绝对可和。命题 4.2 给正则收敛，定理 4.1 给出矩形极限与两个迭代和相同。各次序下，内层和也绝对收敛，因为各自的绝对值和受到总绝对值和的控制。

</div>

<div data-mb-solution="sol-sum-04-unrestricted-finite-sets" data-mb-for="sum-04-unrestricted-finite-sets">

**4.5** 用假设取误差一对应的 $F_0$。对任意有限的 $E\subseteq F_0^c$，把 $F_0\cup E$ 和 $F_0$ 的两个和相减，得 $|\sum_E a_{ij}|<2$。由于数组为实数，可分别把 $E$ 中的正项和负项组成有限子集，分别应用这一界，得到 $\sum_E|a_{ij}|<4$。再加上 $F_0$ 上的有限绝对值和，可知所有有限集的绝对值和都有统一上界，因此数组绝对可和。

反过来，给定 $\varepsilon>0$，先选一个有限起点矩形 $F_0$，它外面的绝对值总和小于 $\varepsilon$。若两个有限集合都包含 $F_0$，两和的差只用到它们对称差上的项，因此绝对值小于 $\varepsilon$。对任何这样的 $F$，将另一个集合取为越来越大的起点矩形，再用命题 4.2 与定理 4.1 的矩形极限，就知 $\sum_F a_{ij}$ 与该极限的差至多 $\varepsilon$。这证明了所需的任意有限集收敛。

</div>

## 第五章　平均值稳定以后还可以测量什么

<div data-mb-solution="sol-sum-05-grandi-variation" data-mb-for="sum-05-grandi-variation">

**5.1** $s_{2j}=1$、$s_{2j+1}=0$，所以

$$
\sigma_{2j}=\frac{j+1}{2j+1}=\frac12+\frac{1}{2(2j+1)},\qquad
\sigma_{2j+1}=\frac12 .
$$

普通 $(C,1)$ 和为 $1/2$。每个从偶数平均到下一奇数平均的变化量都等于 $1/[2(2j+1)]$，求和发散，因此绝对 Cesàro 不可和。对任意 $p>0$，$|s_n-1/2|^p=2^{-p}$ 对所有 $n$ 成立，强平均恒为 $2^{-p}$，不会趋零。

</div>

<div data-mb-solution="sol-sum-05-bounded-sparse" data-mb-for="sum-05-bounded-sparse">

**5.2** 对正平方下标，$s_n=1$；对非平方下标，$s_n=0$。两种下标都无限多，故原部分和没有极限。对 $L=0$，其任意 $p>0$ 的强平均正好是 $\lfloor\sqrt N\rfloor/(N+1)$，所以均趋零。

为证明有限总变化，先用 $s_n-\sigma_{n-1}$ 的公式给出

$$
\sum_{n\ge1}|\sigma_n-\sigma_{n-1}|
\le\sum_{n\ge1}\frac{|s_n|}{n+1}
+\sum_{n\ge1}\frac{|\sigma_{n-1}|}{n+1}.
$$

其中第二项至多

$$
\sum_{n\ge1}\frac{\sum_{k=0}^{n-1}|s_k|}{n(n+1)}
=\sum_{k\ge0}|s_k|\sum_{n\ge k+1}\frac1{n(n+1)}
=\sum_{k\ge0}\frac{|s_k|}{k+1}.
$$

在本题里最后的和是 $\sum_{j\ge1}1/(j^2+1)<\infty$，故右侧两项均有限。

</div>

<div data-mb-solution="sol-sum-05-strong-not-absolute" data-mb-for="sum-05-strong-not-absolute">

**5.3** 因 $s_n\to0$，对每个固定 $p>0$，$|s_n|^p\to0$，而收敛数列的算术平均保留极限，所以强 Cesàro 收敛于零。由交错和的界，$|\sigma_{n-1}|\le1/(n\log2)$。当 $n$ 充分大时，这个界不超过 $1/[2\log(n+2)]$。于是

$$
|\sigma_n-\sigma_{n-1}|=\frac{|s_n-\sigma_{n-1}|}{n+1}
\ge\frac1{2(n+1)\log(n+2)}.
$$

右侧的和发散，可由 $\int^\infty dx/(x\log x)=\infty$ 比较得到。因此平均值总变化无穷。

</div>

<div data-mb-solution="sol-sum-05-absolute-not-higher-moment" data-mb-for="sum-05-absolute-not-higher-moment">

**5.4** 习题 5.2 的两次估计共同证明了充分条件 $\sum |s_n|/(n+1)<\infty$。在本题中，

$$
\sum_{n\ge0}\frac{|s_n|}{n+1}
=\sum_{j\ge0}\frac{2^{j/p}}{2^j+1}
\le\sum_{j\ge0}2^{-j(1-1/p)}<\infty ,
$$

故绝对 Cesàro 可和。当 $2^m\le N<2^{m+1}$，$\sum_{n=0}^N s_n\le C_p 2^{m/p}$，而 $N+1\ge2^m$，所以 $\sigma_N\to0$。在 $N=2^j$，第 $N$ 项本身使 $p$ 阶强平均至少为 $2^j/(2^j+1)$，故不强收敛于零。对任意 $L\ne0$，除去至多 $1+\lfloor\log_2 N\rfloor$ 个下标，其余项的偏差均为 $|L|$，比例趋于一。因此也不强收敛于这样的 $L$。

</div>

<div data-mb-solution="sol-sum-05-from-averages-back" data-mb-for="sum-05-from-averages-back">

**5.5** 初值为 $s_0=\sigma_0=1$，当 $n\ge1$，相邻等式相减得

$$
s_n=(n+1)\sigma_n-n\sigma_{n-1}
=(-1)^n\left(\frac1{n+1}+\frac1n\right).
$$

定义 $b_n=s_n-s_{n-1}$，其中 $s_{-1}=0$，就使部分和确为上式。因 $s_n\to0$，级数通常收敛。又 $\sum_n|\sigma_n|<\infty$，所以 $\sum_{n\ge1}|\sigma_n-\sigma_{n-1}|<\infty$，绝对 Cesàro 可和。对于 $n\ge2$，相邻两个 $s$ 的符号相反，于是 $|b_n|=|s_n|+|s_{n-1}|\ge1/n$，由调和级数发散知原级数不绝对收敛。

</div>
