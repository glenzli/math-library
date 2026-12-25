# 第八十五章　平移的除数和：相距多少会改变共同平均

若 $n$ 被六整除，而 $n+h$ 被十整除，那么整数 $h$ 必是偶数。相距两步和相距一步的两项，即使各自拥有相同的长期平均，乘起来也会表现不同。为了把单个整除条件推广到两个[负幂除数和](84_ramanujan_expansions_for_divisor_weights.md)的乘积，需要控制所有除数对的共同贡献。中国剩余定理决定哪些对有贡献，均方估计则允许由有限除数推广到全部除数。

## 85.1 两个条件何时能在同一个数上发生

设 $d,e\ge1$ 为整数，$h\ge0$ 为整数。记 $g=\gcd(d,e)$、$\ell=\operatorname{lcm}(d,e)$。联立条件
$$
 d\mid n,\qquad e\mid n+h
 \tag{85.1}
$$
有解当且仅当 $g\mid h$，有解时恰为模 $\ell$ 的一个剩余类。

事实上，写 $n=du$ 后，第二式变成 $du\equiv-h\pmod e$。若 $g\nmid h$，没有解。否则除以 $g$，模 $e/g$ 的系数 $d/g$ 可逆，故 $u$ 恰落在模 $e/g$ 的一个剩余类，$n$ 的周期为 $de/g=\ell$。模 $e/g=1$ 时，约束对 $u$ 没有再作限制，仍给出周期 $d=\ell$。对任意模 $\ell$ 的一个剩余类，前 $N$ 个正整数中的点数与 $N/\ell$ 相差至多一。因此 (85.1) 的自然密度为 $\mathbf 1_{g\mid h}/\ell$。

这一结果足以处理有限除数对，却不能直接把每一对的计数误差都加起来。除数可能随着 $N$ 变大，且同余类的计数即使不超过一，也未必小于 $N/\ell$。下面先控制单个数列的均方尾项，再用 Cauchy–Schwarz 不等式处理乘积。

## 85.2 截断误差的均方界

对实数 $s>0$、整数 $D\ge1$，令
$$
 F_s(n)=\sigma_{-s}(n),\qquad
 F_{s,D}(n)=\sum_{\substack{d\mid n\\d\le D}}d^{-s},
 \qquad R_{s,D}(n)=F_s(n)-F_{s,D}(n).
$$
对 $n$ 不作平移时，$d,e$ 同时整除 $n$ 意味着 $\ell\mid n$；在 $1,\ldots,N$ 中，这类数的比例确实不超过 $1/\ell$，因为模 $\ell$ 的类是零类。展开非负项并计数得
$$
 \frac1N\sum_{n\le N}R_{s,D}(n)^2
 \le B_s(D),\qquad
 B_s(D)=\sum_{d,e>D}
 \frac{1}{d^s e^s\operatorname{lcm}(d,e)}.
 \tag{85.2}
$$
同一估计把 $F_s$ 的均方控制在 $B_s(0)$ 以内。令 $d=ga,e=gb$，其中 $\gcd(a,b)=1$，则 $\operatorname{lcm}(d,e)=gab$。丢掉 $a,b$ 的互素条件得到
$$
 B_s(0)\le\sum_{g,a,b\ge1}
 \frac{1}{g^{1+2s}a^{1+s}b^{1+s}}
 =\zeta(1+2s)\zeta(1+s)^2<\infty .
\tag{85.3}
$$
非负收敛级数的双重尾部趋零，故 $B_s(D)\to0$。例如，可以先取包含有限多项的方框逼近总和，再取 $D$ 大于该方框两坐标的上界。对固定 $h\ge0$，
$$
 \frac1N\sum_{n\le N}R_{s,D}(n+h)^2
 \le(1+h)B_s(D),
 \tag{85.4}
$$
因为前面的有限和不超过从一加到 $N+h$ 的和，而 $(N+h)/N\le1+h$。以 $B_s(0)$ 代替 $B_s(D)$ 也可控制平移后 $F_s$ 的均方。

## 85.3 相关式和它的闭合求值

**定理 85.1（平移相关）。** 对实数 $s,t>0$ 和整数 $h\ge0$，极限
$$
 C_{s,t}(h)=\lim_{N\to\infty}\frac1N\sum_{n=1}^N
 F_s(n)F_t(n+h)
$$
存在，且精确等于
$$
 C_{s,t}(h)=\frac{\zeta(1+s)\zeta(1+t)}{\zeta(2+s+t)}
 \begin{cases}
 \displaystyle\sigma_{-(1+s+t)}(h),&h\ge1,\\
 \zeta(1+s+t),&h=0.
 \end{cases}
 \tag{85.5}
$$

**证明。** 把乘积改为 $F_{s,D}(n)F_{t,D}(n+h)$。原式与它的差，是 $R_{s,D}(n)F_t(n+h)+F_{s,D}(n)R_{t,D}(n+h)$。在前 $N$ 项作平均，用 Cauchy–Schwarz、(85.2)–(85.4) 和 $0\le F_{s,D}\le F_s$，可将差控制在
$$
 \sqrt{(1+h)B_s(D)B_t(0)}
 +\sqrt{(1+h)B_s(0)B_t(D)} .
$$
这个界与 $N$ 无关，并随 $D\to\infty$ 趋零。另一方面，对每个固定 $D$，(85.1) 给出截断乘积平均的极限为
$$
 \sum_{1\le d,e\le D}
 \frac{\mathbf 1_{\gcd(d,e)\mid h}}{d^se^t\operatorname{lcm}(d,e)}.
$$
该有限和随 $D$ 增大而递增；所有项之和受到 $\zeta(1+s+t)\zeta(1+s)\zeta(1+t)$ 控制，这是将 (85.3) 的 $s,s$ 换成 $s,t$ 的同一个分解。因此先选 $D$ 使均方误差与有限和的尾项都小，再令 $N$ 增大，原平均收敛到相应的完整双重和。

现在在双重和中写 $d=ga,e=gb$。按非负项重排，
$$
 C_{s,t}(h)=
 \left(\sum_{g\mid h}g^{-(1+s+t)}\right)
 \sum_{\gcd(a,b)=1}a^{-(1+s)}b^{-(1+t)} .
$$
$h=0$ 时每个正整数 $g$ 都整除零，故第一项为 $\zeta(1+s+t)$。对第二项再按最大公约数把 $\zeta(1+s)\zeta(1+t)$ 的双重和分拆：公因子 $k$ 贡献 $k^{-(2+s+t)}$，所以第二项恰为 $\zeta(1+s)\zeta(1+t)/\zeta(2+s+t)$。$h\ge1$ 的第一项则为 (85.5) 中的除数和。证毕。

## 85.4 相距一步与相距四步

以 $s=t=1$ 为例。由上一章，两个因子的平均各为 $\zeta(2)$，但同一平均区间内的乘积不必以 $\zeta(2)^2$ 为极限。相距一步没有共同的公除数 $g>1$ 可出现；相距四步则新增 $g=2,4$ 两种机会。因此
$$
 \frac{C_{1,1}(4)}{C_{1,1}(1)}=1+2^{-3}+4^{-3}=\frac{73}{64}.
$$
相距一步的相关小于均值的乘积，因为 $C_{1,1}(1)=\zeta(2)^2/\zeta(4)$ 且 $\zeta(4)>1$。相距四步则大于均值的乘积，因为
$$
 \zeta(4)\le1+\frac1{16}+\int_{2}^{\infty}x^{-4}\,\mathrm dx
 =\frac{53}{48}<\frac{73}{64}.
$$
这不是两个数列均值的变动：固定平移 $h$ 后，移去开头 $h$ 项，并用 $N+h$ 作平均再乘 $(N+h)/N$，可见平移序列的均值仍为 $\zeta(2)$。改变的是联合整除条件，且变化方向可以由除数和精确判定。

## 习题

<div data-mb-exercise="ch85-ex01">

对 $d=6,e=10$，先取 $h=4$，求联立整除条件的剩余类和 $1\le n\le100$ 内的精确计数。再取 $h=3$，解释为何没有解。比较相距四步时的共现密度与两条单独密度的乘积。

</div>

<div data-mb-exercise="ch85-ex02">

证明 $B_s(D)\le D^{-s}\zeta(1+s)\zeta(1+s/2)^2$（$s>0,D\ge1$），并给出相应的平移后均方根误差随 $D$ 的上界。误差估计需对所有 $N\ge1$ 同时成立。

</div>

<div data-mb-exercise="ch85-ex03">

证明 $s=t=1$ 时，相距两步的相关大于两个均值的乘积，并求不平移数列 $F_1$ 的长期方差。长期方差指 $\lim_{N\to\infty}N^{-1}\sum_{n\le N}(F_1(n)-\zeta(2))^2$。

</div>

<div data-mb-exercise="ch85-ex04">

固定 $s,t>0$，证明把平移量在 $1,\ldots,H$ 中平均时，$H^{-1}\sum_{h=1}^H C_{s,t}(h)$ 趋于 $\zeta(1+s)\zeta(1+t)$。请说明哪里使用了 $s,t>0$。

</div>

<div data-mb-exercise="ch85-ex05">

对实数 $z>2$、整数 $h\ge0$，利用 (83.2) 求 $\sum_{q\ge1}c_q(h)q^{-z}$。证明即使 $h=0$，按 $q=dm$ 重排仍绝对收敛。再用所求的式子将 (85.5) 写成一个对所有 $h\ge0$ 都成立的 Ramanujan 展开。

</div>
