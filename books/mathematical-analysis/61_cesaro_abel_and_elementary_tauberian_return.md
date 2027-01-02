# 第六十一章　Cesàro 和、Abel 和与 Tauber 型逆定理

Cesàro 求和通过有限部分和的算术平均定义广义和，Abel 求和则通过带参数的幂级数极限定义广义和。本章证明 Cesàro 可和蕴含 Abel 可和，并以反例说明逆命题一般不成立；随后在适当的附加条件下证明两类 Tauber 型逆定理，建立由广义求和恢复普通收敛的定量估计。

## 61.1　Cesàro 可和蕴含 Abel 可和

对级数 $\sum_{k\ge0}a_k$，记 $s_n=\sum_{k=0}^n a_k$，$c_n=(s_0+\cdots+s_n)/(n+1)$。若 $c_n\to s$，称级数 Cesàro 可和到 $s$。若 $\sum_{k\ge0}a_k r^k$ 对所有 $0<r<1$ 收敛且当 $r\uparrow1$ 趋于 $s$，称级数 Abel 可和到 $s$。

设级数 Cesàro 可和。由 $s_n=(n+1)c_n-nc_{n-1}$（约定 $nc_{n-1}=0$ 当 $n=0$），有 $s_n=O(n+1)$，且由 $a_n=s_n-s_{n-1}$（约定 $s_{-1}=0$）知 $a_n=O(n+1)$，而 $(c_n)$ 有界。因此所有下列幂级数在 $0<r<1$ 都绝对收敛。对 $a_n=s_n-s_{n-1}$ 与 $s_n=(n+1)c_n-nc_{n-1}$ 分别应用移项求和（由上述绝对收敛保证），得到

$$
\sum_{k\ge0}a_k r^k
=(1-r)\sum_{n\ge0}s_n r^n
=(1-r)^2\sum_{n\ge0}(n+1)c_n r^n.
$$

最后一式中的权重非负、总和为一，因为 $\sum(n+1)r^n=(1-r)^{-2}$。每个固定 $n$ 的权重在 $r\uparrow1$ 时趋零。按 [正则矩阵判据](60_silverman_toeplitz_regular_matrix_summation.md) 中的有限首项与尾项分别估计的论证（此处参数为实数 $r$），可知右式趋于 $s$。因此普通收敛先推出 Cesàro 可和，再推出 Abel 可和，三种求和方法对普通收敛级数均给出相同的和。

## 61.2　Abel 可和不蕴含 Cesàro 可和

取 $a_n=(-1)^n(n+1)$。当 $0<r<1$ 时，对几何级数逐项求导，得到 $\sum a_n r^n=(1+r)^{-2}$，所以 Abel 和为 $1/4$。然而 $s_{2k}=k+1$、$s_{2k+1}=-(k+1)$。Cesàro 平均在奇数下标为零；在偶数下标 $2k$ 为 $(k+1)/(2k+1)\to1/2$。因此 Cesàro 平均不收敛，故 Abel 可和一般不能反推出 Cesàro 可和，亦不能仅由 Abel 可和推出普通收敛。

## 61.3　Abel 求和的 Tauber 小 $o$ 条件

设级数 $\sum_{k\ge0}a_k$ Abel 可和到有限值 $s$，且 $a_k=o(1/k)$（$k\to\infty$），则 $s_n\to s$。为比较 $s_n$ 与相应的带参数幂级数，取 $r_n=1-1/n$ 对 $n\ge2$。有

$$
\left|s_n-\sum_{k\ge0}a_k r_n^k\right|
\le\sum_{k\le n}|a_k|(1-r_n^k)+\sum_{k>n}|a_k|r_n^k.
$$

任取 $\varepsilon>0$，取整数 $K\ge1$ 使 $k\ge K$ 时 $|a_k|\le\varepsilon/k$。下标 $k<K$ 的有限和趋于零。当 $n\ge K$ 时，对余下的有限和利用 $1-r_n^k\le k(1-r_n)$ 给

$$
\sum_{K\le k\le n}|a_k|(1-r_n^k)
\le\varepsilon n(1-r_n)=\varepsilon.
$$

尾项和则满足

$$
\sum_{k>n}|a_k|r_n^k
\le\frac{\varepsilon}{n}\frac{r_n^{n+1}}{1-r_n}
\le\varepsilon.
$$

因此误差的上极限不超过 $2\varepsilon$，故趋零，再由所选参数趋于一及 Abel 可和性，得到 $s_n\to s$。此处小 $o$ 条件允许尾项估计中的 $\varepsilon$ 任意小。如果只有 $a_k=O(1/k)$，上述证明一般只能给出有限误差界，不能推出误差趋零；这并不意味着更弱的 Tauber 条件必然不能推出收敛。

## 61.4　Cesàro 求和的相邻差条件

若 $c_n\to s$，且存在常数 $C$，有 $|s_{n+1}-s_n|\le C/(n+1)$ 对所有充分大的 $n$ 成立，则 $s_n\to s$。固定 $\delta>0$，取 $m_n=\lfloor(1+\delta)n\rfloor$，则充分大时 $m_n>n$，且 $(m_n-n)/n\to\delta$。由于 $(m_n+1)/(m_n-n)$ 与 $(n+1)/(m_n-n)$ 有界，二者之差为一，由 Cesàro 平均的收敛性得到

$$
\frac1{m_n-n}\sum_{k=n+1}^{m_n}s_k
=\frac{(m_n+1)c_{m_n}-(n+1)c_n}{m_n-n}\longrightarrow s.
$$

当 $n$ 充分大时，对 $n<k\le m_n$ 的相邻增量求和，得到 $|s_k-s_n|\le C\sum_{j=n+1}^k1/j\le C(k-n)/n\le C\delta$。故该区间内各项的平均与 $s_n$ 之差的绝对值至多为 $C\delta$，从而 $\limsup_n|s_n-s|\le C\delta$。令 $\delta\downarrow0$ 即得结论。

这一论证利用两个 Cesàro 部分和平均的差，提取一段长度与原下标成比例的局部平均。Abel 求和采用几何权重，因而需要不同的误差比较方法。

## 61.5 习题

<div data-mb-exercise="ch61-ex01">

**习题 61.1（Grandi 级数的两种广义和）。** 计算级数 $\sum_{n\ge0}(-1)^n$ 的普通收敛状态、Cesàro 和、Abel 和。说明两种广义求和对奇偶部分和振荡的作用？

</div>

<div data-mb-exercise="ch61-ex02">

**习题 61.2（Abel 可和而非 Cesàro 可和的反例）。** 直接从 $a_n=(-1)^n(n+1)$ 算出它的 Abel 和，并逐个计算奇偶部分和及 Cesàro 平均，说明两种求和方式不等价。

</div>

<div data-mb-exercise="ch61-ex03">

**习题 61.3（Tauber 误差的显式估计）。** 在 61.3 中，若给定整数 $K\ge1$、$\eta\ge0$，且 $|a_k|\le\eta/k$ 对所有 $k\ge K$ 成立，写出 $n\ge\max(2,K)$ 时 $s_n$ 与 $r_n$ 处 Abel 级数和的显式误差上界，并说明 $K$ 固定时有限首项之和为何趋零。

</div>

<div data-mb-exercise="ch61-ex04">

**习题 61.4（小 $o$ 条件并非必要）。** 对级数 $\sum_{k\ge1}(-1)^k/k$，说明它满足 $O(1/k)$ 而非 $o(1/k)$；并直接判断它的普通收敛性。解释这个例子为何不构成 61.3 的反例。

</div>

<div data-mb-exercise="ch61-ex05">

**习题 61.5（缓慢振荡的 Cesàro 不可和性）。** 令 $s_n=\sin(\log(n+1))$。证明它满足 $|s_{n+1}-s_n|\le1/(n+1)$，但自身没有极限。用 61.4 推出其 Cesàro 平均也不收敛。

</div>

[本章习题解答](SOLUTIONS.md#第六十一章)
