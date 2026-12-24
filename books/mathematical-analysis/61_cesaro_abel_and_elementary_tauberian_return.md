# 第六十一章　Cesàro 和、Abel 和与 Tauber 型返回

将剧烈振荡的部分和做平均，可能看见一个普通极限没有表现出来的数。Cesàro 平均使用有限前缀；Abel 和则用随下标几何下降的权重。二者能否互相推出，以及何时可以回到普通收敛，需要分别证明。一个有效的方法是给出实际的尾项误差界，知道原来的振荡若足够弱，就不能被平均永久隐藏。

## 61.1 Cesàro 可和推出 Abel 可和

对级数 $\sum_{k\ge0}a_k$，记 $s_n=\sum_{k=0}^n a_k$，$c_n=(s_0+\cdots+s_n)/(n+1)$。若 $c_n\to s$，称级数 Cesàro 可和到 $s$。若 $\sum_{k\ge0}a_k r^k$ 对所有 $0<r<1$ 收敛且当 $r\uparrow1$ 趋于 $s$，称级数 Abel 可和到 $s$。

假设 Cesàro 可和。由 $s_n=(n+1)c_n-nc_{n-1}$（约定 $nc_{n-1}=0$ 当 $n=0$），有 $s_n=O(n+1)$，所以所有下列幂级数在 $0<r<1$ 都绝对收敛。两次作差消去前缀和，得到

$$
\sum_{k\ge0}a_k r^k
=(1-r)\sum_{n\ge0}s_n r^n
=(1-r)^2\sum_{n\ge0}(n+1)c_n r^n.
$$

最后一式的各权重非负，总和为一，因为 $\sum(n+1)r^n=(1-r)^{-2}$。每个固定 $n$ 的权重在 $r\uparrow1$ 时趋零。按 [正则矩阵判据](60_silverman_toeplitz_regular_matrix_summation.md) 中的前缀与尾部分割论证（这里参数是实数 $r$），可知右式趋于 $s$。因此普通收敛先推出 Cesàro 可和，再推出 Abel 可和，三种方法在原先已经收敛的级数上给相同的和。

## 61.2 Abel 和有时更宽松

取 $a_n=(-1)^n(n+1)$。对 $0<r<1$，几何级数求导给 $\sum a_n r^n=(1+r)^{-2}$，所以 Abel 和为 $1/4$。然而 $s_{2k}=k+1$、$s_{2k+1}=-(k+1)$。Cesàro 平均在奇数下标为零；在偶数下标 $2k$ 为 $(k+1)/(2k+1)\to1/2$。它没有统一极限。因而 Abel 可和一般不能反推出 Cesàro 可和，更不能单靠它推出通常收敛。

## 61.3 Tauber 的小项条件可以还原通常极限

若 $\sum a_k r^k$ 在 $r\uparrow1$ 的极限为 $s$，并有 $a_k=o(1/k)$ 当 $k\to\infty$，则 $s_n\to s$。证明直接比较 $s_n$ 与 Abel 幂级数，取 $r_n=1-1/n$ 对 $n\ge2$。有

$$
\left|s_n-\sum_{k\ge0}a_k r_n^k\right|
\le\sum_{k\le n}|a_k|(1-r_n^k)+\sum_{k>n}|a_k|r_n^k.
$$

任给 $\varepsilon>0$，取 $K$ 使 $k\ge K$ 时 $|a_k|\le\varepsilon/k$。前面有限个 $k<K$ 的贡献趋零。其余第一段由 $1-r_n^k\le k(1-r_n)$ 给

$$
\sum_{K\le k\le n}|a_k|(1-r_n^k)
\le\varepsilon n(1-r_n)=\varepsilon.
$$

尾部则

$$
\sum_{k>n}|a_k|r_n^k
\le\frac{\varepsilon}{n}\frac{r_n^{n+1}}{1-r_n}
\le\varepsilon.
$$

所以差的上极限不超过 $2\varepsilon$，故趋零，而所选的 Abel 参数趋向一，给出 $s_n\to s$。注意这里的小量条件允许尾部前的 $\varepsilon$ 任意小。如果只有 $a_k=O(1/k)$，这一份证明只能给有限误差界，不能原样使用；并不是说那种更困难的 Tauber 条件已经被证伪。

## 61.4 一个 Cesàro 情形下的较弱振荡条件

若 $c_n\to s$，且存在常数 $C$，有 $|s_{n+1}-s_n|\le C/(n+1)$ 对所有充分大的 $n$ 成立，则 $s_n\to s$。给固定 $\delta>0$，取 $m_n=\lfloor(1+\delta)n\rfloor$。从 Cesàro 收敛得

$$
\frac1{m_n-n}\sum_{k=n+1}^{m_n}s_k
=\frac{(m_n+1)c_{m_n}-(n+1)c_n}{m_n-n}\longrightarrow s.
$$

对 $n<k\le m_n$，望远镜求和给 $|s_k-s_n|\le C\sum_{j=n+1}^k1/j\le C(k-n)/n\le C\delta$。所以这个短块的平均离 $s_n$ 至多 $C\delta$，从而 $\limsup_n|s_n-s|\le C\delta$。任意缩小 $\delta$ 即得结论。

这个论证利用了 Cesàro 平均可以精确相减，从一个长前缀中切出一个相对短的块。Abel 权重是几何衰减，不能直接切出同样的块；两条返回条件的证明工具本来不同。

## 61.5 习题

<div data-mb-exercise="ch61-ex01">

计算级数 $\sum_{n\ge0}(-1)^n$ 的普通收敛状态、Cesàro 和、Abel 和。普通部分和的哪些振荡被平均掉？

</div>

<div data-mb-exercise="ch61-ex02">

直接从 $a_n=(-1)^n(n+1)$ 算出它的 Abel 和，并逐个计算奇偶部分和及 Cesàro 平均，找出两种求和方式不等价之处。

</div>

<div data-mb-exercise="ch61-ex03">

在 61.3 中，若给定 $|a_k|\le\eta/k$ 对所有 $k\ge K$，写出 $n\ge\max(2,K)$ 时 $s_n$ 与 $r_n$ 处 Abel 级数和的显式误差上界，并说明 $K$ 固定时有限前缀怎么消失。

</div>

<div data-mb-exercise="ch61-ex04">

对级数 $\sum_{k\ge1}(-1)^k/k$，说明它满足 $O(1/k)$ 而非 $o(1/k)$；仍用一种直接的实分析理由判断它的通常收敛。解释这个例子为何不构成 61.3 的反例。

</div>

<div data-mb-exercise="ch61-ex05">

令 $s_n=\sin(\log(n+1))$。证明它满足 $|s_{n+1}-s_n|\le1/(n+1)$，但自身没有极限。用 61.4 推出其 Cesàro 平均也不收敛。

</div>

[本章习题解答](SOLUTIONS.md#第六十一章)
