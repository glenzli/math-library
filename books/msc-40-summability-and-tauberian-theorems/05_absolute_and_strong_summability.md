# 第五章　平均值稳定以后还可以测量什么

算术平均会把方向相反的波动抵消。如果只记录平均值的极限，原序列是贴近这个极限，还是反复越过它，就很难区分。我们可以逐项记录平均值走过的总距离，也可以先去掉原值偏差的符号再平均。前一种做法约束平均值的变化，后一种做法直接约束大偏差出现的频率与大小。

<a id="absolute-cesaro-summability"></a>

## 5.1 给 Cesàro 平均的变化计总账

沿用[第二章](02_cesaro_and_abel_summability.md)的 $s_n=\sum_{k=0}^n b_k$ 和 $\sigma_n=(n+1)^{-1}\sum_{k=0}^n s_k$。若

$$
\sum_{n=1}^\infty|\sigma_n-\sigma_{n-1}|<\infty,
$$

称 $\sum_{n\ge0}b_n$ **绝对 Cesàro 可和**，记为 $|C,1|$ 可和。由于 $\sigma_N=\sigma_0+\sum_{n=1}^N(\sigma_n-\sigma_{n-1})$，这个条件也给出普通 $(C,1)$ 和。

**命题 5.1（通常的绝对收敛足以保证绝对 Cesàro 可和）。** 若 $\sum_{n\ge0}|b_n|<\infty$，则

$$
\sum_{n=1}^\infty|\sigma_n-\sigma_{n-1}|\le\sum_{k=1}^\infty|b_k|.
$$

**证明。** 算术平均相减，得

$$
\sigma_n-\sigma_{n-1}
=\frac{s_n-\sigma_{n-1}}{n+1}
=\frac{1}{n(n+1)}\sum_{k=1}^n k b_k. \tag{5.1}
$$

最后一步把 $s_n-s_j$ 对 $j=0,\ldots,n-1$ 求和，每个 $b_k$ 恰出现 $k$ 次。对 (5.1) 取绝对值并求和，再交换非负项的求和次序，有

$$
\sum_{n\ge1}|\sigma_n-\sigma_{n-1}|
\le\sum_{k\ge1}k|b_k|\sum_{n\ge k}\frac{1}{n(n+1)}
=\sum_{k\ge1}|b_k|.
$$

内层和由 $1/[n(n+1)]=1/n-1/(n+1)$ 逐项相消得到 $1/k$。$\square$

例如，取 $b_0=0$、$b_n=(-1)^{n-1}/n$（$n\ge1$）。它的绝对值级数发散，但 (5.1) 中的加权和 $\sum_{k=1}^n k b_k$ 只能取 $0$ 或 $1$，因此平均值的总变化仍有限。另一方面，普通 $(C,1)$ 收敛也可能伴随无穷总变化。若取 $s_n=(-1)^n$，则 $\sigma_{2j}=1/(2j+1)$、$\sigma_{2j+1}=0$。两者都趋于零，而平均值从每个 $\sigma_{2j}$ 落到零的距离加起来已是无穷。

<a id="strong-cesaro-summability"></a>

## 5.2 先取偏差的大小，再作平均

给定 $p>0$，若对某个实数 $L$ 有

$$
\frac{1}{N+1}\sum_{n=0}^N|s_n-L|^p\longrightarrow0,
$$

称 $\sum b_n$ 的部分和以 $p$ 阶**强 Cesàro 收敛**于 $L$。对 $A\subseteq\{0,1,2,\ldots\}$，若 $\#(A\cap\{0,\ldots,N\})/(N+1)\to0$，称 $A$ 的自然密度为零。

**命题 5.2（有界部分和的密度刻画）。** 任意 $p>0$ 的强 Cesàro 收敛都推出，对每个 $\varepsilon>0$，集合 $\{n:|s_n-L|\ge\varepsilon\}$ 的自然密度为零。若 $(s_n)$ 有界，反过来也成立，此时对每个 $p>0$ 都强 Cesàro 收敛。强 Cesàro 极限唯一。

**证明。** 在给出的偏差集合里，每个 $|s_n-L|^p$ 至少为 $\varepsilon^p$。求和并除以 $(N+1)\varepsilon^p$，得到该集合有限截断的比例不超过强平均乘 $\varepsilon^{-p}$，故趋零。

反过来，若 $|s_n-L|\le B$ 对所有 $n$ 成立，就把强平均分成 $|s_n-L|<\varepsilon$ 的小误差项与其余项。前者至多 $\varepsilon^p$，后者至多 $B^p$ 乘大误差项的比例。先让 $N$ 变大，再令 $\varepsilon\downarrow0$，得到强收敛。

若不同的 $L,L'$ 都是强极限，取 $\varepsilon=|L-L'|/3$。两个相应的小偏差集合不交，却都必须有截断比例趋于一，矛盾。$\square$

当 $p\ge1$，Hölder 不等式给出

$$
|\sigma_N-L|\le\frac1{N+1}\sum_{n=0}^N|s_n-L|
\le\left(\frac1{N+1}\sum_{n=0}^N|s_n-L|^p\right)^{1/p}.
$$

所以强 Cesàro 收敛会推出普通 Cesàro 收敛。若 $0<p<1$ 且部分和无界，这一结论可以失败。令 $s_{2^j}=2^j$（$j\ge0$），其他 $s_n=0$。当 $2^m\le N<2^{m+1}$，强平均的分子至多 $C_p2^{mp}$，而分母至少 $2^m$，故它趋于零。但是 $\sigma_{2^m}\to2$，而 $\sigma_{2^{m+1}-1}\to1$，因为两者分子同为 $2^{m+1}-1$。

<a id="absolute-cesaro-implies-strong-first-mean"></a>

## 5.3 有限总变化怎样约束原部分和

**定理 5.3（绝对 Cesàro 可和推出一阶强收敛）。** 若 $\sum b_n$ 绝对 Cesàro 可和且 $\sigma_n\to L$，则

$$
\frac1{N+1}\sum_{n=0}^N|s_n-L|\longrightarrow0.
$$

**证明。** 当 $n\ge1$，用 $(n+1)\sigma_n=n\sigma_{n-1}+s_n$ 改写为

$$
s_n-L=(\sigma_{n-1}-L)+(n+1)(\sigma_n-\sigma_{n-1}).
$$

由 $\sigma_{n-1}\to L$，第一项绝对值的算术平均趋于零。对第二项，任取 $K\ge1$，将 $n\le K$ 的有限和除以 $N+1$，所得趋于零。剩下的每个系数 $(n+1)/(N+1)$ 至多为一，故剩下的平均贡献至多 $\sum_{n>K}|\sigma_n-\sigma_{n-1}|$。令 $K\to\infty$ 就能把它压到任意小。最后固定的 $s_0$ 对平均没有贡献，所求极限为零。$\square$

因此有限总变化实际控制了一阶强平均。若部分和有界，命题 5.2 还把结论扩展到所有正的阶数。若部分和无界，则不同的强阶可以对少量很大的项给出不同判定。

## 习题

<div data-mb-exercise="sum-05-grandi-variation">

**5.1** 设 $b_n=(-1)^n$，$n\ge0$。求 $\sigma_n$ 的偶数和奇数项，判定级数是否绝对 Cesàro 可和，并计算对 $L=1/2$ 的每个 $p>0$ 的强平均。

</div>

<div data-mb-exercise="sum-05-bounded-sparse">

**5.2** 令 $s_n=1$ 当且仅当 $n$ 是正整数的平方，其余 $s_n=0$，并用 $b_n=s_n-s_{n-1}$（$s_{-1}=0$）确定级数。判断通常的部分和收敛与各阶强 Cesàro 收敛，给出强平均的精确式。再证明该级数绝对 Cesàro 可和。

</div>

<div data-mb-exercise="sum-05-strong-not-absolute">

**5.3** 取 $s_n=(-1)^n/\log(n+2)$。证明它对每个 $p>0$ 都强 Cesàro 收敛于零，而平均值的总变化无穷。提示用交错级数部分和的有界性估计 $|\sigma_{n-1}|$。

</div>

<div data-mb-exercise="sum-05-absolute-not-higher-moment">

**5.4** 固定 $p>1$，令 $s_{2^j}=2^{j/p}$（$j\ge0$），其他 $s_n=0$。证明 $\sum b_n$ 绝对 Cesàro 可和于零，但其部分和在 $p$ 阶意义下不强 Cesàro 收敛于任何值。可以先证明 $\sum_{n\ge0}|s_n|/(n+1)<\infty$ 足以推出有限总变化。

</div>

<div data-mb-exercise="sum-05-from-averages-back">

**5.5** 给定 $\sigma_n=(-1)^n/(n+1)^2$，用等式 $(n+1)\sigma_n=\sum_{j=0}^n s_j$ 构造原部分和 $s_n$。证明对应的级数绝对 Cesàro 可和，通常收敛，但不绝对收敛。

</div>
