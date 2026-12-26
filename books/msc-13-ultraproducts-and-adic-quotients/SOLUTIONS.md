# 习题解答

## 第一章

[返回第一章习题](01_ultraproducts_of_truncated_polynomial_rings.md#习题)

<div data-mb-solution="answer-ultra-01-equal-classes" data-mb-for="ultra-01-equal-classes">

**1.1。** 超滤在偶数集与奇数集之间恰选一个大集。若偶数集大，则给定序列在那里等于恒为 $1$ 的序列，故类是 $1$。若奇数集大，则它在那里等于恒为 $0$ 的序列，故类是 $0$。这两个类不同，因为 $0$ 与 $1$ 在每个坐标都不相等。

</div>

<div data-mb-solution="answer-ultra-01-unbounded-characteristic" data-mb-for="ultra-01-unbounded-characteristic">

**1.2。** 对每个固定的正整数 $m$，$m\cdot1_{F_n}=0$ 当且仅当 $p_n\mid m$。$m$ 只有有限多个素因子，而 $p_n$ 两两不同，所以这个零指标集有限。由非主性它不是大集，于是 $m\cdot1_K\ne0$。任意正整数 $m$ 都如此，故 $K$ 的特征是零。

</div>

<div data-mb-solution="answer-ultra-01-annihilator" data-mb-for="ultra-01-annihilator">

**1.3。** $t^{n-1}$ 在 $A_n$ 中不为零，故 $\varepsilon\ne0$。逐项乘 $t$ 后变成 $t^n=0$，故 $\tau\varepsilon=0$。对 $n\ge2$，$2n-2\ge n$，故 $(t^{n-1})^2=0$，这在余有限集上成立，因而 $\varepsilon^2=0$。与此相反，固定 $m$ 后，$\tau^m$ 的代表在所有 $n>m$ 上非零，所以 $\tau$ 的任何正幂都非零。

</div>

<div data-mb-solution="answer-ultra-01-geometric-unit" data-mb-for="ultra-01-geometric-unit">

**1.4。** 取 $y=[1+t+\cdots+t^{n-1}]$。各坐标有 $(1-t)(1+\cdots+t^{n-1})=1-t^n=1$，所以 $(1-\tau)y=1$。固定正整数 $m$ 后，用 $1+\tau+\cdots+\tau^{m-1}$ 则只能得到 $1-\tau^m$，而 $\tau^m\ne0$，故它并非逆元。

</div>

<div data-mb-solution="answer-ultra-01-small-principal-ideals" data-mb-for="ultra-01-small-principal-ideals">

**1.5。** 对任意固定 $m$，在足够大的 $n$ 有 $m<\lfloor n/2\rfloor<n$。在这些坐标 $t^{\lfloor n/2\rfloor}$ 是 $t^m$ 的倍数，把相应商组成一列可得 $b_1\in(\tau^m)$。另一方面，任意 $t^{\lfloor n/2\rfloor}$ 的倍数在 $t^m$ 处的系数为零，而 $t^m$ 的该处系数是 $1$。故在整个大集上都无法让 $t^m$ 成为该项的倍数，得到 $\tau^m\notin(b_1)$。

</div>

## 第二章

[返回第二章习题](02_formal_power_series_and_adic_quotient.md#习题)

<div data-mb-solution="answer-ultra-02-geometric-series" data-mb-for="ultra-02-geometric-series">

**2.1。** 第 $j$ 个系数当 $n>j$ 时都是 $(-1)^j$，所以 $\Phi([x_n])=\sum_{j\ge0}(-1)^j T^j$。在 $A_n$ 内，$(1+t)x_n=1+(-1)^{n-1}t^n=1$，故 $[x_n]=(1+\tau)^{-1}$。在幂级数环中乘 $1+T$ 后，常数项为 $1$，其余第 $j\ge1$ 项是 $(-1)^j+(-1)^{j-1}=0$，故同样得到 $1$。

</div>

<div data-mb-solution="answer-ultra-02-finite-quotient" data-mb-for="ultra-02-finite-quotient">

**2.2。** $x=(1+\tau)+\varepsilon$，其中 $\varepsilon\ne0$ 且属于 $J$。因此 $\Phi(x)=1+T$，在 $A/\tau^2 A$ 的类通过式 (2.3) 对应 $1+T\bmod T^2$。差 $\varepsilon$ 非零，说明在 $A$ 中二者不同；差属于每个 $\tau^m A$，说明在所有这些固定阶数的商环中却相等。

</div>

<div data-mb-solution="answer-ultra-02-parity-kernel" data-mb-for="ultra-02-parity-kernel">

**2.3。** 每个 $t^{\lfloor n/2\rfloor}$ 的指数小于 $n$，所以 $z$ 非零。对固定 $j$，足够大的 $n$ 有 $\lfloor n/2\rfloor>j$，故相应第 $j$ 个系数的类为零，$\Phi(z)=0$。若 $n$ 偶数，$2\lfloor n/2\rfloor=n$，平方在 $A_n$ 中为零。若 $n$ 奇数，该指数为 $n-1$，平方等于这一坐标上的 $\varepsilon$。因而偶数指标集若是大集，则 $z^2=0$。奇数指标集若是大集，则 $z^2=\varepsilon$。两种情况恰有一种成立。

</div>

<div data-mb-solution="answer-ultra-02-compatible-truncations" data-mb-for="ultra-02-compatible-truncations">

**2.4。** 将 $c_{m+1}$ 模 $T^m$ 会删去最后的 $T^m$ 项，得到 $c_m$，故序列相容。每个固定系数均为 $1$，所以对应 $\sum_{j\ge0}T^j$。可以取 $[1+t+\cdots+t^{n-1}]$ 作为原像。两个原像的差必在 $\ker\Phi=J$，反过来把任何 $J$ 元素加到这个原像上仍保持像不变。

</div>

<div data-mb-solution="answer-ultra-02-prime-and-principal" data-mb-for="ultra-02-prime-and-principal">

**2.5。** 在 $K[[T]]$ 中，两个非零级数的首个非零系数分别在 $i,j$ 次。乘积在 $i+j$ 次的系数是两个非零域元素的积，更低次的系数都为零，故它是整环。因 $A/J$ 同构于它，$J$ 是素理想。

对非零理想 $I\subseteq K[[T]]$，在其所有非零元素中取首项次数最小的 $m$，相应元素写成 $T^m u$，其中 $u$ 常数项 $u_0\ne0$。$u$ 可逆，因为在 $uv=1$ 中先令 $v_0=u_0^{-1}$，然后第 $j\ge1$ 次方程的未知量 $v_j$ 的系数为 $u_0$，可逐次解出。故 $T^m\in I$，又由最小性所有 $I$ 的元素都被 $T^m$ 整除，于是 $I=(T^m)$。零理想也是主理想。因此 $A/J$ 是 Noether 环，而 $J$ 自身作为 $A$ 的理想仍不是有限生成的。

</div>
