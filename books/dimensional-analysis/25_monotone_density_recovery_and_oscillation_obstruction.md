# 第二十五章　累计量的尺度已知道，什么时候才能读出当下速率

一份累计曲线可能很平滑，其斜率却在快节奏地上下抖动。因此从累计量的大尺度公式直接求导，看似省事，实际上可能读出一个根本不存在的点态极限。若速率最终单调，可以不用对余项求导：比较同一个点左右两个按比例放大的区间，区间平均会把这个点夹在中间。先让观测走向远处，再收紧比例，就能精确读出当下速率的常数。最后用一个始终为正的振荡例子，说明只有正性足够反推累计量，却不够反推每一时刻的速率。

## 25.1　用左右两份比例差商代替对渐近式求导

设 $f\ge0$ 局部可积，在足够大的 $x$ 上有一个单调代表，可以非增也可以非减。记 $U(x)=\int_0^x f(t)\,dt$。假设 $U$ 最终正，且
$$
        U(\lambda x)/U(x)\longrightarrow\lambda^\rho
                  \quad\text{对每个固定 }\lambda>0,\qquad \rho>0.
 \tag{25.1}
$$

**定理 25.1（单调密度的反推）。**
$$
                    f(x)\sim \rho\,U(x)/x .
 \tag{25.2}
$$

**证明。** 固定 $\lambda>1$，当 $x/\lambda$ 已进入单调区，若 $f$ 非减，则
$$
 \frac{U(x)-U(x/\lambda)}{x(1-\lambda^{-1})}
       \le f(x)\le
 \frac{U(\lambda x)-U(x)}{x(\lambda-1)} .
$$
这是点值与各侧区间平均的比较，不需要 $f$ 连续。若 $f$ 非增，不等号的上下位置反过来。将各项除以 $U(x)/x$，两个区间平均的极限为
$$
     \frac{1-\lambda^{-\rho}}{1-\lambda^{-1}},
       \qquad
     \frac{\lambda^\rho-1}{\lambda-1}.
$$
先令 $x\to\infty$，把点值比的上下极限夹在这两个数之间；再令 $\lambda\downarrow1$，二者都趋于 $\rho$。因此比的极限为 $\rho$，而 $\rho>0$ 才把它写成 (25.2) 的等价式。$\square$

如果保留同样条件、只改成 $\rho=0$，差商仍给 $xf(x)/U(x)\to0$，但此时不能写出与零“渐近相等”的主项。比如 $f(x)=(1+x)^{-1}$，$U(x)=\log(1+x)$，仍须看更低阶信息才读到 $f$ 的正的渐近常数。

## 25.2　低频变换到速率，多了一步且少一阶幂

在 $H(s)=\int_0^\infty e^{-st}f(t)\,dt$ 的情形，若已知
$$
               H(s)\sim C s^{-\rho}L(1/s),\qquad \rho>0,
$$
[第二十四章](24_positive_measure_laplace_tauberian_and_scaled_mass.md)先给 $U(x)\sim C x^\rho L(x)/\Gamma(1+\rho)$。若 $f$ 还最终单调，定理 25.1 才允许进一步得到
$$
                 f(x)\sim\frac{C}{\Gamma(\rho)}\,x^{\rho-1}L(x).
 \tag{25.3}
$$
常数用到了 $\Gamma(1+\rho)=\rho\Gamma(\rho)$。例如低频主项为 $6s^{-3}$，先给累计量 $x^3$，再给速率 $3x^2$，两步不能用同一个指数。

若去掉单调假设，取 $f(t)=1+\tfrac12\sin t$。它处处为正，且
$$
 U(x)=x+\tfrac12(1-\cos x)\sim x,\qquad
 H(s)=\frac1s+\frac1{2(1+s^2)}\sim\frac1s .
$$
但 $f(t)$ 在 $1/2$ 与 $3/2$ 间持续振荡，并不趋于一。这个例子与第二十四章完全相容：那一章恢复的是 $U$，不是点态的 $f$。积分掩盖的不是累计尺度，而是局部变化。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1　再算一个 Gamma 常数。** 若 $f$ 最终单调、$H(s)\sim12s^{-4}$，求 $U(x)$ 和 $f(x)$ 的主项，分别核对常数。

</div>

<div data-mb-exercise="ch25-ex02">

**25.2　单调方向也限制指数。** 在本章正速率情形，证明若最终非增，就不能有 $\rho>1$；若最终非减且 $U$ 以 (25.1) 的方式增长，则为什么不能有 $0<\rho<1$？

</div>

<div data-mb-exercise="ch25-ex03">

**25.3　振荡为什么在低频读数里几乎看不到。** 计算正文中 $\sin t$ 这一部分的 Laplace 变换，写出两个不同的趋于无穷的时刻子列，证明点态极限失败。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4　指数恰为零的速率。** 对 $f(x)=1/(1+x)$，求 $xf(x)/U(x)$ 的极限。说明这个极限为零不表示 $f$ 在任何一个有限 $x$ 为零。

</div>

<div data-mb-exercise="ch25-ex05">

**25.5　把区间平均换成离散差商。** 设 $a_n\ge0$ 最终单调，$U_n=\sum_{j=1}^n a_j$ 最终正，且固定 $\lambda>0$ 时 $U_{\lfloor\lambda n\rfloor}/U_n\to\lambda^\rho$、$\rho>0$。证明 $a_n\sim\rho U_n/n$。

</div>

[查看本章题解](SOLUTIONS.md#第二十五章)
