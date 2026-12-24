# 第六十五章　圆周采样的 Taylor 系数混叠与噪声放大

前几章用 Leja 节点及完整单位根块构造解析插值多项式。对于完整均匀圆周采样，节点数据还可以通过离散 Fourier 求和直接转化为 Taylor 系数的估计值。但有限采样只能区分模采样点数的频率，因此高阶 Taylor 系数会混入低阶系数；如果采样圆较小，求高阶系数时还要除以较小的半径幂，造成噪声放大。本章给出精确的混叠公式、单个系数和截断多项式的共同误差界。

## 65.1 从连续的 Cauchy 积分到离散求和

设 $f(z)=\sum_{\ell\ge0}a_\ell z^\ell$ 在闭半径 $R>0$ 圆盘的邻域全纯，且 $\max_{|z|\le R}|f(z)|\le M$。由 Cauchy 系数估计，$|a_\ell|\le M R^{-\ell}$。固定 $0<r<R$，取 $\omega=e^{2\pi i/N}$，采样点为 $z_j=r\omega^j$（$0\le j<N$）。对 $0\le k<N$，定义精确数据的离散系数估计

$$
a_{k,N}=\frac1{N r^k}\sum_{j=0}^{N-1}f(r\omega^j)\omega^{-jk}.
$$

因为 Taylor 级数在采样圆上绝对一致收敛，代入后可以将有限求和与级数交换，使用单位根正交关系

$$
\frac1N\sum_{j=0}^{N-1}\omega^{j(\ell-k)}=
\begin{cases}
1,&\ell\equiv k\pmod N,\\
0,&\text{其他}.
\end{cases}
$$

因此

$$
a_{k,N}=a_k+\sum_{q=1}^\infty a_{k+qN}r^{qN}.
$$

这就是混叠恒等式：所有与 $k$ 模 $N$ 同余的更高 Taylor 次数都会叠加到低频的估计中。对次数不超过 $N-1$ 的多项式，后面的项皆为零，离散采样精确恢复全部系数。对一般解析函数，从 Cauchy 系数界得到

$$
|a_{k,N}-a_k|
\le MR^{-k}\frac{(r/R)^N}{1-(r/R)^N}.
$$

因此在固定 $r<R$ 时，混叠误差随着采样点数几何衰减。

## 65.2 数据扰动与独立的放大机制

设实际采样值为 $d_j=f(r\omega^j)+\eta_j$，其中 $|\eta_j|\le\varepsilon$。令

$$
\widehat a_{k,N}=\frac1{N r^k}\sum_{j=0}^{N-1}d_j\omega^{-jk}.
$$

直接三角不等式给出 $|\widehat a_{k,N}-a_{k,N}|\le\varepsilon r^{-k}$。此界对于任意复值数据扰动是锐的：例如选取 $\eta_j=\varepsilon\omega^{jk}$，则求和中的相位全部抵消，差恰为 $\varepsilon r^{-k}$。所以不论样本数多大，只要采用这一定义的估计器且允许任意逐点确定性误差，单个 $k$ 阶系数的最坏噪声放大不会因 $N$ 增大而自动消失。这与高阶混叠的几何下降是两个不同机制。

组合两个界得

$$
|\widehat a_{k,N}-a_k|
\le MR^{-k}\frac{(r/R)^N}{1-(r/R)^N}+\varepsilon r^{-k}.
$$

若 $r<1$，系数噪声上界随次数增长；若目标是恢复在一个更大的圆盘中的函数值，相对放大因子会包含目标半径与采样半径之比。

## 65.3 截断复原多项式

给定 $0\le m<N$，令 $\widehat P_m(z)=\sum_{k=0}^m\widehat a_{k,N}z^k$。在目标圆盘 $D_s=\{|z|\le s\}$、$0<s<R$ 上，将误差拆为 Taylor 截断、系数混叠以及噪声三部分：

$$
\begin{aligned}
\|f-\widehat P_m\|_{D_s}
&\le M\frac{(s/R)^{m+1}}{1-s/R}
+M\frac{(r/R)^N}{1-(r/R)^N}\sum_{k=0}^m(s/R)^k
+\varepsilon\sum_{k=0}^m(s/r)^k.
\end{aligned}
$$

第一项由 $\sum_{k>m}|a_k|s^k$ 的几何级数估计，第二、三项分别由上节两个系数界代入有限和而来。故可进一步写成

$$
\|f-\widehat P_m\|_{D_s}\le
\frac M{1-s/R}\left((s/R)^{m+1}
+\frac{(r/R)^N}{1-(r/R)^N}\right)
+\varepsilon\sum_{k=0}^m(s/r)^k.
$$

当 $s<r$ 时噪声项至多 $\varepsilon/(1-s/r)$；当 $s=r$ 时为 $\varepsilon(m+1)$；当 $s>r$ 时为 $\varepsilon((s/r)^{m+1}-1)/(s/r-1)$，可能快速增长。这最后一种情形正是从内圈数据向外延拓的不适定性。即使知道解析函数具有给定外圆盘上的上界，也需要合理选取恢复次数，下一章会建立对应的精确数量级。

## 65.4 精确单位根插值与几何级数实例

当 $m=N-1$ 时，$\widehat P_{N-1}$ 是采样节点的唯一插值多项式。理由是对每个采样点 $r\omega^j$，

$$
\widehat P_{N-1}(r\omega^j)=\frac1N
\sum_{\ell=0}^{N-1}d_\ell\sum_{k=0}^{N-1}\omega^{(j-\ell)k}=d_j.
$$

而 $N$ 个节点互异，次数不超过 $N-1$ 的插值多项式唯一。取 $m<N-1$ 时则为截断恢复，并不强求所有采样数据都精确通过。

作为可以完全计算混叠的例子，取 $f(z)=1/(1-z/L)$，其中 $L>R$ 为实数。Taylor 系数为 $a_k=L^{-k}$，所以精确离散系数为

$$
a_{k,N}=\sum_{q=0}^\infty L^{-(k+qN)}r^{qN}
=\frac{L^{-k}}{1-(r/L)^N}.
$$

全部低阶系数均带有同一个乘性偏差。这一例子直观展示了离散混叠，并可核对其量级确实是几何的，而不是某个多项式截断次数下的偶然相消。

## 65.5 习题

<div data-mb-exercise="ch65-ex01">

利用单位根正交性独立推导 $a_{k,N}$ 的精确混叠公式，解释 Taylor 次数不超过 $N-1$ 时为何没有混叠。

</div>

<div data-mb-exercise="ch65-ex02">

证明混叠误差界与独立的数据噪声界，并给出达到单个系数噪声界的一组复值扰动。

</div>

<div data-mb-exercise="ch65-ex03">

推导在目标圆盘 $D_s$ 上的三项误差分解。分别说明 $s<r$、$s=r$、$s>r$ 三种情况下噪声有限和的增长行为。

</div>

<div data-mb-exercise="ch65-ex04">

取 $f(z)=1/(1-z/3)$，采样半径 $r=1$，点数 $N=3$。求 $a_{0,3},a_{1,3},a_{2,3}$ 以及由它们得到的二次插值多项式，并验证在三个单位根处等于 $f$。

</div>

<div data-mb-exercise="ch65-ex05">

设 $r=1/2,R=2,s=1,N=4,m=2,M=1$，每点噪声不超过 $\varepsilon$。给出三个误差项的明确有理数或含 $\varepsilon$ 的表达式，并说明继续增加 $N$ 对噪声项的影响。

</div>

[本章习题解答](SOLUTIONS.md#第六十五章)
