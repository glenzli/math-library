# 习题解答

## 第一章　时变有界扰动怎样生成演化族

<div data-mb-solution="sol-nae-01-scalar-time-shift" data-mb-for="nae-01-scalar-time-shift">

**1.1** 对 $T(t)=I$，温和方程是 $u(t)=x+\int_s^t r u(r)\,dr$。令 $c(t)=e^{(t^2-s^2)/2}$，则 $c(s)=1$、$c'(t)=tc(t)$。将导数积分得 $c(t)x=x+\int_s^t r c(r)x\,dr$，所以由唯一性 $U(t,s)=c(t)I$。从 $1$ 到 $2$ 的算子为 $e^{3/2}I$，从 $0$ 到 $1$ 的算子为 $e^{1/2}I$，两段时间同长但算子不同。

</div>

<div data-mb-solution="sol-nae-01-triangular-forcing" data-mb-for="nae-01-triangular-forcing">

**1.2** 因 $E_{21}$ 只把第一坐标送到第二坐标，第一分量不受积分项影响，故

$$
u_1(t)=e^{-(t-s)}x_1,\qquad
u_2(t)=e^{-2(t-s)}x_2
+x_1\int_s^t e^{-2(t-r)}\beta(r)e^{-(r-s)}\,dr.
$$

对 $W_1(t,s)$，在递推式中 $B(r)$ 的输出全在第二坐标轴上，后作用的 $T(t-r)$ 保持该坐标轴。所以 $W_1$ 的像包含在第二坐标轴中。下一次作用 $B(r)W_1(r,s)$ 时，$E_{21}$ 将第二坐标轴送到零，故 $W_2=0$。

</div>

<div data-mb-solution="sol-nae-01-order-reversal" data-mb-for="nae-01-order-reversal">

**1.3** 交换时段后，先作用 $I+E_{21}$、再作用 $I+E_{12}$，故

$$
\widetilde U(2,0)=(I+E_{12})(I+E_{21})
=\begin{pmatrix}2&1\\1&1\end{pmatrix}.
$$

它将 $(1,0)^{\mathsf T}$ 送到 $(2,1)^{\mathsf T}$。原次序的终态为 $(1,1)^{\mathsf T}$，新终态减原终态等于 $(1,0)^{\mathsf T}$。

</div>

<div data-mb-solution="sol-nae-01-operator-perturbation" data-mb-for="nae-01-operator-perturbation">

**1.4** 记 $D_j(t,s)=\|W_j(t,s)-\widetilde W_j(t,s)\|$。两级数第零项相同。将第 $j+1$ 项的差拆成 $B(W_j-\widetilde W_j)$ 和 $(B-\widetilde B)\widetilde W_j$ 两项，可得

$$
D_{j+1}(t,s)\le\int_s^t
M e^{\omega(t-r)}
\bigl(bD_j(r,s)+\delta\|\widetilde W_j(r,s)\|\bigr)\,dr.
$$

从 $D_0=0$ 得 $D_1(t,s)\le M^2\delta e^{\omega(t-s)}(t-s)$。归纳设对 $j\ge1$ 有

$$
D_j(t,s)\le j M^{j+1}b^{j-1}\delta
       e^{\omega(t-s)}\frac{(t-s)^j}{j!}.
$$

代入递推，再用 (1.3) 估计 $\widetilde W_j$，括号中两项的共同因子外分别有 $j$ 与 $1$。积分 $(r-s)^j$ 给下一项的阶乘分母，因此归纳成立。求和并消去因子 $j$ 后得到

$$
\sum_{j\ge1}D_j(t,s)
\le M^2\delta (t-s)e^{\omega(t-s)}
\sum_{k\ge0}\frac{(Mb(t-s))^k}{k!},
$$

这就是所述界。

</div>

<div data-mb-solution="sol-nae-01-series-truncation" data-mb-for="nae-01-series-truncation">

**1.5** 式 (1.3) 使截断后的范数误差至多为 $M e^{\omega(t-s)}\sum_{j\ge J+1}\beta^j/j!$。令 $j=J+1+k$，用 $(J+1+k)!\ge(J+1)!\,k!$，得

$$
\sum_{j\ge J+1}\frac{\beta^j}{j!}
\le\frac{\beta^{J+1}}{(J+1)!}\sum_{k\ge0}\frac{\beta^k}{k!}
=\frac{\beta^{J+1}e^\beta}{(J+1)!}.
$$

这也覆盖 $\beta=0$，此时尾项为零。

</div>

## 第二章　图范数、经典解与定义域反例

<div data-mb-solution="sol-nae-02-diagonal-heat-generator" data-mb-for="nae-02-diagonal-heat-generator">

**2.1** 差商各坐标趋于 $-n z_n$，所以若差商在 $\ell^2$ 中收敛，其极限只能是这条序列，且必须 $(n z_n)\in\ell^2$。反过来，若 $(n z_n)\in\ell^2$，用 $(1-e^{-nh})/h\le n$ 对第 $n$ 项差商作平方可和支配，便得到 $\ell^2$ 收敛。故 $D(A)=\{z:(n z_n)\in\ell^2\}$、$Az=(-n z_n)$。因 $e^{-nt}\le1$，$\|T(t)z\|_2\le\|z\|_2$ 与 $\|A T(t)z\|_2\le\|Az\|_2$ 同时成立，因此图范数也被压缩。

</div>

<div data-mb-solution="sol-nae-02-graph-bounded-rank-one" data-mb-for="nae-02-graph-bounded-rank-one">

**2.2** $e_2$ 的加权坐标只有一项非零，故 $e_2\in D(A)$。又 $Ae_2=-2e_2$，于是

$$
\|B(t)z\|_A=|\beta(t)z_1|(1+2)
\le3|\beta(t)|\|z\|_A.
$$

所以 $B(t)$ 保持定义域，图范数算子界可取 $3\sup_{[0,L]}|\beta|$。将估计用于 $B(t)-B(r)$，右端的系数变为 $3|\beta(t)-\beta(r)|$，由 $\beta$ 连续可知限制在图范数空间上甚至是算子范数连续的。

</div>

<div data-mb-solution="sol-nae-02-constant-rank-one" data-mb-for="nae-02-constant-rank-one">

**2.3** 第一坐标恒为 $1$，第二坐标是 $\int_0^t S(t-r)y\,dr=\int_0^t S(r)y\,dr$。写其第 $n$ 项为

$$
z_n(t)=\frac{e^{int}-1}{in}\,y_n .
$$

因 $|n z_n(t)|\le2|y_n|$，有 $z(t)\in D(A)$。强连续性给出 $\ell^2$ 值导数 $\dot z(t)=S(t)y$，其坐标为 $e^{int}y_n$。而第 $n$ 个坐标上的生成元作用是 $in z_n(t)=(e^{int}-1)y_n$，加上恒定扰动的 $y_n$ 得到同一导数，所以经典方程成立。这个例子里的恒定扰动对 $(1,0)$ 的值本身不在定义域内，但其时间积分有可和的加权坐标。

</div>

<div data-mb-solution="sol-nae-02-scalar-multiplier" data-mb-for="nae-02-scalar-multiplier">

**2.4** 令 $c(t,s)=e^{\int_s^t\beta(r)\,dr}$，则 $c(s,s)=1$ 且 $\partial_t c(t,s)=\beta(t)c(t,s)$。把 $u(r)=c(r,s)T(r-s)x$ 代入 (1.1)，利用半群关系，右端为

$$
T(t-s)x\left(1+\int_s^t\beta(r)c(r,s)\,dr\right)
=c(t,s)T(t-s)x.
$$

所以它给定了演化族。因为 $B(t)$ 只是标量乘法，它保持 $D(A)$ 且 $\|B(t)z\|_A=|\beta(t)|\|z\|_A$，在图空间上为算子范数连续。

</div>

<div data-mb-solution="sol-nae-02-smoothing-after-start" data-mb-for="nae-02-smoothing-after-start">

**2.5** $z$ 属于 $\ell^2$，且 $T(t)z$ 的第 $n$ 项为 $e^{-nt}/n$。乘 $n$ 后成为 $e^{-nt}$，对 $t>0$ 是平方可和的几何列，故 $T(t)z\in D(A)$。而 $t=0$ 的加权坐标均为 $1$，故 $z\notin D(A)$。按照生成元定义，若在 $t=0$ 存在 $X$ 值右导数，则差商的极限会给出 $z\in D(A)$，矛盾。

</div>
