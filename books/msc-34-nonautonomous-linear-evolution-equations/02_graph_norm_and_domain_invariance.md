# 第二章　图范数、经典解与定义域反例

积分方程允许从空间里的任意向量出发。要在每个时刻直接读出导数，还得确认状态一直可以代入半群的生成元。这个要求涉及另一套范数，它同时衡量状态与生成元的作用。若时变算子在这套范数中也连续而有界，可以把上一章的迭代搬到定义域中。最后考察一族秩一扰动，看看只知道原空间里的算子范数连续时，定义域会在什么地方失去保持。

## 2.1 生成元上的半群

沿用[第一章](01_bounded_time_dependent_perturbations.md)的 $X,T,B,L$。令 $A$ 为 $T$ 的生成元，即

$$
D(A)=\left\{x\in X:\lim_{h\downarrow0}\frac{T(h)x-x}{h}
\text{ 在 }X\text{ 中存在}\right\},\qquad
Ax=\lim_{h\downarrow0}\frac{T(h)x-x}{h}.
$$

在 $D(A)$ 上取图范数 $\|x\|_A=\|x\|+\|Ax\|$。

<a id="nonautonomous-generator-graph-space"></a>

**命题 2.1（图范数空间的强连续半群）。** $A$ 是闭算子，因而 $D(A)$ 在图范数下完备。对每个 $t\ge0$，有 $T(t)D(A)\subset D(A)$ 且 $A T(t)x=T(t)Ax$ 对 $x\in D(A)$ 成立。将 $T$ 限制到图范数空间后，仍是强连续半群，并保留 $\|T(t)x\|_A\le M e^{\omega t}\|x\|_A$。

**证明。** 对 $x\in D(A)$，半群关系将 $(T(h)T(t)x-T(t)x)/h$ 写为 $T(t)(T(h)x-x)/h$。令 $h\downarrow0$，得保域及交换等式。类似地，$t\mapsto T(t)x$ 的右导数是 $T(t)Ax$。当 $t>0$ 时，左差商为 $T(t-h)(T(h)x-x)/h$，也趋于 $T(t)Ax$，这里使用了强连续性与局部有界性。积分这个连续导数得到

$$
T(h)x-x=\int_0^h T(r)Ax\,dr\qquad(x\in D(A)).
\tag{2.1}
$$

若 $x_n\in D(A)$、$x_n\to x$、$Ax_n\to y$ 都在 $X$ 中成立，则在式 (2.1) 中由局部有界性取极限，得到 $T(h)x-x=\int_0^hT(r)y\,dr$。除以 $h$ 后令 $h\downarrow0$，由 $T(0)=I$ 和强连续性得 $x\in D(A)$ 且 $Ax=y$。这是闭性。图范数 Cauchy 序列的函数值与 $A$ 值在 $X$ 各自收敛，闭性保证其极限仍在图中，所以图空间完备。

最后，$T(t)$ 对图范数的界由 $T(t)x$ 和 $A T(t)x=T(t)Ax$ 分别估计得到。对每个固定 $x\in D(A)$，这两条向量轨道在 $X$ 中连续，因此 $T(t)x$ 在图范数中连续。$\square$

## 2.2 哪些条件使温和解成为经典解

对 $0\le s<L$，称 $u$ 是 $[s,L]$ 上的经典解，若 $u$ 在 $X$ 中连续可微（端点用单侧导数），每个 $u(t)$ 都在 $D(A)$，并且

$$
u(s)=x,\qquad u'(t)=Au(t)+B(t)u(t).
\tag{2.2}
$$

<a id="nonautonomous-graph-norm-classical-solution"></a>

**定理 2.2（图范数条件下的经典解）。** 设在第一章的假设之外，还对每个 $t\in[0,L]$ 有 $B(t)D(A)\subset D(A)$，限制 $t\mapsto B(t)|_{D(A)}$ 在图范数空间上强连续，并且存在 $b_A<\infty$ 使

$$
\|B(t)y\|_A\le b_A\|y\|_A
\qquad(y\in D(A),\ 0\le t\le L).
$$

则对每个 $0\le s<L$、$x\in D(A)$，温和解 $U(t,s)x$ 同时是唯一经典解，并按图范数在 $[s,L]$ 连续。

**证明。** 用命题 2.1 的图范数半群和上述限制后的 $B$，在图范数 Banach 空间上应用定理 1.1。这样得到一个在图范数中连续的温和解。它在 $X$ 中也满足同一积分方程，因为连续的嵌入 $D(A)\to X$ 与逐向量积分交换。由第一章的唯一性，这就是 $U(t,s)x$。

若 $t<L$ 且 $h>0$ 足够小，利用第一章在 $t$ 处拆开历史的公式，

$$
\frac{u(t+h)-u(t)}h
=\frac{T(h)u(t)-u(t)}h
+\frac1h\int_t^{t+h}T(t+h-r)B(r)u(r)\,dr .
$$

第一项趋于 $Au(t)$。第二项趋于 $B(t)u(t)$，因为 $B(r)u(r)$ 在 $X$ 中连续，且在区间缩到一点时 $T(t+h-r)$ 强趋于恒等，并有统一算子界。对左差商，第一项改为 $h^{-1}(T(h)u(t-h)-u(t-h))$。用 (2.1) 写为 $h^{-1}\int_0^h T(r)Au(t-h)\,dr$，由 $Au(t-h)\to Au(t)$ 得同一极限。相随的积分项仍趋于 $B(t)u(t)$。于是 $u$ 满足 (2.2)，且右端连续。

反过来，如果 $u$ 是任意经典解，固定 $t$，对 $r\mapsto T(t-r)u(r)$ 在 $s<r<t$ 求导。用 $u(r)\in D(A)$ 和 $T$ 的强导数公式，得到导数 $T(t-r)(u'(r)-Au(r))=T(t-r)B(r)u(r)$。此导数连续到两端。积分便得 (1.1)，第一章的唯一性遂给出经典解唯一。$\square$

## 2.3 一个范数连续扰动把状态推出定义域

<a id="nonautonomous-rank-one-domain-loss"></a>

**命题 2.3（定义域保持可以失效）。** 存在 Hilbert 空间上的强连续等距半群与算子范数连续且一致有界的秩一扰动 $B(t)$，使某个 $x\in D(A)$ 对应的温和解在每个 $t>0$ 都不属于 $D(A)$。

**证明。** 取 $X=\mathbb C\oplus\ell^2(\mathbb N)$，用通常的平方和范数，令

$$
S(t)z=(e^{int}z_n)_{n\ge1},\qquad
T(t)(c,z)=(c,S(t)z).
$$

各坐标上的因子模长为一，给出等距半群。对固定 $z$，强连续性由逐项连续和 $\ell^2$ 支配收敛得出。其生成元为

$$
A(c,z)=(0,(in z_n)_{n\ge1}),\qquad
D(A)=\mathbb C\oplus\{z:(n z_n)_{n\ge1}\in\ell^2\}.
$$

若生成元差商在 $X$ 中收敛，逐坐标极限强迫 $(in z_n)$ 属于 $\ell^2$。反过来，若该加权序列属于 $\ell^2$，用 $|e^{inh}-1|\le nh$ 及逐坐标收敛，得差商的强收敛。故定义域恰如上式。

取 $y=(1/n)_{n\ge1}\in\ell^2$，但 $(n y_n)\notin\ell^2$。定义 $B(t)(c,z)=(0,c S(t)y)$。它的值域是一维的，范数恒为 $\|y\|_2$，且 $\|B(t)-B(r)\|=\|S(t)y-S(r)y\|_2$，所以算子范数连续。从 $x=(1,0)\in D(A)$ 出发，温和方程的第一坐标始终为 $1$，第二坐标由 (1.1) 精确给出

$$
\int_0^tS(t-r)S(r)y\,dr
=\int_0^t S(t)y\,dr=t S(t)y .
$$

对任何 $t>0$，这一向量的加权坐标模长均为 $t$，所以它不在生成元的定义域中。若存在同初值经典解，定理 2.2 证明中的反向推导会使它成为这一温和解，矛盾。$\square$

## 习题

<div data-mb-exercise="nae-02-diagonal-heat-generator">

**2.1** 在 $\ell^2(\mathbb N)$ 上取 $T(t)z=(e^{-nt}z_n)_{n\ge1}$。从右差商直接确定 $D(A)$ 与 $Az$，并检查 $T(t)$ 在对应图范数下为压缩。

</div>

<div data-mb-exercise="nae-02-graph-bounded-rank-one">

**2.2** 沿用习题 2.1。令 $B(t)z=\beta(t)z_1 e_2$，其中 $\beta$ 连续、$e_2$ 为第二个坐标向量。验证定理 2.2 的图范数条件，并给出 $\|B(t)\|_{D(A)\to D(A)}$ 的一个上界。

</div>

<div data-mb-exercise="nae-02-constant-rank-one">

**2.3** 在命题 2.3 的空间和半群上，改取恒定扰动 $B(c,z)=(0,c y)$，$y_n=1/n$。从 $(1,0)$ 出发，算出温和解的第二坐标，并检验它在每个 $t\ge0$ 都属于定义域。再验证经典方程。

</div>

<div data-mb-exercise="nae-02-scalar-multiplier">

**2.4** 对任意第一章的半群，假设 $B(t)=\beta(t)I$ 且 $\beta$ 连续。验证 $U(t,s)=e^{\int_s^t\beta(r)\,dr}T(t-s)$，并解释定理 2.2 的图范数条件如何在这个例子里得到。

</div>

<div data-mb-exercise="nae-02-smoothing-after-start">

**2.5** 沿用习题 2.1，取 $B=0$ 与初值 $z_n=1/n$。证明 $T(t)z\in D(A)$ 对每个 $t>0$ 都成立，但在 $t=0$ 的 $X$ 值右导数不存在。

</div>
