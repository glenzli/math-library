# 第一章　反复用正核平均，怎样找到保持形状的函数

一道积分规则可以让每处读数都吸收到别处的贡献。把一条非负曲线送进去，再把总量调回一，便得到一条新的曲线。连续两轮的曲线可能还差得很远，但逐点相除后，可以看清哪些位置放大得快，哪些位置放大得慢。只要每次平均都保留同一份正的权重，这些放大倍数的最大差距就会缩小。沿着这个差距追踪下去，可以同时算出一个保持形状的正函数和它对应的放大倍数。

## 1.1 紧空间、满支撑与严格正核

设 $X$ 是非空紧度量空间，$\mu$ 是 $X$ 上的 Borel 概率测度，并有满支撑，即每个非空开集都具有正测度。令 $k\in C(X\times X;\mathbb R)$ 满足 $k(x,y)>0$。连续性和紧性给出统一常数

$$
m=\min_{x,y\in X}k(x,y)>0,\qquad M=\max_{x,y\in X}k(x,y)<\infty .
$$

对 $f\in C(X;\mathbb C)$，定义

$$
(Tf)(x)=\int_X k(x,y)f(y)\,d\mu(y),\qquad
\|f\|_\infty=\sup_{x\in X}|f(x)| .
$$

由紧空间上 $k$ 的一致连续性，$Tf$ 连续。在积分中取绝对值直接得 $\|Tf\|_\infty\leq M\|f\|_\infty$。实函数的非负性按逐点理解。如果 $f\geq0$ 连续且 $f\ne0$，则 $f$ 在某个非空开集上有正下界，满支撑保证 $\int f\,d\mu>0$。因此

$$
m\int f\,d\mu\leq Tf(x)\leq M\int f\,d\mu\qquad(x\in X).
$$

特别地，$T$ 把这样的 $f$ 送到处处严格正的函数。取极限时使用 $C(X;\mathbb C)$ 的上确界范数。紧性保证其中的连续函数均有界，而上确界范数下的 Cauchy 列一致收敛，极限仍连续。

## 1.2 每份平均都含有同一块概率质量

对有界函数 $F:X\to\mathbb C$，定义其值域直径 $D(F)=\sup_{x,z\in X}|F(x)-F(z)|$。它对实函数等于上确界减下确界。

**引理 1.1（带公共权重的平均压缩直径）。** 给定概率测度 $\sigma$、一个常数 $0<\delta<1$，以及每个 $x$ 对应的概率密度 $p_x$，满足 $p_x\geq\delta$ 且 $\int p_x\,d\sigma=1$。若 $AF(x)=\int Fp_x\,d\sigma$，则对有界 Borel 函数 $F$，

$$
D(AF)\leq (1-\delta)D(F),\qquad \|AF-F\|_\infty\leq D(F).
$$

对实函数，$AF$ 的每个值还介于 $F$ 的下确界和上确界之间。

**证明。** 写 $p_x=\delta+(1-\delta)q_x$，其中 $q_x=(p_x-\delta)/(1-\delta)$ 是非负概率密度。两处 $AF(x),AF(z)$ 相减时，常数项 $\delta\int F\,d\sigma$ 消去。其余差可用乘积概率改写为

$$
AF(x)-AF(z)=(1-\delta)\int_X\int_X (F(y)-F(t))q_x(y)q_z(t)\,d\sigma(y)\,d\sigma(t).
$$

取绝对值给出直径界。这一步对复函数也成立。对第二条，直接写 $AF(x)-F(x)=\int(F(y)-F(x))p_x(y)\,d\sigma(y)$。实函数的上下界来自概率平均。

## 1.3 相邻两轮相除，再把总量调回一

从 $v_0=1$ 出发令 $v_{n+1}=Tv_n$，记 $A_n=\int v_n\,d\mu$、$g_n=v_n/A_n$。各 $v_n$ 处处严格正。相邻迭代的比值记为 $r_n=v_{n+1}/v_n$，其最小值和最大值分别记为 $a_n,b_n$。固定

$$
\delta=\frac{m}{2M},\qquad q=1-\delta .
$$

**定理 1.2（严格正特征函数的构造）。** 区间 $[a_n,b_n]$ 嵌套，且 $b_n-a_n\leq q^n(b_0-a_0)$。它们的公共点 $\lambda\in[m,M]$ 满足 $r_n\to\lambda$ 一致收敛。归一化的 $g_n$ 在上确界范数中趋于一个 $\phi\in C(X;\mathbb R)$，并有

$$
\int\phi\,d\mu=1,\qquad \phi(x)\geq m/M,\qquad T\phi=\lambda\phi .
$$

**证明。** 令 $d\sigma_n=g_n\,d\mu$，它是概率测度。用 $v_{n+1}=r_n v_n$ 代入下一轮，得到

$$
r_{n+1}(x)=\frac{T(r_n v_n)(x)}{Tv_n(x)}
=\int r_n(y)\frac{k(x,y)}{Tg_n(x)}\,d\sigma_n(y).
$$

密度的积分为一，且 $Tg_n(x)\leq M$，故密度至少 $m/M\geq\delta$。引理 1.1 的实平均界给区间嵌套，直径界给 $b_{n+1}-a_{n+1}\leq q(b_n-a_n)$。又 $m\leq r_0=T1\leq M$，所以两个端点收敛到同一个 $\lambda$，而 $r_n$ 一致收敛到它。

记 $\gamma_n=A_{n+1}/A_n=\int r_n g_n\,d\mu$。它落在 $[a_n,b_n]$，且 $g_{n+1}=Tg_n/\gamma_n=r_n g_n/\gamma_n$。对所有 $n$ 有 $m/M\leq g_n\leq M/m$。对 $n=0$ 这是因为 $g_0=1$，其余情形则由 $m\leq Tg_{n-1}\leq M$ 与 $\gamma_{n-1}\in[m,M]$ 可见。于是

$$
\|g_{n+1}-g_n\|_\infty
\leq\frac{M}{m^2}(b_n-a_n)
\leq\frac{M}{m^2}q^n(b_0-a_0).
$$

几何级数可和，因此 $g_n$ 在完备的有界连续函数空间中收敛。它的极限 $\phi$ 继承积分一和正下界。由 $T$ 连续、$\gamma_n\to\lambda$ 及 $Tg_n=\gamma_n g_{n+1}$，得到特征方程。

**例 1.3（两轮给一个可验的夹逼）。** 在 $[0,1]$ 用 Lebesgue 概率与 $k(x,y)=2+x-y$。直接积分得到 $v_1(x)=3/2+x$、$v_2(x)=35/12+2x$。第一轮给区间 $[3/2,5/2]$，而 $v_2/v_1$ 的导数为 $(1/12)/(3/2+x)^2>0$，所以第二轮将 $\lambda$ 夹在 $35/18$ 和 $59/30$ 之间。计算时只需求两次积分和两个端点值。

## 习题

<div data-mb-exercise="positive-integral-01-01">

**1.1** 在 $X=[0,1]$ 上用 $\mu=\delta_0$、$k(x,y)=1+x+y$。找一个非零非负的连续函数 $f$ 使 $Tf=0$，并指出满支撑在第 1.1 节的哪条结论中使用。

</div>

<div data-mb-exercise="positive-integral-01-02">

**1.2** 若 $k(x,y)=a(x)b(y)$，其中 $a,b$ 连续且严格为正，求归一化正特征函数和特征值，并证明从任一非零非负连续函数出发，一次归一化后就得到该特征函数。

</div>

<div data-mb-exercise="positive-integral-01-03">

**1.3** 在 $[0,1]$ 用 Lebesgue 概率和核 $k(x,y)=1+x+xy$。将 $T$ 限在仿射函数空间，写出矩阵并求两个特征值，确定其中哪一个对应严格正特征函数。

</div>

<div data-mb-exercise="positive-integral-01-04">

**1.4** 对任一非零非负连续函数 $f$，用定理 1.2 的 $\phi$ 作比较，证明 $\left(\int T^nf\,d\mu\right)^{1/n}\to\lambda$。提示是先对 $Tf$ 建立上下两个正倍数的比较。

</div>

<div data-mb-exercise="positive-integral-01-05">

**1.5** 已算出第 $n$ 轮的 $a_n,b_n$，证明归一化函数的误差满足 $\|g_n-\phi\|_\infty\leq (M/m^2)(b_n-a_n)/(1-q)$。说明 $b_n=a_n$ 时算法已经找到了特征函数。

</div>
