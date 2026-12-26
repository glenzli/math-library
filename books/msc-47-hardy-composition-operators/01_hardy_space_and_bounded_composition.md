# 第一章　把圆盘重新取点，平方平均会放大多少

一个解析函数可以在圆盘里随处取值。若每个点的读数都改在另一个点取得，输出仍是解析函数，但这些取点可以向圆周集中，使圆上的平均大小变动。要判断这种变换能否对所有输入使用，先用 Taylor 系数规定输入和输出的范数，再比较它们的圆周平方平均。这个比较最终只需要知道圆心被送到哪里，因而给出了适用于任意解析圆盘自映射的有界性判据。

## 1.1 用系数或圆周平方平均测量大小

记 $\mathbb D=\{z\in\mathbb C:|z|<1\}$、$\mathbb T=\{|\zeta|=1\}$，在 $\mathbb T$ 上取概率测度 $d\sigma(e^{it})=dt/(2\pi)$。对 $f(z)=\sum_{n\geq0}a_nz^n$，定义 Hardy 空间

$$
H^2(\mathbb D)=\left\{f:\sum_{n\geq0}|a_n|^2<\infty\right\},
\qquad
\langle f,g\rangle_{H^2}=\sum_{n\geq0}a_n\overline{b_n},
$$

其中 $b_n$ 是 $g$ 的系数，内积对第一变量线性。每个平方可和序列都定义圆盘中的解析函数。的确，由 Cauchy–Schwarz，级数在每个较小闭圆盘上一致绝对收敛，且

$$
|f(w)|\leq\frac{\|f\|_{H^2}}{\sqrt{1-|w|^2}}\qquad(w\in\mathbb D).
$$

于是系数映射将 $H^2$ 等距地对应到 $\ell^2$，所以 $H^2$ 是 Hilbert 空间。Taylor 截断在范数中逼近 $f$，故解析多项式稠密。

对于任意圆盘解析函数 $F(z)=\sum_{n\geq0}c_nz^n$，当 $r<1$ 时级数在 $r\mathbb T$ 一致收敛。圆周指数的正交性因此给

$$
\int_{\mathbb T}|F(r\zeta)|^2\,d\sigma(\zeta)=\sum_{n\geq0}|c_n|^2r^{2n}.
$$

令 $r\uparrow1$，右侧单调趋于 $\sum_{n\geq0}|c_n|^2$，允许为无穷大。因此 $F$ 属于 $H^2$ 当且仅当各圆周平方平均有统一上界，范数平方是它们的上确界。比如 $F(z)=1/(1-z)$ 的每个系数都等于一，所以虽在圆盘内解析，却不属于 $H^2$。

## 1.2 先给多项式的模平方找一个调和上界

对 $w\in\mathbb D$，令 Poisson 核为

$$
P_w(\zeta)=\frac{1-|w|^2}{|\zeta-w|^2}
=1+\sum_{n\geq1}\bigl(\bar w^n\zeta^n+w^n\bar\zeta^n\bigr)
\qquad(\zeta\in\mathbb T).
$$

展开式由几何级数求和得到。$P_w\geq0$ 且 $\int P_w\,d\sigma=1$，逐项积分还给 $\int \zeta^nP_w(\zeta)\,d\sigma(\zeta)=w^n$ 对 $n\geq0$ 成立。对解析多项式 $p$，定义

$$
U_p(w)=\int_{\mathbb T}|p(\zeta)|^2 P_w(\zeta)\,d\sigma(\zeta).
$$

由于 $|p|^2$ 在圆周是有限三角多项式，Poisson 展开使 $U_p$ 成为常数和有限个 $w^n,\bar w^n$ 的实值组合，故它是某个解析多项式的实部。由 $p(w)=\int p(\zeta)P_w(\zeta)\,d\sigma(\zeta)$ 和概率加权的 Cauchy–Schwarz，

$$
|p(w)|^2\leq U_p(w).
$$

## 1.3 一般的解析自映射给出有界复合算子

设 $\varphi:\mathbb D\to\mathbb D$ 解析。定义复合算子 $C_\varphi f=f\circ\varphi$。首先在多项式上估计，再判定这个定义是否对整个 $H^2$ 给出有界算子。

**定理 1.1（复合算子的范数上界）。** 令 $a=\varphi(0)$。对所有 $f\in H^2$，$f\circ\varphi\in H^2$，且

$$
\|C_\varphi f\|_{H^2}^2
\leq \frac{1+|a|}{1-|a|}\|f\|_{H^2}^2 .
$$

若 $a=0$，则 $\|C_\varphi\|=1$。

**证明。** 对解析多项式 $p$，由上一节，$U_p\circ\varphi$ 是解析函数的实部。在半径 $r<1$ 的圆盘用调和平均值公式，得到

$$
\int_{\mathbb T}|p(\varphi(r\zeta))|^2\,d\sigma(\zeta)
\leq \int_{\mathbb T}U_p(\varphi(r\zeta))\,d\sigma(\zeta)=U_p(a).
$$

由于 $|\zeta-a|\geq1-|a|$，有 $P_a(\zeta)\leq(1+|a|)/(1-|a|)$。又因 $p$ 为多项式，$\int_{\mathbb T}|p(\zeta)|^2\,d\sigma(\zeta)=\|p\|_{H^2}^2$，故对 $r$ 取上确界即可给出多项式上的范数界。现在取 $f$ 的 Taylor 截断 $p_N$。线性和该界保证 $p_N\circ\varphi$ 在 $H^2$ 中为 Cauchy 列，设其极限为 $g$。每个点上的取值泛函有界，因此在固定 $w\in\mathbb D$，既有 $p_N(\varphi(w))\to g(w)$，又有 $p_N(\varphi(w))\to f(\varphi(w))$。故 $g=f\circ\varphi$，范数界也从极限得到。若 $a=0$，上界为一，而 $C_\varphi1=1$ 使范数至少为一。

**例 1.2（常值符号的精确范数）。** 若 $\varphi(z)=a$，$C_\varphi f$ 是常函数 $f(a)$。第 1.1 节给出的取值界是 $(1-|a|^2)^{-1/2}\|f\|_{H^2}$。取 $f(z)=1/(1-\bar a z)$ 时它恰好取等号，所以 $\|C_\varphi\|=(1-|a|^2)^{-1/2}$。这个例子的值域只有常数方向。

## 习题

<div data-mb-exercise="hardy-composition-01-01">

**1.1** 对 $a\in\mathbb D$，计算 $K_a(z)=1/(1-\bar a z)$ 的 $H^2$ 范数。证明 $f\mapsto f(a)$ 的范数恰为 $(1-|a|^2)^{-1/2}$，并给出一个范数为一的取等输入。

</div>

<div data-mb-exercise="hardy-composition-01-02">

**1.2** 对 $\varphi(z)=bz$，其中 $|b|\leq1$，求 $C_\varphi$ 的范数，以及它在闭子空间 $\{f:f(0)=0\}$ 上的限制范数。

</div>

<div data-mb-exercise="hardy-composition-01-03">

**1.3** 设整数 $m\geq2$，取 $\varphi(z)=z^m$。证明 $C_\varphi$ 是等距嵌入，写出它的值域和该值域的正交补，并判断它是否满射。

</div>

<div data-mb-exercise="hardy-composition-01-04">

**1.4** 取 $\varphi(z)=(1+z)/2$ 和 $f(z)=1+z$，计算 $\|C_\varphi f\|_{H^2}/\|f\|_{H^2}$。用这个输入判断 $C_\varphi$ 在此是否为压缩算子。

</div>

<div data-mb-exercise="hardy-composition-01-05">

**1.5** 令 $\varphi(z)=z/2$、$\psi(z)=(1+z)/2$。对 $f(z)=z$ 计算 $C_\varphi C_\psi f$ 与 $C_\psi C_\varphi f$。再证明 $\psi$ 的 $n$ 次迭代满足 $\psi^{\circ n}(0)=1-2^{-n}$，并用取值泛函给出 $\|C_\psi^n\|$ 随 $n$ 增长的一个下界。

</div>
