# 第一章　标量读数何时决定范数意义的 Cauchy 展开

把 $z$ 送到序列 $(z,z^2,z^3,\ldots)$。在 $|z|<1$ 内，观察任意有限个坐标，很容易说每个坐标都可复微分。如果要一次控制整个序列，必须再回答这些差商能否在序列的范数下收敛。对一般 Banach 空间，我们甚至没有一套坐标可用，却仍能通过连续线性泛函读取任何一个方向。这里的关键不是把若干标量公式形式地排成向量，而是让所有单位读数的误差服从同一个估计。

## 由弱读数得到圆盘上的统一上界

令 $\Omega\subseteq\mathbb C$ 为开集，$Y$ 为复 Banach 空间，$Y^*$ 为其连续复线性对偶。说 $f:\Omega\to Y$ **弱全纯**，是指 $\lambda\circ f$ 对每个 $\lambda\in Y^*$ 都是标量全纯函数。说 $f$ **按范数全纯**，是指差商 $(f(z+h)-f(z))/h$ 在每个 $z$ 处有 $Y$ 范数极限。后一个条件立即推出前一个，因为连续线性泛函与取范数极限可交换。

**命题 1.1（弱全纯给出紧集上的范数界）。** 若 $f$ 弱全纯，则对每个紧集 $K\subset\Omega$，有 $\sup_{z\in K}\|f(z)\|<\infty$。

**证明。** 对每个 $z\in K$，把 $f(z)$ 视为连续线性映射 $J_z:Y^*\to\mathbb C$，令 $J_z(\lambda)=\lambda(f(z))$。因每个 $\lambda\circ f$ 都连续，其在 $K$ 上有界，故 $\{J_z:z\in K\}$ 逐点有界。$Y^*$ 是 Banach 空间，一致有界原理于是给出 $\sup_{z\in K}\|J_z\|<\infty$。复 Hahn–Banach 范数公式 $\sup_{\|\lambda\|\le1}|\lambda(y)|=\|y\|$ 给出所求结论。这里没有要求 $Y$ 自反，也没有将 $Y^{**}$ 中未知的极限直接认成 $Y$ 的向量。$\square$

## Cauchy 系数是范数积分

**定理 1.2（弱全纯与范数全纯等价）。** 若 $f$ 弱全纯，则它按范数全纯。具体地，对任意闭圆盘 $\overline D(a,r)\subset\Omega$，令 $M=\sup_{|w-a|\le r}\|f(w)\|$，有
$$
f(a+z)=\sum_{n=0}^\infty c_n z^n\quad (|z|<r),\qquad
c_n=\frac{1}{2\pi r^n}\int_0^{2\pi} f(a+re^{it})e^{-int}\,dt,\qquad
\|c_n\|\le Mr^{-n}.
$$
展开在每个较小闭圆盘上一致按范数收敛。

**证明。** 首先必须说明被积函数在 $Y$ 范数下连续。对任意 $\| \lambda\|\le1$ 与 $w\in \overline D(a,r/2)$，在以 $w$ 为中心、半径 $r/2$ 的小圆上应用标量 Cauchy 估计，得 $|(\lambda f)'(w)|\le 2M/r$。若 $u,v$ 同在半径 $r/2$ 的闭圆盘，沿连接线段积分，得 $|\lambda(f(u)-f(v))|\le (2M/r)|u-v|$。取所有单位泛函的上确界，给出同样的范数估计。每点都可作为某个闭圆盘的中心，因此 $f$ 在 $\Omega$ 上范数连续。

于是系数公式是连续 Banach 值函数的范数 Riemann 积分，存在性由完备性与 Riemann 和的 Cauchy 性保证。乘以任何连续线性泛函都可移入积分；取积分范数界得 $\|c_n\|\le Mr^{-n}$。固定 $0<r'<r$，$\sum\|c_n\|(r')^n$ 由几何级数控制，故向量级数在 $|z|\le r'$ 一致收敛。对它应用任意 $\lambda$，得到标量 Cauchy 系数给出的 $\lambda(f(a+z))$。泛函分离点，故向量级数等于 $f(a+z)$。尤其在中心处，减去 $c_0+c_1z$ 的余项不超过 $M(|z|/r)^2/(1-|z|/r)$，因此差商按范数收敛至 $c_1$。中心可任意选择，遂得范数全纯。反向已由线性泛函的连续性给出。$\square$

在 $c_0$ 中，记 $e_j$ 为第 $j$ 个单位向量，则 $f(z)=(z,z^2,\ldots)=\sum_{j\ge1}z^j e_j$。其项范数之和在 $|z|\le r'<1$ 上有统一几何界。尽管任意单个坐标都能延拓到全复平面，$z$ 从实轴趋向 $1$ 时整个序列却不可能在 $c_0$ 范数下有极限；如果存在极限，每个坐标都必须等于一，而常数一序列不属于 $c_0$。在后面讨论更大输入空间时，这种单个测试与统一上界的区别还会再次出现。

## 习题

<div data-mb-exercise="banach-scalar-monomial-cauchy-sharp">

**1.1** 取 $y\ne0$，$f(z)=z^k y$，$k\ge1$。在半径 $r$ 的圆盘上算出 $M$ 与所有 Taylor 系数，说明定理 1.2 的第 $k$ 个系数界可以精确取得。

</div>

<div data-mb-exercise="banach-scalar-c0-derivative">

**1.2** 对本章的 $f(z)=(z^j)_{j\ge1}$，计算零点处导数，并证明沿实轴趋于 $1$ 时，$f(z)$ 没有 $c_0$ 范数极限。

</div>

<div data-mb-exercise="banach-scalar-identity-theorem">

**1.3** 若两个 $Y$ 值弱全纯函数在某个点集上（该点集在共同连通域内有聚点）相等，证明它们在全域相等。

</div>

<div data-mb-exercise="banach-scalar-bounded-removable">

**1.4** 设 $f:0<|z|<r_0\to Y$ 弱全纯且 $\|f(z)\|\le M$。给出在 $0$ 的全纯延拓，并证明延拓的 $\|f(0)\|\le M$。提示：先在标量层使用可去奇点定理，再在任意半径 $0<r<r_0$ 的圆上积分得到向量系数。

</div>

<div data-mb-exercise="banach-scalar-polynomial-growth">

**1.5** 设 $f:\mathbb C\to Y$ 弱全纯，且对某个非负整数 $m$ 和常数 $C$，$\|f(z)\|\le C(1+|z|^m)$ 对所有 $z$ 成立。证明 $f$ 是次数不超过 $m$ 的 $Y$ 值多项式。

</div>
