# 习题解答

## 弱读数与 Cauchy 展开

<div data-mb-solution="banach-scalar-monomial-cauchy-sharp-answer" data-mb-for="banach-scalar-monomial-cauchy-sharp">

**1.1** 当 $|z|\le r$，$\|z^ky\|=|z|^k\|y\|$，其最大值 $M=r^k\|y\|$ 在边界取得。圆上的系数积分带有因子 $e^{i(k-n)t}$，对 $n\ne k$ 平均为零，对 $n=k$ 平均为一，得到 $c_k=y$，其余全为零。故 $\|c_k\|=Mr^{-k}$，所给常数不能统一缩小。

</div>

<div data-mb-solution="banach-scalar-c0-derivative-answer" data-mb-for="banach-scalar-c0-derivative">

**1.2** $f(0)=0$。当 $0<|z|<1$，$f(z)/z=(1,z,z^2,\ldots)$，与 $e_1$ 的范数差为 $\sup_{k\ge1}|z|^k=|z|$，所以导数为 $e_1$。假如 $z\uparrow1$ 时范数收敛到 $v\in c_0$，每个坐标泛函连续，遂有 $v_j=\lim_{z\uparrow1}z^j=1$，与 $v_j\to0$ 矛盾。

</div>

<div data-mb-solution="banach-scalar-identity-theorem-answer" data-mb-for="banach-scalar-identity-theorem">

**1.3** 对任意 $\lambda\in Y^*$，标量函数 $\lambda(f-g)$ 在给定点集上为零。由标量恒等定理，它在连通域上恒为零。于是对每个点，$f-g$ 被所有连续线性泛函送到零，只能是零向量。

</div>

<div data-mb-solution="banach-scalar-bounded-removable-answer" data-mb-for="banach-scalar-bounded-removable">

**1.4** 固定 $0<r<r_0$。定理 1.2 保证 $f$ 在圆 $|z|=r$ 上范数连续。定义
$$
c_n=\frac{1}{2\pi r^n}\int_0^{2\pi} f(re^{it})e^{-int}\,dt,\qquad
F(z)=\sum_{n\ge0}c_n z^n \quad (|z|<r).
$$
系数满足 $\|c_n\|\le Mr^{-n}$，故级数与其形式导数在每个较小圆盘上一致收敛，$F$ 按范数全纯。对每个 $\lambda$，$\lambda(f)$ 在穿孔圆盘上由 $M\|\lambda\|$ 控制，标量可去奇点定理使其延拓到全圆盘。延拓的 Taylor 系数正是 $\lambda(c_n)$，所以非零 $z$ 上 $\lambda(F(z))=\lambda(f(z))$，进而 $F(z)=f(z)$。将局部的 $F$ 与原 $f$ 拼接，便得到全 $|z|<r_0$ 的延拓。零处 $F(0)=c_0$，由积分界 $\|c_0\|\le M$。

</div>

<div data-mb-solution="banach-scalar-polynomial-growth-answer" data-mb-for="banach-scalar-polynomial-growth">

**1.5** 对原点的 Taylor 系数用任意 $r>0$ 的圆估计，得 $\|c_n\|\le C(1+r^m)/r^n$。若 $n>m$，让 $r\to\infty$ 得 $\|c_n\|=0$。由于每个复数都落在某个这样的圆内，定理 1.2 的局部表示处处给出同一个有限和 $\sum_{n=0}^m c_n z^n$。

</div>

## 无限维输入与切片

<div data-mb-solution="banach-slice-coordinate-exponential-answer" data-mb-for="banach-slice-coordinate-exponential">

**2.1** 对每个 $n\ge0$，定义 $P_n(h)_j=e^{a_j}h_j^n/n!$，其中 $P_0(h)_j=e^{a_j}$。每个 $n\ge1$ 的系数是连续齐次多项式，因为它由逐坐标乘积 $(u_1,\ldots,u_n)\mapsto(e^{a_j}u_{1,j}\cdots u_{n,j}/n!)_j$ 给出。若 $\|h\|_\infty\le R$，有 $\|P_n(h)\|_\infty\le e^{\|a\|_\infty}R^n/n!$，故向量级数一致绝对收敛，并逐坐标等于 $e^{a_j+h_j}$。一阶项是 $(e^{a_j}h_j)_j$。减去零阶与一阶后，当 $\|h\|_\infty\le1$，剩余项范数不超过 $e^{\|a\|_\infty}\|h\|_\infty^2\sum_{n\ge2}1/n!$，即得导数。

</div>

<div data-mb-solution="banach-slice-square-l2-l1-answer" data-mb-for="banach-slice-square-l2-l1">

**2.2** 取 $A(u,v)=(u_jv_j)_j$，由 Cauchy–Schwarz 有 $\|A(u,v)\|_1\le\|u\|_2\|v\|_2$，因此它连续、对称且两边皆复线性。展开逐坐标平方得
$$
f(a+h)=f(a)+2A(a,h)+A(h,h),\qquad
\|A(h,h)\|_1=\|h\|_2^2.
$$
故 $Df(a)h=2A(a,h)$，二阶齐次多项式为 $P_2(h)=A(h,h)$。复线性要求 $A(iu,v)=iA(u,v)$，而共轭的那一槽会把因子 $i$ 变为 $-i$；例如 $u_j\overline{u_j}=|u_j|^2$ 的对角值在乘 $i$ 时不变，$u_j^2$ 却变号。

</div>

<div data-mb-solution="banach-slice-cubic-polarization-answer" data-mb-for="banach-slice-cubic-polarization">

**2.3** 一个对称复三线性式是
$$
A(h,k,l)=\tfrac13(h_1k_1l_2+h_1l_1k_2+k_1l_1h_2).
$$
它连续，且在对角线上三项同为 $h_1^2h_2$。定理 2.1 的极化公式从对角值唯一恢复此式，也可比较 $P(sh+tk+ul)$ 的 $stu$ 系数，该系数必为 $6A(h,k,l)$。代入 $e_1,e_1,e_2$ 后只剩第一项，因此取 $1/3$。

</div>

<div data-mb-solution="banach-slice-directional-and-norm-gap-answer" data-mb-for="banach-slice-directional-and-norm-gap">

**2.4** $F(a+\zeta h)=(L(a)+\zeta L(h))^2$，这是整函数。在原点，沿固定 $h$ 的差商恰为 $\zeta L(h)^2$，故每个方向都趋到零。另一方面令 $h_j=e_j/j$，则 $\|h_j\|_2=1/j\to0$ 而 $F(h_j)=1$，所以 $F$ 在原点不连续。每条固定方向上的系数 $L(h)^2$ 是有限的，但把方向限制在单位球内仍可任意大；逐线趋零没有给出范数意义的统一余项控制。

</div>

<div data-mb-solution="banach-slice-c0-entire-series-answer" data-mb-for="banach-slice-c0-entire-series">

**2.5** 固定 $a\in c_0$，取 $N$ 使 $|a_j|\le1/4$ 对 $j>N$ 成立。在 $\|x-a\|_\infty\le1/4$ 时，$|x_j|\le1/2$ 在这条尾部成立。尾和由 $\sum_{j>N}2^{-j}$ 一致控制，有限头部在整个小球也有范数界，因此在每一点附近级数都一致绝对收敛且有界。沿任何仿射复直线，在每个参数的小邻域内可使用这样的球；各项是标量多项式，在小邻域一致收敛，故其和为全纯函数。由定理 2.1，$F$ 在整个 $c_0$ 上复 Fréchet 可微。

对固定 $h$，沿切片求原点导数时，由上面的局部一致收敛可用 Cauchy 积分逐项取一阶系数，故
$$
DF(a)h=\sum_{j\ge1}j a_j^{j-1}h_j,
$$
其中 $j=1$ 的系数是 $1$。这个级数对 $h$ 的线性性直观可见；它在范数下有界，因为尾部的系数绝对值和不超过 $\sum_{j>N}j(1/4)^{j-1}$，再加有限头部。因此沿线系数确实定义了全空间上的有界复线性导数。

</div>
