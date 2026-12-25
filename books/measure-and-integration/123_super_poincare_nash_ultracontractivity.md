# 第一百二十三章 超 Poincaré 不等式、Nash 准则与热半群的超收缩性

上一章的弱 Poincaré 准则描述了重尾概率的长时间方差衰减。若研究短时间内半群能否把高度集中的初值迅速平滑，则需要另一类不等式：用很小的能量系数和函数的 $L^1$ 范数控制 $L^2$ 范数。本章证明多项式型超 Poincaré 准则、Nash 不等式与超收缩性之间的定量等价，并在一维区间上给出匹配的尺度。

## 123.1 超 Poincaré 与普通谱隙的区别

设 $(X,\mu)$ 为概率空间，$A$ 为 $L^2(\mu)$ 上非负自伴算子，$P_t=e^{-tA}$ 是保常数的对称 Markov 半群，因而在 $L^1,L^2,L^\infty$ 上均为压缩。实函数能量形式为

$$
\mathcal E(f)=\|A^{1/2}f\|_2^2,\qquad f\in D(A^{1/2}).
$$

例如上一章的一维扩散，其能量就是 $\int |f'|^2d\mu$。称存在超 Poincaré 不等式，如果对每个 $r>0$ 有有限的 $\beta(r)$ 使

$$
\|f\|_2^2\le r\mathcal E(f)+\beta(r)\|f\|_1^2.
$$

取 $f=1$ 可见 $\beta(r)\ge1$。最佳常数由下式给出：

$$
\beta_*(r)=\sup_{0\ne f\in D(A^{1/2})}
\frac{\|f\|_2^2-r\mathcal E(f)}{\|f\|_1^2}.
$$

上确界允许为无穷。它关于 $r$ 非增且凸，因为各个测试函数给出斜率非正的仿射函数。普通 Poincaré 不等式只控制均值为零的方差，不能直接保证这里对任意小 $r$ 有限。对超 Poincaré 而言，$\beta(r)$ 在 $r\downarrow0$ 时的增长正是短时间平滑的尺度。

## 123.2 从半群界得到超 Poincaré

定义 $B(t)=\|P_t\|_{L^1\to L^\infty}$，允许无穷。若 $B(t)<\infty$，则对 $f$ 的谱测度 $d\nu_f(\lambda)$，由 $1-e^{-t\lambda}\le t\lambda$ 得

$$
\begin{aligned}
\|f\|_2^2-\langle f,P_t f\rangle
&=\int_0^\infty (1-e^{-t\lambda})\,d\nu_f(\lambda)\\
&\le t\mathcal E(f).
\end{aligned}
$$

而 $\langle f,P_tf\rangle\le\|f\|_1\|P_tf\|_\infty\le B(t)\|f\|_1^2$。因此

$$
\boxed{\beta_*(t)\le B(t).}
$$

若 $P_t$ 在每个正时间都从 $L^1$ 有界映入 $L^\infty$，称其具有超收缩性（ultracontractivity）。这一性质只要成立便给超 Poincaré；反过来一般不能仅凭所有 $\beta(r)$ 有限就保证超收缩性，下一章将用 Gaussian 半群说明区别。

## 123.3 多项式准则和 Nash 不等式

取 $d>0$，假设存在 $K\ge1$，对于 $0<r\le1$ 有 $\beta_*(r)\le K r^{-d/2}$。记对于非零 $f$ 的归一量

$$
u=\frac{\|f\|_2^2}{\|f\|_1^2},\qquad
e=\frac{\mathcal E(f)}{\|f\|_1^2}.
$$

概率归一化给 $u\ge1$。若 $u\ge2K$，选择 $r=(2K/u)^{2/d}\le1$，则 $\beta_*(r)\le u/2$，从超 Poincaré 得

$$
e\ge\frac{u}{2r}
=\tfrac12(2K)^{-2/d}u^{1+2/d}.
$$

若 $u<2K$，则 $u^{1+2/d}\le (2K)^{2/d}u$。因此有常数 $C$ 只依赖 $d,K$，使

$$
\boxed{\|f\|_2^{2+4/d}\le C[\mathcal E(f)+\|f\|_2^2]\|f\|_1^{4/d}.}
$$

这就是概率空间上的非齐次 Nash 不等式；附加的 $\|f\|_2^2$ 项使常数函数亦满足它。

反过来若此 Nash 不等式成立，则 $u^{1+2/d}\le C(e+u)$。若 $u^{2/d}\ge 2C/r$ 且 $0<r\le1$，则 $e\ge C^{-1}u^{1+2/d}-u\ge (2/r-1)u\ge u/r$，故 $u\le re$。若 $u^{2/d}<2C/r$，则 $u<(2C/r)^{d/2}$。合并得 $\beta_*(r)\le(2C)^{d/2}r^{-d/2}$。常数可取更大保证不小于一。由此多项式型超 Poincaré 和非齐次 Nash 在指数尺度上等价。

## 123.4 Nash 型半群平滑

**定理。** 上述概率 Markov 半群的下列性质等价（常数可以不同）：

1. $0<r\le1$ 时 $\beta_*(r)\le K r^{-d/2}$；
2. 第3节的非齐次 Nash 不等式；
3. $0<t\le1$ 时 $\|P_t\|_{1\to\infty}\le C_d t^{-d/2}$。

**证明。** 只剩证明第一项推出第三项，因为反向已经由谱估计给出。取非零 $f\in L^1\cap L^2$，令 $a=\|f\|_1$、$v(t)=\|P_t f\|_2^2/a^2$。对 $t>0$，谱定理给 $P_t f\in D(A^{1/2})$，且

$$
v'(t)=-2\mathcal E(P_t f)/a^2.
$$

$L^1$ 压缩给 $\|P_t f\|_1\le a$，故超 Poincaré 给 $v(t)\le r\mathcal E(P_t f)/a^2+Kr^{-d/2}$。若 $v(t)\ge2K$，取 $r=(2K/v(t))^{2/d}$，得

$$
v'(t)\le-c v(t)^{1+2/d},\qquad c=(2K)^{-2/d}.
$$

因为 $v$ 非增，当 $v(t)>2K$ 时从任意 $0<s<t$ 积分微分不等式 $(v^{-2/d})'\ge 2c/d$，令 $s\downarrow0$ 后有 $v(t)\le(2ct/d)^{-d/2}$；若阈值已降至 $2K$ 以下，直接用 $2K$。所以统一得到

$$
\|P_t f\|_2^2\le \max(2K,(2ct/d)^{-d/2})\|f\|_1^2 .
$$

由稠密性，该 $L^1\to L^2$ 界延拓至全体 $L^1$；此延拓与 $L^1$ 压缩半群一致，因为概率空间 $L^2$ 收敛蕴含 $L^1$ 收敛。对称性与对偶性给 $\|P_t\|_{2\to\infty}\le\|P_t\|_{1\to2}$。再用半群 $P_t=P_{t/2}P_{t/2}$，得

$$
\|P_t\|_{1\to\infty}\le\|P_{t/2}\|_{1\to2}^2\le C_d(1+t^{-d/2}).
$$

对 $0<t\le1$ 正是第三项，证毕。注意平滑的平方范数和 $L^1\to L^2$ 算子范数不同：后者的小时间幂次为 $t^{-d/4}$，而 $L^1\to L^\infty$ 为 $t^{-d/2}$。

## 123.5 一维区间上的锐阶例子

取 $X=[0,1]$、Lebesgue 概率测度、Neumann 能量 $\mathcal E(f)=\int_0^1|f'|^2$，定义域 $H^1(0,1)$。划分为 $k$ 个长 $h=1/k$ 的等长区间 $I_j$，记其均值 $f_{I_j}=h^{-1}\int_{I_j}f$。由 Jensen 和 Cauchy–Schwarz，对每个区间，

$$
\int_{I_j}|f-f_{I_j}|^2\le h^2\int_{I_j}|f'|^2 .
$$

事实上 $|f(x)-f(y)|^2\le h\int_{I_j}|f'|^2$，对 $y$ 取均值、再对 $x$ 积分即可。均值常数和零均值部分在 $L^2(I_j)$ 正交，所以

$$
\|f\|_2^2\le h^2\mathcal E(f)+h^{-1}\sum_j\left|\int_{I_j} f\right|^2
\le h^2\mathcal E(f)+k\|f\|_1^2.
$$

取 $k=\lceil r^{-1/2}\rceil$ 对 $r\le1$，得到 $\beta_*(r)\le2r^{-1/2}$。匹配下界来自支撑于区间中心的小三角函数：

$$
f_\ell(x)=(1-|x-1/2|/\ell)_+,\qquad 0<\ell\le1/2.
$$

直接积分给 $\|f_\ell\|_1=\ell,\ \|f_\ell\|_2^2=2\ell/3,\ \mathcal E(f_\ell)=2/\ell$。取 $\ell=\sqrt{6r}\le1/2$，得

$$
\beta_*(r)\ge\frac{2\ell/3-2r/\ell}{\ell^2}=\frac1{3\sqrt{6r}}.
$$

因此 $r\downarrow0$ 时 $\beta_*(r)\asymp r^{-1/2}$；第4节给 Neumann 半群 $\|P_t\|_{1\to\infty}\lesssim t^{-1/2}$，而第2节的 $\beta_*(t)\le B(t)$ 给匹配下界。此处热核短时间的幂次直接由局部一维能量尺度推出，不需要预先使用显式反射热核公式。

## 习题

<div data-mb-exercise="ch123-ex01">

证明 $\beta_*(r)$ 非增、凸且至少为一，并由谱定理推导 $\beta_*(t)\le\|P_t\|_{1\to\infty}$。

</div>

<div data-mb-exercise="ch123-ex02">

从多项式型超 Poincaré 准则推导非齐次 Nash 不等式，并且反向由该 Nash 不等式恢复相同指数的准则。

</div>

<div data-mb-exercise="ch123-ex03">

详细求解大于阈值时的半群微分不等式，给出 $L^1\to L^2$ 的短时范数上界，再利用对称性得到 $L^1\to L^\infty$ 上界。

</div>

<div data-mb-exercise="ch123-ex04">

证明等长区间划分的方差估计，并选合适的区间数给出 $\beta_*(r)\le2r^{-1/2}$。

</div>

<div data-mb-exercise="ch123-ex05">

计算区间三角测试函数的范数和能量，证明 $\beta_*(r)\gtrsim r^{-1/2}$，并解释为何热半群的短时超收缩指数同样不能降低。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十三章)
