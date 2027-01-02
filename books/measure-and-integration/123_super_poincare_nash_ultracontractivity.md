# 第一百二十三章　超 Poincaré 不等式、Nash 不等式与半群的超有界性

上一章由弱 Poincaré 不等式导出了重尾分布的长时间方差衰减估计。超 Poincaré 不等式则用可任意取小的能量系数和函数的 $L^1$ 范数控制 $L^2$ 范数。本章建立多项式型超 Poincaré 不等式、Nash 不等式与半群超有界性（ultracontractivity）之间的定量等价，并确定一维有限区间 Neumann 半群的最优短时间阶。

## 123.1 超 Poincaré 不等式及最优系数

设 $(X,\mu)$ 为概率空间，$A$ 为 $L^2(\mu)$ 上非负自伴算子，$P_t=e^{-tA}$ 是保持常数的对称 Markov 半群，因而在 $L^1,L^2,L^\infty$ 上均为收缩算子。本章先讨论实值函数；若取复函数空间，由 Markov 半群的正性有 $|P_tf|\le P_t|f|$ 几乎处处，故由实值函数得到的算子范数上界同样适用。实值函数的能量形式为

$$
\mathcal E(f)=\|A^{1/2}f\|_2^2,\qquad f\in D(A^{1/2}).
$$

例如上一章的一维扩散，能量为 $\int |f'|^2d\mu$。若对每个 $r>0$ 有有限的 $\beta(r)$ 使下列不等式对所有实值 $f\in D(A^{1/2})$ 成立，则称该形式满足超 Poincaré 不等式：

$$
\|f\|_2^2\le r\mathcal E(f)+\beta(r)\|f\|_1^2.
$$

因为 $P_t1=1$，由生成元的定义有 $1\in D(A)$ 且 $A1=0$；取 $f=1$ 可见 $\beta(r)\ge1$。最优系数由下式给出：

$$
\beta_*(r)=\sup_{0\ne f\in D(A^{1/2})}
\frac{\|f\|_2^2-r\mathcal E(f)}{\|f\|_1^2}.
$$

上确界允许为无穷。它关于 $r$ 非增且凸，因为各个测试函数给出斜率非正的仿射函数。普通 Poincaré 不等式用能量控制中心化函数的平方范数，不能保证任意小的 $r$ 对应的系数有限。对超 Poincaré 而言，$\beta(r)$ 在 $r\downarrow0$ 时的增长决定相应结论的短时间平滑估计。

## 123.2 由半群范数导出超 Poincaré 不等式

对 $t>0$ 定义 $B(t)=\|P_t\|_{L^1\to L^\infty}$，允许正无穷。若 $B(t)<\infty$，则对任意 $f\in D(A^{1/2})$ 的谱测度 $d\nu_f(\lambda)$，由 $1-e^{-t\lambda}\le t\lambda$ 得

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

若 $P_t$ 在每个正时间都从 $L^1$ 有界映入 $L^\infty$，称其具有超有界性（ultracontractivity，部分文献也称超收缩性；区别于第110章的 hypercontractivity）。该性质蕴含超 Poincaré 不等式；反之，仅由所有 $\beta(r)$ 有限一般不能推出超有界性，下一章将给出高斯半群的反例。

## 123.3 多项式型超 Poincaré 不等式与 Nash 不等式

取 $d>0$，假设存在 $K\ge1$，对于 $0<r\le1$ 有 $\beta_*(r)\le K r^{-d/2}$。对非零 $f$ 定义归一化量

$$
u=\frac{\|f\|_2^2}{\|f\|_1^2},\qquad
e=\frac{\mathcal E(f)}{\|f\|_1^2}.
$$

由概率归一化得 $u\ge1$。若 $u\ge2K$，选择 $r=(2K/u)^{2/d}\le1$，则 $\beta_*(r)\le u/2$，由超 Poincaré 不等式得

$$
e\ge\frac{u}{2r}
=\tfrac12(2K)^{-2/d}u^{1+2/d}.
$$

若 $u<2K$，则 $u^{1+2/d}\le (2K)^{2/d}u$。因此有常数 $C$ 只依赖 $d,K$，使

$$
\boxed{\|f\|_2^{2+4/d}\le C[\mathcal E(f)+\|f\|_2^2]\|f\|_1^{4/d}.}
$$

这称为概率空间上的非齐次 Nash 不等式；附加的 $\|f\|_2^2$ 项使非零常数函数亦满足不等式。

反之，若该 Nash 不等式对整个形式域以某个有限正常数 $C$ 成立，则 $u^{1+2/d}\le C(e+u)$。若 $u^{2/d}\ge 2C/r$ 且 $0<r\le1$，则 $e\ge C^{-1}u^{1+2/d}-u\ge (2/r-1)u\ge u/r$，故 $u\le re$。若 $u^{2/d}<2C/r$，则 $u<(2C/r)^{d/2}$。综合两种情形得到 $\beta_*(r)\le(2C)^{d/2}r^{-d/2}$。常数可取更大保证不小于一。由此多项式型超 Poincaré 不等式和非齐次 Nash 不等式的指数相同。

## 123.4 Nash 型半群范数估计

**定理。** 上述概率 Markov 半群的下列性质等价（常数可以不同）：

1. $0<r\le1$ 时 $\beta_*(r)\le K r^{-d/2}$；
2. 第3节的非齐次 Nash 不等式；
3. $0<t\le1$ 时 $\|P_t\|_{1\to\infty}\le C_d t^{-d/2}$。

**证明。** 第123.3节已证明第一、二项等价，第123.2节已证明第三项蕴含第一项，现证明第一项蕴含第三项。取非零实值 $f\in L^1\cap L^2$，令 $a=\|f\|_1$、$v(t)=\|P_t f\|_2^2/a^2$。对 $t>0$，谱定理给 $P_t f\in D(A^{1/2})$，且

$$
v'(t)=-2\mathcal E(P_t f)/a^2.
$$

$L^1$ 收缩性给出 $\|P_t f\|_1\le a$，故超 Poincaré 不等式给出 $v(t)\le r\mathcal E(P_t f)/a^2+Kr^{-d/2}$。若 $v(t)\ge2K$，取 $r=(2K/v(t))^{2/d}$，得

$$
v'(t)\le-c v(t)^{1+2/d},\qquad c=(2K)^{-2/d}.
$$

因为 $v$ 非增，当 $v(t)>2K$ 时从任意 $0<s<t$ 积分微分不等式 $(v^{-2/d})'\ge 2c/d$，令 $s\downarrow0$ 后有 $v(t)\le(2ct/d)^{-d/2}$；若函数值已降至阈值 $2K$ 以下，则使用常数上界 $2K$。故统一得到

$$
\|P_t f\|_2^2\le \max(2K,(2ct/d)^{-d/2})\|f\|_1^2 .
$$

由稠密性，上述 $L^1\to L^2$ 界延拓至全体 $L^1$；此延拓与 $L^1$ 收缩半群一致，因为概率空间 $L^2$ 收敛蕴含 $L^1$ 收敛。对称性与对偶性给出 $\|P_t\|_{2\to\infty}\le\|P_t\|_{1\to2}$。再用半群 $P_t=P_{t/2}P_{t/2}$，得

$$
\|P_t\|_{1\to\infty}\le\|P_{t/2}\|_{1\to2}^2\le C_d(1+t^{-d/2}).
$$

当 $0<t\le1$ 时即得第三项，证毕。应区分平方范数估计与 $L^1\to L^2$ 算子范数：后者的短时间估计中的幂次为 $t^{-d/4}$，而 $L^1\to L^\infty$ 范数上界的短时间阶为 $t^{-d/2}$。

## 123.5 有限区间 Neumann 半群的最优短时阶

取 $X=[0,1]$、Lebesgue 概率测度、对应 Neumann 生成元的二次型（形式定义域本身不要求边界导数为零） $\mathcal E(f)=\int_0^1|f'|^2$，定义域 $H^1(0,1)$。将区间划分为 $k$ 个长 $h=1/k$ 的等长区间 $I_j$，记其均值 $f_{I_j}=h^{-1}\int_{I_j}f$。由 Jensen 不等式及 Cauchy–Schwarz 不等式，对每个区间，

$$
\int_{I_j}|f-f_{I_j}|^2\le h^2\int_{I_j}|f'|^2 .
$$

事实上 $|f(x)-f(y)|^2\le h\int_{I_j}|f'|^2$，对 $y$ 取均值、再对 $x$ 积分即可。常数均值部分与零均值部分在 $L^2(I_j)$ 正交，所以

$$
\|f\|_2^2\le h^2\mathcal E(f)+h^{-1}\sum_j\left|\int_{I_j} f\right|^2
\le h^2\mathcal E(f)+k\|f\|_1^2.
$$

取 $k=\lceil r^{-1/2}\rceil$ 对 $r\le1$，得到 $\beta_*(r)\le2r^{-1/2}$。为证明同阶下界，取支撑在区间中心的分段线性三角函数：

$$
f_\ell(x)=(1-|x-1/2|/\ell)_+,\qquad 0<\ell\le1/2.
$$

直接积分得到 $\|f_\ell\|_1=\ell,\ \|f_\ell\|_2^2=2\ell/3,\ \mathcal E(f_\ell)=2/\ell$。对 $0<r\le1/24$，取 $\ell=\sqrt{6r}\le1/2$，得

$$
\beta_*(r)\ge\frac{2\ell/3-2r/\ell}{\ell^2}=\frac1{3\sqrt{6r}}.
$$

因此 $r\downarrow0$ 时 $\beta_*(r)\asymp r^{-1/2}$；第123.4节给出 Neumann 半群 $\|P_t\|_{1\to\infty}\lesssim t^{-1/2}$，而第123.2节的 $\beta_*(t)\le B(t)$ 给出同阶下界。该热半群的短时间估计直接由一维能量尺度导出，不需要预先使用显式反射热核公式。

![一维区间中心的两种三角测试函数](assets/figures/ch123-nash-tent-function.svg)

图123.1　固定函数高度为一，分别取支撑半宽 1/4、1/8。积分范数与平方范数随半宽线性减小，梯度能量则随半宽的倒数增长。由此可理解下界证明中应选择与 √r 同阶的半宽。

## 123.6 习题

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

计算区间三角测试函数的范数和能量，证明 $\beta_*(r)\gtrsim r^{-1/2}$，并解释为何热半群的短时间超有界性估计的指数同样不能降低。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十三章)
