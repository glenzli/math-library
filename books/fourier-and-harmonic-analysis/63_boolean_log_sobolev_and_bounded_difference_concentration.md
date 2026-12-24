# 第六十三章　布尔立方体的对数 Sobolev 不等式与有界差集中

上一章的超收缩不等式说明，同一个噪声作用因子可以在所有立方体维数上提升函数的积分能力。现在从熵与坐标差分的关系出发，证明一个同样与维数无关的对数 Sobolev 不等式。它能够进一步控制实值函数的指数矩：若单独改变任一坐标只引起有限的数值变化，则函数值围绕均值具有高斯型尾界。这是有限乘积空间中将局部变化量转化为全局集中现象的基本途径。

## 63.1 离散梯度与熵

沿用均匀概率测度和实值函数的设定。记 $x^{(i)}$ 为将 $x$ 的第 $i$ 坐标翻转后的点，定义

$$
D_i f(x)=\tfrac12(f(x)-f(x^{(i)})),\qquad
\mathcal E(f)=\sum_{i=1}^n\mathbb E (D_i f)^2.
$$

在字符基下，$D_i\chi_S=\chi_S$ 若 $i\in S$，否则为零；因此 $\mathcal E(f)=\sum_S|S|\,|\widehat f(S)|^2$。对非负函数 $u$，定义自然对数的熵泛函

$$
\operatorname{Ent}(u)=\mathbb E[u\log u]-(\mathbb E u)\log(\mathbb E u),
$$

约定 $0\log0=0$。它由 $t\log t$ 的凸性而非负，并且满足 $\operatorname{Ent}(cu)=c\operatorname{Ent}(u)$ 对 $c\ge0$ 成立（在 $c=0$ 时两边为零）。这里它和上一章之前的概率分布 Shannon 熵不是相同的符号约定；它是非负函数相对均值的归一化凸性差。

## 63.2 两点空间上的精确常数

在单一坐标空间上，我们证明

$$
\operatorname{Ent}(f^2)\le2\,\mathbb E(D_1f)^2.
$$

设 $f$ 的两个取值为 $a,b$。右侧是 $(a-b)^2/2$，左侧只依赖 $a^2,b^2$。由 $||a|-|b||\le|a-b|$，可只考虑 $a,b\ge0$。两者都为零时显然；否则由齐次性归一化到 $(a^2+b^2)/2=1$，并交换 $a,b$ 使 $a\ge b$。令 $a^2=1+t$、$b^2=1-t$，其中 $0\le t\le1$，所求化为

$$
H(t)=\tfrac12((1+t)\log(1+t)+(1-t)\log(1-t))
\le 1-\sqrt{1-t^2}.
$$

对 $0\le t<1$，$H'(t)=\tfrac12\log((1+t)/(1-t))$，右端导数为 $t/\sqrt{1-t^2}$。两导数在零相等，且其进一步导数分别为 $(1-t^2)^{-1}$ 和 $(1-t^2)^{-3/2}$，后者不小于前者。因此原不等式由先后两次积分得到。$t=1$ 由连续性成立。常数二不能缩小：当 $t\to0$ 时 $H(t)=t^2/2+O(t^4)$，而 $1-\sqrt{1-t^2}=t^2/2+O(t^4)$，二者之比趋一；右端正是原式的 $2\mathbb E(D_1f)^2$。

## 63.3 熵的乘积化

对两个有限概率空间的积，记 $\operatorname{Ent}_x$、$\operatorname{Ent}_y$ 为固定另一个变量时的局部熵。将定义展开，得到精确恒等式

$$
\operatorname{Ent}_{x,y}(u)
=\mathbb E_y\operatorname{Ent}_x(u)
+\operatorname{Ent}_y(\mathbb E_x u).
$$

在固定有限概率空间上，$\operatorname{Ent}$ 是非负函数 $u$ 的凸泛函。可先在逐点严格正的函数处验证：以实函数 $v$ 为方向，其二阶方向导数为

$$
\mathbb E\frac{v^2}{u}-\frac{(\mathbb E v)^2}{\mathbb E u}\ge0
$$

（由 $v/\sqrt u$ 与 $\sqrt u$ 的 Cauchy–Schwarz）。再让 $u$ 加上正的小常数趋于零，用连续性延拓到整个非负锥。故 Jensen 不等式给出 $\operatorname{Ent}_y(\mathbb E_x u)\le\mathbb E_x\operatorname{Ent}_y(u)$。将该关系按坐标数归纳，可以得到

$$
\operatorname{Ent}(u)\le\sum_{i=1}^n\mathbb E_{x_{\ne i}}\operatorname{Ent}_{x_i}(u).
$$

具体来说，对前 $n-1$ 个坐标与最后一坐标应用两空间不等式，再对第一项固定末坐标归纳；所得各项正是固定全部其余坐标时的单坐标熵。将 $u=f^2$ 代入，逐项使用两点不等式并取剩余坐标的期望，即得到布尔立方体的对数 Sobolev 不等式

$$
\operatorname{Ent}(f^2)\le2\sum_i\mathbb E(D_i f)^2
=2\sum_S|S|\,|\widehat f(S)|^2.
$$

它的常数与 $n$ 无关，且一坐标的极限取等例子已证明常数不能缩小。

## 63.4 有界坐标差导致指数矩控制

设 $F:\Omega_n\to\mathbb R$，并假设对某些 $c_i\ge0$ 有 $|F(x)-F(x^{(i)})|\le c_i$ 对所有 $x$ 成立。记 $C=\sum_i c_i^2$。对任意实数 $\lambda$，取 $f=e^{\lambda F/2}$。对实数 $a,b$，沿线段积分并使用 Cauchy–Schwarz 与指数函数凸性，有

$$
(e^a-e^b)^2
\le(a-b)^2\int_0^1 e^{2(sa+(1-s)b)}ds
\le(a-b)^2\frac{e^{2a}+e^{2b}}2.
$$

将 $a=\lambda F(x)/2$、$b=\lambda F(x^{(i)})/2$ 代入，并记住 $D_i f$ 是差的二分之一，得到

$$
(D_i f(x))^2\le\frac{\lambda^2 c_i^2}{16}
\frac{e^{\lambda F(x)}+e^{\lambda F(x^{(i)})}}2.
$$

由于坐标翻转保持均匀测度，取期望后 $\mathbb E (D_i f)^2\le(\lambda^2c_i^2/16)\mathbb E e^{\lambda F}$。由对数 Sobolev 不等式，

$$
\operatorname{Ent}(e^{\lambda F})\le\frac{\lambda^2 C}8\,\mathbb E e^{\lambda F}.
$$

令 $\psi(\lambda)=\log\mathbb E e^{\lambda F}$。有限空间上可逐项求导，除以 $\mathbb E e^{\lambda F}$，上式等价于

$$
\lambda\psi'(\lambda)-\psi(\lambda)\le\frac{\lambda^2 C}8.
$$

对 $\lambda>0$，左侧除以 $\lambda^2$ 是 $(\psi(\lambda)/\lambda)'$。因 $\psi(0)=0$ 且 $\lim_{\lambda\downarrow0}\psi(\lambda)/\lambda=\mathbb E F$，积分得到

$$
\log\mathbb E e^{\lambda(F-\mathbb EF)}\le\frac{\lambda^2 C}8.
$$

对 $-F$ 使用相同证明即得到所有实 $\lambda$ 的结论。如果 $C=0$，所有坐标翻转均不改变 $F$；由于翻转可连接任意两个立方体点，$F$ 恒定。若 $C>0$，则对 $t>0$ 由指数 Markov 不等式，

$$
\mathbb P(F-\mathbb EF\ge t)\le
\exp(\lambda^2 C/8-\lambda t).
$$

最优正参数 $\lambda=4t/C$ 给出

$$
\mathbb P(F-\mathbb EF\ge t)\le e^{-2t^2/C},
\qquad
\mathbb P(|F-\mathbb EF|\ge t)\le2e^{-2t^2/C}.
$$

二侧界来自对 $-F$ 重复一侧界并取并集。上述过程展示了对数 Sobolev 不等式怎样通过指数矩产生集中估计；它不要求 $F$ 是低次数多项式，只要求每坐标差受到限制。

## 63.5 习题

<div data-mb-exercise="ch63-ex01">

证明 $\mathcal E(f)=\sum_S |S||\widehat f(S)|^2$，并推出 $\operatorname{Var}(f)\le\mathcal E(f)$。举出一个非恒定取等例子。

</div>

<div data-mb-exercise="ch63-ex02">

在两点均匀空间上，证明 $\operatorname{Ent}(f^2)\le2\mathbb E(D_1f)^2$，并用趋于常数的非恒定函数证明系数二的锐性。

</div>

<div data-mb-exercise="ch63-ex03">

证明熵泛函是凸的，并由两空间熵恒等式推导三坐标的熵乘积化不等式。

</div>

<div data-mb-exercise="ch63-ex04">

设 $F(x)=\sum_{i=1}^n a_i x_i$，由 63.4 求双侧尾界。另由直接计算 $\mathbb E e^{\lambda F}$ 和 $\log\cosh s\le s^2/2$ 验证同一指数矩估计。

</div>

<div data-mb-exercise="ch63-ex05">

设 $F$ 为从均匀随机点 $x$ 到非空集合 $A\subset\Omega_n$ 的最小 Hamming 距离。证明每个坐标差不超过一，并得到 $\mathbb P(|F-\mathbb EF|\ge t)$ 的显式上界。

</div>

[本章习题解答](SOLUTIONS.md#第六十三章)
