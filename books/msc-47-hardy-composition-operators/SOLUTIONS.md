# 习题解答

## 第一章　把圆盘重新取点，平方平均会放大多少

<div data-mb-solution="sol-hardy-composition-01-01" data-mb-for="hardy-composition-01-01">

**1.1** 展开 $K_a(z)=\sum_{n\geq0}\bar a^nz^n$，所以 $\|K_a\|_{H^2}^2=\sum_{n\geq0}|a|^{2n}=(1-|a|^2)^{-1}$。取值界已由 Cauchy–Schwarz 给出。对单位向量 $f=K_a/\|K_a\|_{H^2}$，有 $f(a)=(1-|a|^2)^{-1}/\|K_a\|_{H^2}=(1-|a|^2)^{-1/2}$，故上界正好是取值泛函的范数。

</div>

<div data-mb-solution="sol-hardy-composition-01-02" data-mb-for="hardy-composition-01-02">

**1.2** $C_\varphi f$ 的第 $n$ 个系数是 $b^na_n$。因为 $|b|\leq1$，范数不增，而常函数给出范数一的下界。若 $f(0)=0$，只余 $n\geq1$ 的项，每项的系数模至多乘 $|b|$。取 $f(z)=z$ 便达到限制范数 $|b|$，也涵盖 $b=0$。

</div>

<div data-mb-solution="sol-hardy-composition-01-03" data-mb-for="hardy-composition-01-03">

**1.3** $C_\varphi(\sum_n a_nz^n)=\sum_n a_nz^{mn}$，各系数平方和保持不变。它的值域由只在 $m$ 的非负整数倍处允许非零系数的函数组成，因为给定这样的函数，可把这些系数按顺序放回输入的系数列。正交补则是在所有 $m$ 的倍数处系数为零的函数空间。$z$ 属于正交补且非零，因此算子不满射。

</div>

<div data-mb-solution="sol-hardy-composition-01-04" data-mb-for="hardy-composition-01-04">

**1.4** 代入给 $C_\varphi f=3/2+z/2$。输入和输出的范数平方分别为 $2$ 和 $9/4+1/4=5/2$。因此范数比是 $\sqrt5/2>1$。这一输入表明该符号的复合算子不满足对所有输入范数不增的条件。

</div>

<div data-mb-solution="sol-hardy-composition-01-05" data-mb-for="hardy-composition-01-05">

**1.5** 对 $f(z)=z$，有 $C_\varphi C_\psi f=\psi(\varphi(z))=1/2+z/4$，而 $C_\psi C_\varphi f=\varphi(\psi(z))=1/4+z/4$。因为 $1-\psi(z)=(1-z)/2$，迭代得到 $1-\psi^{\circ n}(z)=2^{-n}(1-z)$。令 $a_n=\psi^{\circ n}(0)=1-2^{-n}$。对任意 $f$，由取值于零的界，

$$
\|C_\psi^n f\|_{H^2}\geq |(C_\psi^n f)(0)|=|f(a_n)|.
$$

由习题 1.1，对单位球取上确界得

$$
\|C_\psi^n\|\geq(1-|a_n|^2)^{-1/2}
=\frac{2^{n/2}}{\sqrt{2-2^{-n}}}\geq2^{(n-1)/2}.
$$

</div>

## 第二章　符号接触单位圆周时，哪些复合算子仍然紧

<div data-mb-solution="sol-hardy-composition-02-01" data-mb-for="hardy-composition-02-01">

**2.1** $C_\varphi f=f(a)1$。用内积对第一变量线性的约定可见

$$
\langle C_\varphi f,g\rangle=f(a)\overline{g(0)}
=\langle f,g(0)K_a\rangle .
$$

因此 $C_\varphi^*g=g(0)K_a$，值域为 $\mathbb C K_a$。由 $|g(0)|\leq\|g\|_{H^2}$ 且 $g=1$ 取等，伴随的范数为 $\|K_a\|_{H^2}=(1-|a|^2)^{-1/2}$。

</div>

<div data-mb-solution="sol-hardy-composition-02-02" data-mb-for="hardy-composition-02-02">

**2.2** $(C_\varphi-C_\varphi Q_N)f$ 的系数从 $n=N+1$ 起是 $a_n b^n$，之前全为零。由于 $|b|<1$，其范数至多为 $|b|^{N+1}\|f\|_{H^2}$。单位向量 $f(z)=z^{N+1}$ 的输出范数恰为 $|b|^{N+1}$，故达到此界。

</div>

<div data-mb-solution="sol-hardy-composition-02-03" data-mb-for="hardy-composition-02-03">

**2.3** 若 $|z|<1$，则 $|\varphi_a(z)|\leq a+(1-a)|z|<1$。令 $c=1-a$，沿实轴有 $\varphi_a(r)=1-c(1-r)$。此时

$$
\|C_{\varphi_a}^*e_r\|^2
=\frac{1-r^2}{1-\varphi_a(r)^2}
=\frac{1+r}{c(2-c(1-r))}\longrightarrow\frac1{1-a}.
$$

极限为正，违反命题 2.1 的紧性必要条件，因此 $C_{\varphi_a}$ 非紧。

</div>

<div data-mb-solution="sol-hardy-composition-02-04" data-mb-for="hardy-composition-02-04">

**2.4** 在接触角 $t_j$ 的小圆弧上，倒数至多为 $c_j^{-1}|t-t_j|^{-\alpha_j}$，因为 $\alpha_j<1$，该上界局部可积。去掉这些圆弧后，剩余集合是紧的且分母连续正，倒数有界。如果没有接触角，后一条估计适用于整个圆周。故 $(1-|\varphi|^2)^{-1}$ 在圆周可积。闭盘连续性给 $\|\varphi^n\|_{H^2}^2=\int_{\mathbb T}|\varphi|^{2n}\,d\sigma$。用非负项单调求和得平方范数之和等于上述有限积分，再应用定理 2.2 得紧性。

</div>

<div data-mb-solution="sol-hardy-composition-02-05" data-mb-for="hardy-composition-02-05">

**2.5** 对 $0<r<1$，$\varphi(r)=1-\sqrt{1-r}$ 为实数，直接展开得到

$$
\frac{1-r^2}{1-|\varphi(r)|^2}
=\frac{(1+r)\sqrt{1-r}}{2-\sqrt{1-r}}\longrightarrow0.
$$

又因 $\varphi$ 将开盘映入自身且 $\varphi(r)\to1$，故 $\sup_{\mathbb D}|\varphi|=1$。这个径向计算与第 2.3 节由积分证明的紧性相符。

</div>
