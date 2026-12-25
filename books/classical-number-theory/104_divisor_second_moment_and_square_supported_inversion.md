# 第一百零四章　数约数的平方：为什么不是四重约数函数本身

对一个平方自由的整数 $n$，每个素因子在约数中可以取或不取，因此 $\tau(n)^2=4^{\omega(n)}$，恰与四重约数函数 $d_4(n)$ 相等。可在 $n=p^2$ 处，前者是九，后者是十：两个独立约数的指数选择与四份指数分配并不是同一对象。只要在每个素数幂上消去一个平方来源，就能改正这种重计；消去后的平均值由上一章的四重约数和控制。

## 104.1 只在完全平方处留下的权重

定义算术函数 $\eta$ 如下：若 $m=u^2$，其中 $u$ 是唯一正整数，则 $\eta(m)=\mu(u)$；非完全平方处取零。它是乘法函数，因为互素因子的乘积为平方当且仅当两因子各自为平方。由[上一章](103_higher_divisor_functions_and_logarithmic_averages.md)的素数幂公式，$d_k(p^j)=\binom{j+k-1}{k-1}$。对固定素数 $p$，$\eta$ 的局部形式幂级数为 $1-z^2$，因为仅 $\eta(1)=1,\eta(p^2)=-1$ 非零。

**命题 104.1（平方支撑反演）。** 对任意正整数 $n$，有
$$
 2^{\omega(n)}=\sum_{u^2\mid n}\mu(u)d_2(n/u^2),
 \qquad
 \tau(n)^2=\sum_{u^2\mid n}\mu(u)d_4(n/u^2),
 \tag{104.1}
$$
其中 $\omega(n)$ 是不同素因子个数，$\omega(1)=0$。

**证明。** 右边都是乘法函数的 Dirichlet 卷积 $\eta*d_2$ 或 $\eta*d_4$，故只需在素数幂及一处比较。乘法性由将互素整数的任一因子唯一拆成两部分并分别求和即可确认。对 $p^j$，第一式的右边为 $d_2(p^j)-d_2(p^{j-2})$，其中 $j<2$ 时第二项缺失。$j=0$ 时为一，$j=1$ 时为二，$j\ge2$ 时为 $(j+1)-(j-1)=2$，恰为左边。第二式在 $j=0,1$ 时分别为一、四；$j\ge2$ 时为
$$
 \binom{j+3}{3}-\binom{j+1}{3}=(j+1)^2.
$$
它正是 $\tau(p^j)^2$，所以两式成立。证毕。

例如，对 $n=36=2^2 3^2$，四重约数数为 $\binom53^2=100$，而四种可能的平方根因子 $u=1,2,3,6$ 的符号依次为 $+,-,-,+$。第二式给 $100-10-10+1=81$，正好是九个约数的平方。

## 104.2 约数个数的二阶矩

**定理 104.2。** 对实数 $x\ge1$，
$$
 \sum_{n\le x}\tau(n)^2
 =\frac{x(\log x)^3}{6\zeta(2)}
 +O\bigl(x(\log(2x))^2\bigr).
 \tag{104.2}
$$

**证明。** 在 (104.1) 的第二式对 $n\le x$ 求和，再把 $n=u^2m$，所得和为 $\sum_{u\le\sqrt x}\mu(u)D_4(x/u^2)$。按 (103.4) 展开，
$$
 \frac{x}{6}\sum_{u\le\sqrt x}\frac{\mu(u)}{u^2}(\log x-2\log u)^3
 +O\bigl(x(\log(2x))^2\bigr).
$$
余项利用 $\sum_u u^{-2}<\infty$ 统一控制。令 $L=\log x$，对 $u\le\sqrt x$ 有 $0\le L-2\log u\le L$。由三次函数的导数上界，
$$
 |(L-2\log u)^3-L^3|\le6L^2\log u.
$$
因 $\sum_u\log(u)/u^2$ 收敛，把立方换成 $L^3$ 只新增 $O(xL^2)$。再将 $\sum_{u\le\sqrt x}\mu(u)/u^2$ 扩为全和，尾项为 $O(x^{-1/2})$（由积分比较），所以新增误差 $O(\sqrt x L^3)$，也包含在 $O(x(\log(2x))^2)$ 内。由绝对收敛的 Möbius 倒数级数，$\sum_u\mu(u)/u^2=1/\zeta(2)$，即得式 (104.2)。证毕。

平均约数个数本身只按 $\log x$ 增长，平方平均却按 $\log^3 x$ 增长。因此不能将原平均值简单平方来替代二阶矩，误差甚至不是常数倍。

## 104.3 两重约数版本中的线性项

设 $A(x)=\sum_{n\le x}2^{\omega(n)}$。换用 (104.1) 第一式及第五章更精确的两项结果
$$
 D_2(y)=y\log y+(2\gamma-1)y+O(\sqrt y),
$$
得到
$$
 \begin{aligned}
 A(x)={}&x\log x\sum_{u\le\sqrt x}\frac{\mu(u)}{u^2}\\
 &+x\sum_{u\le\sqrt x}\frac{\mu(u)}{u^2}(2\gamma-1-2\log u)
 +O\left(\sqrt x\sum_{u\le\sqrt x}\frac1u\right).
 \end{aligned}
$$
两个主系数和都绝对收敛；用积分比较，$u>y$ 的尾分别为 $O(1/y)$、$O(\log(2y)/y)$，取 $y=\sqrt x$。最后的调和和余项为 $O(\sqrt x\log(2x))$。由此得到
$$
 A(x)=\frac{x\log x}{\zeta(2)}+Cx
 +O(\sqrt x\log(2x)),
 \quad
 C=\frac{2\gamma-1}{\zeta(2)}
   -2\sum_{u\ge1}\frac{\mu(u)\log u}{u^2}.
 \tag{104.3}
$$
线性项不能只把普通约数和的线性系数除以 $\zeta(2)$：在平方根分拆中，每个分母也使对数移了 $2\log u$，这就是额外的级数。

## 习题

<div data-mb-exercise="ch104-ex01">

对 $n=72$，直接由通常约数公式求 $\tau(n)^2$，再在 (104.1) 中列出所有可能的平方根因子 $u$ 及其四重约数贡献核对。

</div>

<div data-mb-exercise="ch104-ex02">

证明 $2^{\omega(n)}=\sum_{d\mid n}\mu(d)^2$。利用[第六章](06_mobius_inversion_and_squarefree_count.md)的无平方因子计数与部分求和，从 $A(x)=\sum_{d\le x}\mu(d)^2\lfloor x/d\rfloor$ 独立推出 $A(x)=x\log x/\zeta(2)+O(x)$。

</div>

<div data-mb-exercise="ch104-ex03">

令 $N$ 为正整数。用 (104.2) 和第五章结果，证明
$$
 \frac{N^{-1}\sum_{n\le N}\tau(n)^2}{(N^{-1}\sum_{n\le N}\tau(n))^2}
 \sim\frac{\log N}{6\zeta(2)}.
$$
说明这为何不是关于单个整数约数个数的估计。

</div>

<div data-mb-exercise="ch104-ex04">

设 $w(n)=\sum_{d\mid n}\mu(d)^2\mu(n/d)^2$，即两个无平方因子的有序乘积分解数。证明 $w=d_2*\eta*\eta$，并利用二重求和的统一尾项控制求 $\sum_{n\le x}w(n)/(x\log x)$ 的极限。

</div>

<div data-mb-exercise="ch104-ex05">

令整数 $k\ge2$，并设 $Q_k(n)=\sum_{u^2\mid n}\mu(u)d_k(n/u^2)$。证明每个 $Q_k(n)\ge0$，再求 $\sum_{n\le x}Q_k(n)$ 除以 $x(\log x)^{k-1}$ 的极限。注意该断言对 $k=2$ 也成立。

</div>
