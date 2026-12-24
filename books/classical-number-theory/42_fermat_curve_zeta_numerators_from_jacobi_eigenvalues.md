# 第四十二章　Fermat 曲线在全部扩域中的点数：从 Jacobi 和直接得到 zeta 分子

上一章解决了 Gauss 和如何经迹与范数提升，所以现在不必在每一个扩域上重新计算 Fermat 方程的点数。对底域中合适的乘法特征标，Jacobi 和在扩域中也只是原值的幂乘上规定的符号。把这个关系代入射影点数公式，可用一组固定的底域复数同时表达所有扩域点数；这些复数的模由原 Gauss 和精确确定。进一步将这列点数放入形式 zeta 函数，便得到一个显式的有理式，其分子不仅有整数系数，还能从共轭成对的因子读出对称性。这个结论在特殊曲线家族上完整表现出底域信息控制全部扩域计数的方式。

## 42.1 Jacobi 和提升与扩域点数

设 $p$ 为奇素数，$m\ge2$ 且 $m\mid p-1$，$t\in\mathbb F_p^\times$。考虑[射影 Fermat 曲线](40_fermat_curve_point_counts_and_infinity_cancellation.md)
$$
 C_t:\ X^m+Y^m=tZ^m.
$$
记 $\mathcal X_m$ 为底域乘法群上阶整除 $m$ 的特征标。它们经 $\operatorname{N}_n$ 提升到 $\mathbb F_{p^n}$ 后仍互不相同，因为范数满射；所得恰为扩域上阶整除 $m$ 的全部特征标，因为扩域的乘法群也循环且 $m\mid p^n-1$，故总数仍为 $m$。

设 $\chi,\eta,\chi\eta$ 都非平凡，并且属于 $\mathcal X_m$。上一章的[Gauss 和提升公式](41_hasse_davenport_lifting_by_polynomial_euler_products.md)与 Jacobi 和的 Gauss 乘积关系给
$$
 J_n(\chi_n,\eta_n)
 =\frac{G_n(\chi_n)G_n(\eta_n)}{G_n((\chi\eta)_n)}
 =(-1)^{n-1}J(\chi,\eta)^n.
$$
这里记 $G_n(\theta_n)$ 为扩域中乘法特征标 $\theta_n$ 与提升加法特征标的 Gauss 和。三者均非平凡，分母不会为零。

有限域上的 Fermat 曲线计数推导只使用了域基数、循环乘法群、非平凡加法特征标和 Jacobi 公式，故同样适用于 $\mathbb F_{p^n}$。又有 $\operatorname{N}_n(t)=t^n$，所以扩域特征标对底域 $t$ 的值为 $(\chi\eta)(t)^n$。令指标集
$$
 \mathcal I=\{(\chi,\eta)\in\mathcal X_m^2:
 \chi,\eta,\chi\eta\ne\mathbf 1\},\qquad
 \alpha_{\chi,\eta}=-(\chi\eta)(t)J(\chi,\eta).
$$
代入射影计数公式逐项得到
$$
 N_n:=\#C_t(\mathbb F_{p^n})
 =p^n+1-\sum_{(\chi,\eta)\in\mathcal I}\alpha_{\chi,\eta}^n.
$$
指标集有 $(m-1)(m-2)$ 个元素，而且每个 $\alpha_{\chi,\eta}$ 的模都严格为 $\sqrt p$。因此对每一级扩域都有
$$
 |N_n-(p^n+1)|\le(m-1)(m-2)p^{n/2}.
$$

## 42.2 从计数级数到 zeta 分子的整数性

定义曲线的形式 zeta 函数
$$
 Z_{C_t}(T)=\exp\left(\sum_{n\ge1}N_n T^n/n\right).
$$
把刚得到的 $N_n$ 代入，使用形式恒等式 $\sum_{n\ge1}a^nT^n/n=-\log(1-aT)$，立即得到
$$
 Z_{C_t}(T)=\frac{P(T)}{(1-T)(1-pT)},\qquad
 P(T)=\prod_{(\chi,\eta)\in\mathcal I}(1-\alpha_{\chi,\eta}T).
$$
尽管目前将 $P$ 写成复数因子的乘积，它其实具有整数系数，理由是 zeta 函数还可以用 Frobenius 轨道计数表示。

在代数闭包上的曲线点集合中，每个点都落在某个有限扩域中，因此各坐标的 $p$ 次幂作用有有限轨道。记长度恰为 $d$ 的轨道个数为 $b_d$。每个这样的轨道当 $d\mid n$ 时向 $\mathbb F_{p^n}$ 的点数贡献 $d$，否则贡献零。确实，射影点在 Frobenius 的第 $n$ 次方下固定，当且仅当它在选定某个非零坐标归一化为一后，其余坐标均固定，从而属于 $\mathbb F_{p^n}$。因此
$$
 N_n=\sum_{d\mid n} db_d,\qquad
 Z_{C_t}(T)=\prod_{d\ge1}(1-T^d)^{-b_d}.
$$
后一个等式来自再次比较形式对数。各 $b_d$ 都是非负有限整数，所以 Euler 积的每级形式系数都是整数，乘以 $(1-T)(1-pT)$ 得 $P(T)\in\mathbb Z[T]$。

## 42.3 共轭配对与对称性

指标 $(\bar\chi,\bar\eta)$ 与 $(\chi,\eta)$ 对应的 $\alpha$ 互为共轭，故两者之积为 $p$。指标集内没有在这一操作下固定的指标：否则 $\chi,\eta$ 均为非平凡且各自平方平凡，它们必为乘法群的唯一非平凡二次特征标，其积却平凡，不能入集。因此因子成双出现。令 $h=(m-1)(m-2)/2$，每对组成二次因子 $1-(\alpha+\bar\alpha)T+pT^2$。对这个二次因子 $Q(T)$ 直接核对 $Q(T)=pT^2Q(1/(pT))$，乘遍 $h$ 对得到
$$
 P(T)=p^hT^{2h}P(1/(pT)).
$$
这说明最高次系数为 $p^h$、常数项为一，且所有分子的倒根模为 $\sqrt p$。对于 $m=2$，指标集空而 $P=1$；对于 $m=3$，分子为 $1-aT+pT^2$，其中 $a=p+1-N_1$。例如模七的 $m=3,t=1$ 上一章得到 $N_1=9$，故 $P(T)=1+T+7T^2$。一旦确定了这一个二次式，就可以由两倒根的幂和递推读出全部扩域点数，无需直接枚举扩域上的曲线点。

## 习题

<div data-mb-exercise="ch42-ex01">

对 $m=2$，写出 $P(T)$、$Z_{C_t}(T)$ 及所有扩域点数 $N_n$。说明这个计算不依赖于底域中负一是不是平方。

</div>

<div data-mb-exercise="ch42-ex02">

对模七的 $m=3,t=1$，根据 $N_1=9$ 求 $P(T)$。用倒根幂和递推计算 $N_2,N_3$。

</div>

<div data-mb-exercise="ch42-ex03">

在相同底域取 $m=3,t=2$，底域射影点数为十二。求分子及二次、三次扩域点数，与上题进行比较。

</div>

<div data-mb-exercise="ch42-ex04">

由 $N_n=\sum_{d\mid n}db_d$ 推出 $b_n$ 的 Möbius 反演公式。利用第2题数据求长度一、二、三的 Frobenius 轨道数。

</div>

<div data-mb-exercise="ch42-ex05">

若 $m=4$ 且 $4\mid p-1$，确定 $P(T)$ 的次数及最高次系数。证明全部扩域点数与 $p^n+1$ 的偏差至多为 $6p^{n/2}$，说明这两个结论来自多少对共轭因子。

</div>
