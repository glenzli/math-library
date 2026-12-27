# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**1.1**　令 $h=bT+cT^2$，则 $\|h\|_{\mathrm G}=r<1$。当 $m\ge 1$ 时，次乘性给出 $\|h^m\|_{\mathrm G}\le r^m$。强三角不等式给出对 $\ell>k\ge 0$ 的估计
$$
\left\|\sum_{m=k+1}^{\ell}h^m\right\|_{\mathrm G}
\le r^{k+1}.
$$
故部分和 $S_k=\sum_{m=0}^k h^m$ 在 $A$ 中收敛到某个 $G$。有限恒等式 $(1-h)S_k=1-h^{k+1}$ 的两边取极限，借助次乘性得到 $(1-h)G=1$。

$h^m$ 中每一项的次数至少为 $m$。因此取 $G$ 的第 $n$ 个系数，只需看 $m\le n$ 的有限和。若从 $m$ 个因子中选 $j$ 个 $cT^2$，再选 $m-j$ 个 $bT$，次数为 $m+j$。令 $m=n-j$，则 $0\le j\le\lfloor n/2\rfloor$，故
$$
d_n=\sum_{j=0}^{\lfloor n/2\rfloor}
\binom{n-j}{j}b^{n-2j}c^j .
$$
二项式系数在 $K$ 中取其整数像，绝对值至多为 $1$，因为正整数是有限个 $1$ 的和。于是 $d_0=1$。当 $0<r<1$ 且 $n\ge 1$，每项的绝对值至多为 $r^{n-j}\le r^{\lceil n/2\rceil}$，强三角不等式给出所求上界。若 $r=0$，则 $b=c=0$，有 $G=1$，所有正次系数为零。两种情形均有 $\|G\|_{\mathrm G}=1$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**1.2**　记 $M=\|f\|_{\mathrm G}$、$N=\|g\|_{\mathrm G}$，并令 $i_0=d(f)$、$j_0=d(g)$。乘法性证明已算出，次数 $i_0+j_0$ 的系数绝对值等于 $MN$。若 $n>i_0+j_0$，每对 $i+j=n$ 至少有 $i>i_0$ 或 $j>j_0$。因此构成第 $n$ 个系数的有限多个项全都严格小于 $MN$，该系数的绝对值也严格小于 $MN$。从而 $d(fg)=i_0+j_0$。

若 $fg=1$，则 $d(f)+d(g)=d(1)=0$。两个指标均非负，故 $d(f)=0$。此时 $a_0\ne 0$，且每个正次系数满足 $|a_n|<|a_0|$。由于 $|a_n|\to 0$，正次系数的绝对值上确界若为正则必取到，所以 $\sup_{n\ge 1}|a_n|<|a_0|$。

反过来，若 $a_0\ne 0$ 且 $\sup_{n\ge 1}|a_n|<|a_0|$，则 $h=1-a_0^{-1}f$ 满足 $\|h\|_{\mathrm G}<1$。同第 1.1 题中的几何和估计，$\sum_{m\ge 0}h^m$ 在 $A$ 中收敛，乘以 $1-h$ 得到 $1$。所以 $a_0^{-1}\sum_{m\ge 0}h^m$ 是 $f$ 的逆。对 $T-a$，正次系数的绝对值上确界为 $1$，常数项绝对值为 $|a|$，因此恰在 $|a|>1$ 时可逆。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**1.3**　若 $|f-g|_x=0$，则由半范数的强三角不等式及 $|-1|_x=1$ 得 $|f|_x=|g|_x$。取 $f=T$、$g=a$，可知 $|a|=|T|_x\le 1$。对任意多项式 $P$，在 $K[T]$ 中可写 $P(T)-P(a)=(T-a)Q(T)$，所以 $|P-P(a)|_x=0$，即 $|P|_x=|P(a)|$。再取 $f\in A$ 的截断多项式 $P_m$。由
$$
\bigl|\,|f|_x-|P_m|_x\,\bigr|\le\|f-P_m\|_{\mathrm G}
\quad\text{与}\quad
|f(a)-P_m(a)|\le\|f-P_m\|_{\mathrm G}
$$
得到 $|f|_x=|f(a)|$，故 $x=x_a$。

设 $|t|,|s|\le 1$。对 $n\ge 1$，恒等式
$$
t^n-s^n=(t-s)\sum_{j=0}^{n-1}t^{n-1-j}s^j
$$
及强三角不等式给出 $|t^n-s^n|\le |t-s|$。对截断多项式应用此估计，常数项相消，再取极限，得 $|f(t)-f(s)|\le \|f\|_{\mathrm G}|t-s|$。因而对每个 $f\in A$，$t\mapsto |f(t)|$ 连续，$t\mapsto x_t$ 在点态拓扑下连续。

若 $s\ne t$，函数 $T-s$ 在 $x_s$、$x_t$ 的值分别为 $0$ 与 $|t-s|$，所以该映射单射。对每个 $|s|\le 1$、$\delta>0$，闭单位圆盘内的开球条件 $|t-s|<\delta$ 对应到像内的开集条件 $|T-s|_{x_t}<\delta$。这给出像到 $K$ 的闭单位圆盘的逆映射的连续性。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**1.4**　$r=0$ 时 $|f|_{y_0}=|a_0|$，就是 $t=0$ 的点评价。任取 $0<r\le 1$，序列 $|a_n|r^n$ 趋于零，且逐项不超过 $|a_n|$。所以半范数有限，受 Gauss 范数控制，在常数上等于 $K$ 的绝对值。逐项应用强三角不等式再取上确界，便得 $|f+g|_{y_r}\le\max(|f|_{y_r},|g|_{y_r})$。

乘法性在一个因子为零时直接成立。对非零 $f,g$，分别取达到加权最大值的最大指标 $i_0,j_0$，并记两个加权最大值为 $M_r,N_r$。乘积系数 $c_n=\sum_{i+j=n}a_ib_j$ 的每个加权项满足
$$
|a_i b_j|r^n=(|a_i|r^i)(|b_j|r^j)\le M_rN_r .
$$
在次数 $i_0+j_0$，只有 $a_{i_0}b_{j_0}$ 的加权绝对值为 $M_rN_r$。其他项至少一个指标大于相应的最大指标，严格小于此值。由于同次项共用同一正权重 $r^{i_0+j_0}$，对未加权的系数和应用最大项规则，便得 $|c_{i_0+j_0}|r^{i_0+j_0}=M_rN_r$。合并上界即证乘法性。

对每个 $f$，函数 $r\mapsto |f|_{y_r}$ 是 $r\mapsto\max_{0\le n\le m}|a_n|r^n$ 的一致极限。事实上二者之差非负，且至多为 $\sup_{n>m}|a_n|$，与 $r$ 无关。每个有限最大值连续，所以 $r\mapsto y_r$ 在点态拓扑下连续。由 $|T|_{y_r}=r$，该映射单射，且其像上的逆映射就是连续函数 $x\mapsto |T|_x$。当 $r>0$ 时，对任意 $t\in K$ 且 $|t|\le 1$，有 $|T-t|_{y_r}=\max(r,|t|)>0$，而 $|T-t|_{x_t}=0$。只有 $r=0$ 给出 $K$-有理点评价。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**1.5**　对任意多项式 $P$，由 $\beta(P)^m=\beta(P^m)\le C\|P\|_{\mathrm G}^m$ 开 $m$ 次方并取极限，得 $\beta(P)\le\|P\|_{\mathrm G}$。强三角不等式及 $\beta(-1)=1$ 给出
$$
|\beta(P)-\beta(Q)|\le\beta(P-Q)\le\|P-Q\|_{\mathrm G}.
$$
所以任何逼近 $f\in A$ 的多项式列 $(P_m)$ 都给出实 Cauchy 列 $(\beta(P_m))$，且其极限独立于逼近列。定义 $|f|_x=\lim_m\beta(P_m)$，则 $0\le |f|_x\le\|f\|_{\mathrm G}$，并在多项式上给出 $\beta$。

若 $P_m\to f$、$Q_m\to g$，则 $P_m+Q_m\to f+g$，第 1.3 节的乘积估计还给出 $P_mQ_m\to fg$。分别将多项式上的强三角不等式和乘法等式取极限，得 $|f+g|_x\le\max(|f|_x,|g|_x)$ 以及 $|fg|_x=|f|_x|g|_x$。常数作为多项式保持原绝对值，故 $x\in\mathcal M(A)$。任何这样的延拓都满足第 1.3 节的估计 $\bigl|\,|f|_x-|P_m|_x\,\bigr|\le\|f-P_m\|_{\mathrm G}$，所以只能取上述极限。

最后，取使所有 $x\mapsto|P|_x$ 连续的最粗拓扑，其中 $P\in K[T]$。在这个拓扑下，对任意 $f\in A$ 及其逼近多项式列，以上同一估计给出 $x\mapsto|P_m|_x$ 一致收敛于 $x\mapsto |f|_x$，因为上界与 $x$ 无关。因此后者也连续。这个拓扑既使全部元素的取值函数连续，又由其中一部分生成，故与点态拓扑相等。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**2.1**　归约把 $T^3U^2$ 变为 $a^2T$，把 $T^2U^3$ 变为 $a^2U$，并把 $TU$ 变为 $a$。这三项各自与题中相应的项相消，故 $PF=aU^2$。在 $Q$ 的公式里，前两个混合单项式的 $k$ 都是 $2$，而 $TU$ 的 $k$ 是 $1$。其余项都在坐标轴上，$Q$ 取零。因此
$$
QF=T(TU+a)+U(TU+a)+1,\qquad
F-PF=(TU-a)\bigl(T(TU+a)+U(TU+a)+1\bigr).
$$
$F$ 的系数中有绝对值为一的项，其余系数绝对值至多为一，所以 $\|F\|_B=1$。归约后只剩系数为 $a$ 的 $U^2$，故 $\|[F]\|_a=\|PF\|_B=|a|$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**2.2**　轴上展开式 $T+U$ 的两个非零系数均为一，故 $\|f\|_a=1$。其 Laurent 展开式为 $T+aT^{-1}$，所以
$$
\gamma_r(f)=\max(r,|a|/r).
$$
若 $r>\sqrt{|a|}$，第一项大于 $\sqrt{|a|}$。若 $r<\sqrt{|a|}$，第二项大于 $\sqrt{|a|}$。当 $r=\sqrt{|a|}$ 时两项相等，且这个半径在 $[|a|,1]$ 内，因此最小值为 $\sqrt{|a|}$，只在该半径取得。在两个端点，最大值都为一。

若 $a=-b^2$，则 $b\ne 0$ 且 $|b|=\sqrt{|a|}$，故 $b$ 是闭环域点。代入给出 $\operatorname{ev}_b(f)=b+a/b=0$，而同半径的 $\gamma_{|b|}(f)=|b|>0$。这是同一坐标半径下两个不同的半范数。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**2.3**　若 $|c|>1$，则 $T-c=-c(1-T/c)$，其中 $\|T/c\|_a=|c|^{-1}<1$。因此
$$
(T-c)^{-1}=-c^{-1}\sum_{n\ge0}(T/c)^n,
\qquad
\|(T-c)^{-1}\|_a=|c|^{-1}.
$$
这里逆元的常数项为 $-c^{-1}$，第 $n$ 个正幂系数的绝对值是 $|c|^{-(n+1)}$，故常数项给出范数。若 $|c|<|a|$，利用 $T^{-1}=a^{-1}U$ 可写成 $T-c=T(1-ca^{-1}U)$，其中 $\|ca^{-1}U\|_a=|c|/|a|<1$。从而
$$
(T-c)^{-1}=a^{-1}U\sum_{n\ge0}(ca^{-1}U)^n,
\qquad
\|(T-c)^{-1}\|_a=|a|^{-1}.
$$
后一范数由 $U$ 的系数 $a^{-1}$ 取得，$U^{n+1}$ 的系数绝对值为 $|a|^{-1}(|c|/|a|)^n$（$n\ge1$）。这也覆盖 $c=0$。两处几何级数的收敛与逆元公式都来自同一计算。若 $\|X\|_a<1$，则 $\|X^n\|_a\le\|X\|_a^n$，所以有限尾和 $\sum_{n=N+1}^M X^n$ 的范数至多为 $\|X\|_a^{N+1}$，完备性保证几何和式收敛，而有限恒等式 $(1-X)\sum_{n=0}^N X^n=1-X^{N+1}$ 的极限给出逆元。

最后，若 $|a|\le|c|\le1$，同态 $\operatorname{ev}_c\colon A_a\to K$ 把 $T-c$ 送到零。可逆元素在含幺同态下仍可逆，而零在 $K$ 中不可逆，所以这整个闭区间都属于不可逆情形。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**2.4**　交换变量交换 $B$ 中系数的两个指标，保留 Gauss 范数，同时保持乘法与单位。它固定 $TU-a$，所以保留理想 $I$ 并诱导 $K$ 代数同态 $\sigma$。交换两次为恒等，故 $\sigma$ 是自同构。写出轴上展开式可见
$$
\sigma\left(b_0+\sum_{n\ge1}b_nT^n+\sum_{n\ge1}c_nU^n\right)
=b_0+\sum_{n\ge1}c_nT^n+\sum_{n\ge1}b_nU^n.
$$
两边的商范数相等，因为正幂与负向坐标幂的系数列只是互换。

对 Laurent 多项式 $f=\sum_n d_nT^n$，$\sigma$ 把 $d_nT^n$ 送到 $d_na^n T^{-n}$，不同指标仍对应不同幂。故
$$
\gamma_r(\sigma(f))
=\sup_n |d_n||a|^n r^{-n}
=\gamma_{|a|/r}(f).
$$
其中 $|a|/r$ 仍在 $[|a|,1]$ 内。对一般 $f\in A_a$，取 Laurent 多项式在商范数下逼近 $f$。$\sigma$ 的等距性与两个半径的 Gauss 范数对商范数的连续性保证同一等式在极限中成立。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**2.5**　差 $F_M-F_N$ 的非零项对应 $N+1\le m\le M$。令 $s=|a|/r\in(0,1]$，则按定义
$$
\gamma_r(F_M-F_N)=\max_{N+1\le m\le M}s^m=s^{N+1}.
$$
当 $r=|a|$ 时这个值恒为一，故由端点公式 $\|F_M-F_N\|_a=1$。这些部分和在商范数下并非 Cauchy 列。

给定闭环域点 $t$，置 $z=a/t$。评价后的部分和是 $\sum_{m=1}^N z^m$。当且仅当 $|t|>|a|$ 时有 $|z|<1$，此时
$$
\lim_{N\to\infty}\operatorname{ev}_t(F_N)
=\frac{z}{1-z}
=\frac{a}{t-a}.
$$
这里 $z^N\to0$，可在有限几何和公式中取极限。当 $|t|=|a|$ 时有 $|z|=1$，相邻部分和之差 $z^{N+1}$ 的绝对值恒为一，故评价后的序列也不收敛。

</div>
