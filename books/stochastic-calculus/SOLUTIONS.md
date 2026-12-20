# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1**

常数 $2$ 对 $\mathcal F_0$ 可测且平方可积。$1+B_1$ 对 $\mathcal F_1$ 可测，又因为 $\mathbb E[B_1]=0$、$\mathbb E[B_1^2]=1$，所以
$$
\mathbb E[(1+B_1)^2]=1+2\mathbb E[B_1]+\mathbb E[B_1^2]=2.
$$
因此 $H$ 满足定义 1.3。按定义 1.4，并用 $B_0=0$ 几乎必然，有
$$
I_3(H)=2B_1+(1+B_1)(B_3-B_1).
$$
由定理 1.6，均值为零，方差为
$$
(1-0)\cdot 2^2+(3-1)\cdot 2=8.
$$
第一项 $2B_1$ 对 $\mathcal F_1$ 可测。第二项平方可积，因而可积；引理 1.2 给出 $\mathbb E[B_3-B_1\mid\mathcal F_1]=0$，所以取出因子 $1+B_1$ 后，第二项的条件期望为零。故
$$
\mathbb E[I_3(H)\mid\mathcal F_1]=2B_1.
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2**

$B_1$ 对 $\mathcal F_1$ 可测且平方可积。细化前按分割 $0<1<3$ 取和，得到 $I_3(H)=B_1(B_3-B_1)$。细化到 $0<1<2<3$ 后，$B_1$ 也对 $\mathcal F_2$ 可测，因此可以沿用同一权重。细化后的和为
$$
B_1(B_2-B_1)+B_1(B_3-B_2)=B_1(B_3-B_1),
$$
与命题 1.5 一致。

过程 $K$ 在最后一段用 $B_2$ 作权重；$B_2$ 对 $\mathcal F_2$ 可测且 $\mathbb E[B_2^2]=2$，故该权重符合定义 1.3。在同一细分割上相减，
$$
I_3(K)-I_3(H)=(B_2-B_1)(B_3-B_2).
$$
差过程仅在 $(2,3]$ 上有非零权重 $B_2-B_1$。由定理 1.6，
$$
\mathbb E[(I_3(K)-I_3(H))^2]
=(3-2)\mathbb E[(B_2-B_1)^2]=1.
$$
若两个积分几乎必然相等，这个平方期望就应为零。因此它们并非几乎必然相等。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3**

由 $B_0=0$ 几乎必然，$U=B_1$；第二项是 $V=\mathbf 1_{\{B_1>0\}}(B_2-B_1)$。$U$ 和 $V$ 都平方可积，故 $UV$ 可积。引理 1.2 给出 $\mathbb E[B_2-B_1\mid\mathcal F_1]=0$。指示函数对 $\mathcal F_1$ 可测，所以 $\mathbb E[V\mid\mathcal F_1]=0$。再利用 $U$ 对 $\mathcal F_1$ 可测，
$$
\mathbb E[UV]=\mathbb E[U\,\mathbb E[V\mid\mathcal F_1]]=0.
$$

但 $U,V$ 不独立。因为 $B_2-B_1$ 是非退化正态随机变量，它等于零的概率为零。所以在零概率事件之外，$V=0$ 恰好发生在 $U\le 0$ 时。由标准正态分布的对称性，
$$
\mathbb P(V=0)=\mathbb P(U>0)=\tfrac12,\qquad
\mathbb P(U>0,\ V=0)=0.
$$
最后一个概率不是前两个概率之积，因而不满足独立性。

两段权重分别是常数和左端可测的有界随机变量，故定理 1.6 适用。$U+V$ 的均值为零，且
$$
\operatorname{Var}(U+V)=1+\mathbb E[\mathbf 1_{\{B_1>0\}}^2]
=1+\tfrac12=\tfrac32.
$$

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4**

记 $Y=I_T(H)$、$Z=I_T(K)$。由定理 1.6，两者均值为零且平方可积，因此 $\operatorname{Cov}(Y,Z)=\mathbb E[YZ]$。对 $2YZ=Y^2+Z^2-(Y-Z)^2$ 取期望，并分别应用定理 1.6 的两个等距公式，得到
$$
\begin{aligned}
2\operatorname{Cov}(Y,Z)
&=\mathbb E\!\left[\int_0^T
\bigl(H_t^2+K_t^2-(H_t-K_t)^2\bigr)\,dt\right]\\
&=2\mathbb E\!\left[\int_0^T H_tK_t\,dt\right].
\end{aligned}
$$
这里 $2|H_tK_t|\le H_t^2+K_t^2$，所以右端的时间积分可积。

若 $Y=Z$ 几乎必然，定理 1.6 给出 $\mathbb E[\int_0^T(H_t-K_t)^2\,dt]=0$。按命题 1.5 取共同细化，记其分点为 $u_0,\ldots,u_m$，记第 $j$ 段上 $H,K$ 的权重为 $a_j,b_j$。于是
$$
0=\sum_{j=0}^{m-1}(u_{j+1}-u_j)\mathbb E[(a_j-b_j)^2].
$$
每项非负，且每段长度严格为正，所以对每个 $j$，$\mathbb E[(a_j-b_j)^2]=0$，即 $a_j=b_j$ 几乎必然。把这些有限个例外事件并在一起，仍是零概率事件。在其外，每段的两个权重都相等；而 $H_0=K_0=0$。因此在同一个集合之外，所有时刻的值都相等。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5**

$B_1$ 服从标准正态分布。用其密度计算，
$$
\mathbb E[X]=\frac{1}{\sqrt{2\pi}}\int_{\mathbb R}e^{-x^2/4}\,dx<\infty,
\qquad
\mathbb E[X^2]=\frac{1}{\sqrt{2\pi}}\int_{\mathbb R}1\,dx=+\infty.
$$
令 $D=B_2-B_1$。引理 1.2 表明 $D$ 与 $\mathcal F_1$ 独立，而 $X$ 对 $\mathcal F_1$ 可测。先对 $X$ 和 $|D|$ 的有界截断用独立性，再用单调收敛，得
$$
\mathbb E[|W|]=\mathbb E[X]\mathbb E[|D|]<\infty,
$$
其中 $\mathbb E[|D|]\le (\mathbb E[D^2])^{1/2}=1$。既然乘积可积，就可在条件期望中取出 $X$。由引理 1.2，
$$
\mathbb E[W\mid\mathcal F_1]=X\,\mathbb E[D\mid\mathcal F_1]=0,
$$
所以 $\mathbb E[W]=0$。

但对每个正整数 $m$，
$$
\mathbb E[(X^2\wedge m)D^2]
=\mathbb E[X^2\wedge m]\mathbb E[D^2]
=\mathbb E[X^2\wedge m].
$$
令 $m$ 趋于无穷，由单调收敛，左端趋于 $\mathbb E[W^2]$，右端趋于 $\mathbb E[X^2]=+\infty$。这里左端可测性没有问题，缺少的是权重的平方可积性。因此虽能写出代数乘积 $W$，却不能把这次取和视为定义 1.4 中的简单过程积分。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 设 $h_1,\ldots,h_n$ 是分割的段长。因为 $\sum_i h_i=T$，展开平方得到
$$
\sum_{i=1}^n h_i^2=\frac{T^2}{n}+\sum_{i=1}^n\left(h_i-\frac{T}{n}\right)^2.
$$
由命题 2.4，均方误差是左边的两倍，所以至少为 $2T^2/n$。达到该下界当且仅当右边的每个平方都为零，也就是 $h_i=T/n$ 对每个 $i$ 都成立。以 $0$ 为起点，这些段长唯一确定了等分分割 $t_i=iT/n$。它确实达到最小值 $2T^2/n$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 设 $Z_j$ 为 $\rho$ 上第 $j$ 段的布朗增量，$J_i$ 为落在 $\pi$ 的第 $i$ 段内的那些细段的指标集。因为 $\rho$ 是确定分割，$Z_j$ 相互独立，均值为零，二阶矩为 $k_j$。粗段增量是 $\sum_{j\in J_i}Z_j$，故
$$
Q_\pi(B)-Q_\rho(B)
=\sum_i\left[\left(\sum_{j\in J_i}Z_j\right)^2-\sum_{j\in J_i}Z_j^2\right]
=2\sum_i\sum_{\substack{j<\ell\\j,\ell\in J_i}}Z_j Z_\ell .
$$
把最后一个和平方。来自两对不同指标的乘积里，至少有一个指标只出现一次。该指标的增量独立于其余因子且均值为零，因此该乘积的期望为零。来自同一对指标的项则有 $\mathbb E[Z_j^2 Z_\ell^2]=k_j k_\ell$。于是
$$
\mathbb E[(Q_\pi(B)-Q_\rho(B))^2]
=4\sum_i\sum_{\substack{j<\ell\\j,\ell\in J_i}}k_jk_\ell.
$$
对每个 $i$，有 $\sum_{j\in J_i}k_j=h_i$，所以相应的内和等于 $\tfrac12(h_i^2-\sum_{j\in J_i}k_j^2)$。各 $J_i$ 恰好把全部细段分组，代入即得所求公式。这里没有把 $Q_\pi(B)$ 和 $Q_\rho(B)$ 当作独立变量。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 记 $d_i=g(t_i)-g(t_{i-1})$。展开每一段的平方，得到
$$
Q_\pi(X)-Q_\pi(B)=2\sum_i d_i\Delta_i B+\sum_i d_i^2.
$$
第一项均值为零，第二项是确定数。各段布朗增量独立，二阶矩为 $h_i$，而 $d_i$ 是确定的。因此
$$
\mathbb E|Q_\pi(X)-Q_\pi(B)|^2
=4\sum_i d_i^2 h_i+\left(\sum_i d_i^2\right)^2.
$$
利用 $|d_i|\le Ch_i$，第一项至多为 $4C^2\sum_i h_i^3\le 4C^2T|\pi|^2$。由例 2.2，$\sum_i d_i^2\le C^2T|\pi|$，所以第二项至多为 $C^4T^2|\pi|^2$。这给出所求上界。

命题 2.4 保证 $Q_\pi(B)\in L^2$，而上式说明差也属于 $L^2$，因而 $Q_\pi(X)\in L^2$。沿任意网格趋零的分割序列，差的 $L^2$ 范数趋于零，且由命题 2.4，$Q_\pi(B)$ 在 $L^2$ 中趋于 $T$。用三角不等式并按定义 2.1，$X$ 在 $[0,T]$ 上的二次变差就是 $T$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 记带权平方和为 $A_\pi$，并写
$$
R_\pi=\sum_i f(t_{i-1})h_i,\qquad I=\int_0^T f(t)\,dt.
$$
由引理 2.3，$\mathbb E[A_\pi]=R_\pi$。中心化以后，各项 $f(t_{i-1})((\Delta_i B)^2-h_i)$ 仍相互独立且均值为零。用同一引理计算各项方差，得到
$$
\mathbb E|A_\pi-R_\pi|^2
=2\sum_i f(t_{i-1})^2 h_i^2
\le 2M^2 T|\pi|,\qquad M=\max_{0\le t\le T}|f(t)|.
$$
另一方面，$R_\pi$ 是左端黎曼和。设 $\omega_f(\delta)$ 为所有满足 $|t-s|\le\delta$ 的 $s,t\in[0,T]$ 上的 $|f(t)-f(s)|$ 的上确界。逐段把常值 $f(t_{i-1})$ 与 $f(t)$ 比较，得 $|R_\pi-I|\le T\omega_f(|\pi|)$。连续函数在闭区间上一致连续，所以该上界趋于零。由于 $\mathbb E[A_\pi-R_\pi]=0$，
$$
\mathbb E|A_\pi-I|^2=\mathbb E|A_\pi-R_\pi|^2+|R_\pi-I|^2.
$$
两项都趋于零，所求的均方收敛成立。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 令 $D$ 为各层网格点的并集。它是可数集，且包含 $0$ 和 $T$。固定 $r\in D$，若 $r=0$，则 $V_m(r)=0$。若 $r>0$，取 $k$ 使 $r$ 是第 $k$ 层的网格点。对所有 $m\ge k$，$r$ 仍是网格点，此时 $V_m(r)$ 正是第 $m$ 层网格限制到 $[0,r]$ 上的平方和。该限制分割的段长都是 $T2^{-m}$，段长之和是 $r$，因此段长平方和为 $rT2^{-m}$。这些平方和对 $m\ge k$ 求和有限。由命题 2.6，$V_m(r)\to r$ 几乎必然。对可数集 $D$ 中的点取交，得到一个概率为一的事件，在该事件上所有这些收敛同时成立。

现在固定该事件中的一条轨道。对任意 $k\ge1$，写第 $k$ 层的网格点为 $r_j=jT2^{-k}$。若 $r_j\le t\le r_{j+1}$，由于 $V_m$ 随 $t$ 不减，
$$
V_m(r_j)\le V_m(t)\le V_m(r_{j+1}).
$$
把两端分别与 $r_j,r_{j+1}$ 比较，并用 $t$ 到这两个端点的距离都不超过 $T2^{-k}$，得到
$$
\sup_{0\le t\le T}|V_m(t)-t|
\le \max_{0\le j\le 2^k}|V_m(r_j)-r_j|+T2^{-k}.
$$
固定 $k$ 后，右边的最大值涉及有限多个网格点，随 $m\to\infty$ 趋于零。因此左边的上极限至多是 $T2^{-k}$。再令 $k\to\infty$，得到所求一致收敛。整个比较都在同一个概率为一的事件上完成，无须对不可数多个时刻分别取事件的交集。

</div>
